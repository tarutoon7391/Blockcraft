// BlockCraft サーバー
// 役割: 画面(public/)の配信と、WebSocket での同期。
// 地形そのものは持たない。全員に同じシード値を配り、各自のブラウザが同じ地形を生成する。
// サーバーが持つのは「シード値・プレイヤーが変えたブロック・時刻・落ちているアイテム・各プレイヤーの位置」だけ。
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');   // Railway では Volume を割り当てたパスを指定する
const FILE = path.join(DATA_DIR, 'world.json');
const DAYLEN = 600;        // 1日の秒数（クライアントと同じ値）
const H = 64;              // ワールドの高さ
const ITEM_TTL = 300;      // 落ちているアイテムが消えるまでの秒数
const WATER = 5, BEDROCK = 9;
const WHEAT0 = 25, WHEAT3 = 28;
const FAST = !!process.env.FAST;   // テスト用: モブの湧きと作物の成長を速くする
const TORCH = 29;          // 29=床の松明、30〜33=壁の松明（向き違い）。アイテムとしては 29 だけ
const WOOL = 34, SAPLING = 44, CHEST = 45, CAKE0 = 46, BOMB = 58, CORE = 59, FURNACE = 22, MAX_BLOCK = 98;   // 77=虚空の門 78〜98=飾りブロック   // 59=深層岩（置けない・壊せない） 60=門   // 45=チェスト 46〜49=ケーキ 50〜57=にんじん・じゃがいもの成長段階   // 34〜44: 羊毛・ベッド・鉱石ブロック・石レンガ・ガラス・粘土・レンガ・苗木
const ITEM_IDS = new Set([100, 101, 102, 103, 104, 105, 106, 107, 108, 120, 121, 122, 123, 124, 125, 126, TORCH]);
for (let tier = 0; tier < 8; tier++) for (let type = 0; type < 5; type++) ITEM_IDS.add(200 + tier * 10 + type);   // ツール
for (let b = 34; b <= CAKE0; b++) ITEM_IDS.add(b);
ITEM_IDS.add(BOMB);   // 爆薬
ITEM_IDS.add(BEDROCK);
for (let b = 61; b <= MAX_BLOCK; b++) ITEM_IDS.add(b);   // 地底のブロック
for (let i = 150; i <= 179; i++) ITEM_IDS.add(i);   // 154=おかかっぱの核 155〜160=特別装備        // 灯晶・黒鉄インゴット・紅炎・虚晶
for (let i = 130; i <= 149; i++) ITEM_IDS.add(i);                                                               // 時計・ハサミ・バケツ・リンゴ・盾・卵・にんじん・じゃがいも・糸・羽・骨・骨粉・矢・弓
for (let tier = 2; tier < 8; tier++) for (let part = 0; part < 4; part++) ITEM_IDS.add(300 + tier * 10 + part);   // 防具
const validBlock = b => Number.isInteger(b) && ((b >= 0 && b <= MAX_BLOCK && b !== CORE) || (b >= 1000 && b < 1809));   // 1801〜1808: 流れる水   // 1000〜: 階段・ハーフ・扉などの形のあるブロック   // 岩盤(9)は爆破で手に入れて置ける   // 水(5)はバケツで置ける
const validItem = b => (validBlock(b) && b !== 0 && b !== WATER && (b < 24 || (b >= 1000 && b < 1800))) || ITEM_IDS.has(b);
const num = v => typeof v === 'number' && Number.isFinite(v);
// ---- 地底の遺跡（ブラウザの ruinOf / ruinBlock と同じ計算） ----
// 遺跡のチェストは地形の一部なので edits に無い。場所を計算で見分けて、最初に開けた時に中身を入れる
const RUIN_CELL = 480;
function hash2(x, z, s, sd) {
  let h = (Math.imul(x, 374761393) + Math.imul(z, 668265263) + Math.imul(s + sd, 1442695041)) | 0;
  h = Math.imul(h ^ (h >>> 13), 1274126177);
  h = Math.imul(h ^ (h >>> 15), 2246822519);
  return ((h ^ (h >>> 16)) >>> 0) / 4294967296;
}
function ruinCenter(x, z) {   // 地底のこの場所が属する区画の遺跡（無ければ null）。y は広間の床の高さ
  const sd = (seed + 7919) | 0, i = Math.floor(x / RUIN_CELL), j = Math.floor(z / RUIN_CELL);
  if (hash2(i, j, 863, sd) > 0.55) return null;
  return { x: i * RUIN_CELL + 80 + Math.floor(hash2(i, j, 860, sd) * 320), z: j * RUIN_CELL + 80 + Math.floor(hash2(i, j, 861, sd) * 320), y: 10 + Math.floor(hash2(i, j, 862, sd) * 14) };
}
// ---- かまど ----
// 中身はサーバーが持つ。誰かが開いている間はその人のブラウザが焼き、閉じている間はサーバーが焼く（ブラウザの SMELT・FUEL と同じ表）
const SMELT = { 19: 102, 20: 103, 15: 3, 6: 108, 120: 121, 122: 123, 124: 125, 4: 41, 42: 43, 139: 140, 69: 151, 3: 78, 40: 79, 14: 83, 61: 94 };
const FUEL = { 101: 8, 6: 1.5, 16: 1.5, 100: 0.5, 108: 8, 152: 64 };
const furnaces = new Map();   // "x,y,z" → { slots: [材料, 燃料, 完成品], burn, prog, user }
const cleared = new Set();   // おかかっぱを倒した遺跡（"x,z"）。もう出てこない
function isRuinChest(d, x, y, z) {
  if (d !== 1) return false;
  const c = ruinCenter(x, z);
  return !!c && y === c.y && Math.abs(x - c.x) === 9 && Math.abs(z - c.z) === 9;
}
function ruinLoot() {
  const sl = Array(27).fill(null), R = n => 1 + Math.floor(Math.random() * n);
  const put = (b, n) => { let k; do k = Math.floor(Math.random() * 27); while (sl[k]); sl[k] = { b, n }; };
  put(150, 2 + R(6));                              // 灯晶
  put(151, R(4));                                  // 黒鉄インゴット
  put(107, 1 + R(3));                              // パン
  if (Math.random() < 0.5) put(152, R(3));         // 紅炎
  if (Math.random() < 0.12) put(153, 1);           // 虚晶
  if (Math.random() < 0.3) put(104, R(2));         // ダイヤ
  if (Math.random() < 0.5) put(103, R(4));         // 金インゴット
  if (Math.random() < 0.4) put(58, R(2));          // 爆薬
  if (Math.random() < 0.3) put(149, 1);            // 導きの目
  if (Math.random() < 0.5) put(143, R(4));         // 骨
  return sl;
}

// ---------- ワールドの保存・読み込み ----------
let seed = process.env.SEED ? Number(process.env.SEED) | 0 : (Math.random() * 1e9) | 0, tod = process.env.TOD ? Number(process.env.TOD) : 0.3;   // SEED を指定すると新規ワールドの地形を固定できる
const edits = new Map();   // "x,y,z" → ブロックID
const chests = new Map();  // "x,y,z" → { slots: 27枠の中身, user: 開いているプレイヤーID(0=誰も開いていない) }
let dirty = false;
try {
  const w = JSON.parse(fs.readFileSync(FILE, 'utf8'));
  seed = w.seed; tod = w.tod || 0.3;
  for (const k in w.edits) edits.set(k, w.edits[k]);
  for (const k in (w.chests || {})) chests.set(k, { slots: w.chests[k], user: 0 });
  for (const k of (w.cleared || [])) cleared.add(k);
  for (const k in (w.furnaces || {})) { const f = w.furnaces[k]; furnaces.set(k, { slots: f.slots, burn: f.burn || 0, prog: f.prog || 0, user: 0 }); }
  console.log(`ワールド読み込み: seed=${seed} 変更ブロック=${edits.size}`);
} catch (e) {
  console.log(`新しいワールドを作成: seed=${seed}`);
  dirty = true;
}
function save() {   // 試合場（キーが 3: の変更）は保存しない
  if (!dirty) return;
  try {
    fs.mkdirSync(DATA_DIR, { recursive: true });
    fs.writeFileSync(FILE + '.tmp', JSON.stringify({ seed, tod, edits: Object.fromEntries([...edits].filter(([k]) => !k.startsWith('3:'))), chests: Object.fromEntries([...chests].map(([k, c]) => [k, c.slots])), cleared: [...cleared], furnaces: Object.fromEntries([...furnaces].map(([k, f]) => [k, { slots: f.slots, burn: f.burn, prog: f.prog }])) }));
    fs.renameSync(FILE + '.tmp', FILE);   // 書き込み途中で落ちても壊れないよう、別名で書いてから差し替える
    dirty = false;
  } catch (e) { console.error('保存失敗:', e.message); }
}
// 変更があれば3秒ごとに保存する。再デプロイ時は新しいサーバーが先にファイルを読み込み、
// その後で古いサーバーが最後の保存をするため、最後の保存は新しい方に届かない。間隔を短くして消える分を最大3秒にする
setInterval(save, 3000);
// 閉じているかまどを1秒ずつ進める（1個3秒、燃料1個で FUEL 個ぶん）
setInterval(() => {
  for (const f of furnaces.values()) {
    if (f.user && players.has(f.user)) continue;   // 開いている人がいる間はその人が焼く
    const [inp, fu, out] = f.slots, prod = inp ? SMELT[inp.b] : 0;
    if (!prod || (out && (out.b !== prod || out.n >= 64))) { f.prog = 0; continue; }
    if (f.burn <= 0) {
      if (!fu || !FUEL[fu.b]) { f.prog = 0; continue; }
      f.burn += FUEL[fu.b]; fu.n--; if (fu.n <= 0) f.slots[1] = null;
    }
    f.prog += 1 / 3; f.burn -= 1 / 3; dirty = true;
    if (f.prog >= 1 - 1e-9) {
      f.prog = 0; inp.n--; if (inp.n <= 0) f.slots[0] = null;
      if (out) out.n++; else f.slots[2] = { b: prod, n: 1 };
    }
  }
}, 1000);
// 燃えている物（紅炎の全身で殴られた）: 1秒ごとに モブ=2 プレイヤー=1 のダメージ、3秒で消える
setInterval(() => {
  for (const mob of mobs.values()) {
    if (!(mob.burn > 0)) continue;
    mob.burn--; mob.hp -= 2; curDim = mob.dim;
    if (mob.hp > 0) broadcast({ t: 'mhurt', id: mob.id, kx: 0, kz: 0, hp: mob.hp }); else killMob(mob, mob.burnBy);
  }
  for (const q of players.values()) {
    if (!(q.burn > 0)) continue;
    q.burn--;
    sendTo(q.ws, { t: 'hurt', dmg: 1, kx: 0, kz: 0, cause: q.burnBy + 'の炎' });
  }
}, 1000);
// 再デプロイ時は SIGTERM が届く。最後に保存してから終わる
// （npm start 経由だと node まで届かないことがあるので、railway.json で node server.js を直接起動している）
for (const sig of ['SIGTERM', 'SIGINT']) process.on(sig, () => { save(); console.log(`終了(${sig}): ワールドを保存した`); process.exit(0); });

// ---------- 画面の配信 ----------
const INDEX = path.join(__dirname, 'public', 'index.html');
const server = http.createServer((req, res) => {
  const url = req.url.split('?')[0];
  if (url === '/health') { res.writeHead(200, { 'Content-Type': 'text/plain' }); res.end('ok'); return; }
  if (url === '/' || url === '/index.html') {
    fs.readFile(INDEX, (err, buf) => {
      if (err) { res.writeHead(500); res.end('error'); return; }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
      res.end(buf);
    });
    return;
  }
  res.writeHead(404); res.end('not found');
});

// ---------- 同期 ----------
const wss = new WebSocketServer({ server, maxPayload: 16 * 1024 });
const crops = new Set();     // 育ち途中の小麦がある場所（"x,y,z"）
const saplings = new Set();  // 苗木がある場所
for (const [k, b] of edits) { if ((b >= WHEAT0 && b < WHEAT3) || (b >= 50 && b <= 52) || (b >= 54 && b <= 56)) crops.add(k); if (b === SAPLING) saplings.add(k); }
const players = new Map();   // id → { id, name, x, y, z, yaw, pitch, sn, ws, moved }
const items = new Map();     // id → 落ちているアイテム
const mobs = new Map();      // id → { id, kind, x, y, z, yaw, hp, owner }
let nextPlayer = 1, nextItem = 1, nextMob = 1;
// モブの体力と、倒した時に落とす物 [アイテム, 最小, 最大]
const MOB_DEF = {
  zombie: { hp: 20, hostile: true, atk: 3, name: 'ゾンビ', drop: [126, 0, 1], rare: [138, 139] },
  spider: { hp: 16, hostile: true, atk: 2, name: 'クモ', drop: [141, 0, 2] },                               // 糸
  skeleton: { hp: 20, hostile: true, atk: 3, name: 'スケルトン', drop: [143, 0, 2], extra: [145, 0, 2], bonus: [146, 0.08, 120] },   // bonus: [物, 確率, 耐久] 8% で使い古しの弓
  boomer: { hp: 20, hostile: true, atk: 0, name: 'タルボム', drop: [147, 0, 2] },   // 火薬（倒した時だけ。爆発されたら落とさない）
  wisp: { hp: 30, hostile: true, atk: 5, name: 'カスミ', drop: [148, 0, 1] },        // ワープ玉   // 骨と矢   // rare: 15% で代わりに落とす物（にんじん・じゃがいも）
  pig: { hp: 10, drop: [120, 1, 2] },
  cow: { hp: 10, drop: [122, 1, 2] },
  chicken: { hp: 4, drop: [124, 1, 1], extra: [142, 0, 2] },   // 肉と羽
  sheep: { hp: 8, drop: [WOOL, 1, 1] },
  okakappa: { hp: 300, hostile: true, atk: 10, pierce: 0.5, name: 'おかかっぱ', drop: [154, 1, 1], extra: [153, 1, 2], boss: true },   // 遺跡のボス: 核と虚晶
};
const ANIMALS = ['pig', 'cow', 'chicken', 'sheep'];
const isNight = () => tod > 0.76 || tod < 0.24;
const dist2 = (a, b) => (a.x - b.x) ** 2 + (a.z - b.z) ** 2;
const clampK = v => num(v) ? Math.max(-90, Math.min(90, v)) : 0;   // ホームランバットが80

const sendTo = (ws, o) => { if (ws.readyState === 1) ws.send(JSON.stringify(o)); };
// ---------- 世界（ディメンション） ----------
// 0=地上、1・2=別世界。プレイヤー・モブ・落ちているアイテムは「今いる世界」を持ち、同じ世界の人にだけ見える。
// ブロックの変更は1つの表にまとめて持ち、別世界の分はキーの頭に「1:」「2:」を付けて区別する（地上は今まで通りのキー）。
const DIM_COUNT = 4;   // 3=ベッドウォーズの試合場（保存しない）
let curDim = 0;   // 今処理している世界（メッセージを受けた人の世界。タイマー処理では対象ごとに切り替える）
const kOf = (x, y, z) => (curDim ? curDim + ':' : '') + x + ',' + y + ',' + z;
function pk(key) {   // キー → { d: 世界, x, y, z }
  const i = key.indexOf(':'), [x, y, z] = (i < 0 ? key : key.slice(i + 1)).split(',').map(Number);
  return { d: i < 0 ? 0 : +key.slice(0, i), x, y, z };
}
// 今処理している世界にいる人だけに配る
function bDim(o, except) {
  const s = JSON.stringify(o);
  for (const p of players.values()) if (p.dim === curDim && p.ws !== except && p.ws.readyState === 1) p.ws.send(s);
}
// その人がいる世界の中身一式（入った時・世界を移った時に渡す）
function dimState(p) {
  const now = Date.now(), ed = [];
  for (const [k, b] of edits) { const e = pk(k); if (e.d === p.dim) ed.push([e.x, e.y, e.z, b]); }
  return {
    dim: p.dim, edits: ed,
    // 他のプレイヤーは全員ぶん渡す（名前と人数のため）。別の世界にいる人は位置を隠す
    players: [...players.values()].filter(q => q !== p).map(q => ({ id: q.id, name: q.name, dim: q.dim, x: q.x, y: q.dim === p.dim ? q.y : -100, z: q.z, yaw: q.yaw, pitch: q.pitch, sn: q.sn, eq: q.eq })),
    items: [...items.values()].filter(it => it.dim === p.dim).map(({ born, ...it }) => ({ ...it, age: (now - born) / 1000 })),
    mobs: [...mobs.values()].filter(mb => mb.dim === p.dim).map(({ moved, shearAt, f, ...mb }) => mb),
  };
}
function broadcast(o, except) {
  const s = JSON.stringify(o);
  for (const p of players.values()) if (p.ws !== except && p.ws.readyState === 1) p.ws.send(s);
}
function spawnItem(it, by) {
  const item = { id: nextItem++, b: it.b, n: it.n, x: it.x, y: it.y, z: it.z, vx: it.vx, vy: it.vy, vz: it.vz, delay: it.delay, by, dim: curDim, born: Date.now() };
  if (num(it.d)) item.d = it.d;
  items.set(item.id, item);
  const { born, ...pub } = item;
  bDim({ t: 'item', it: pub });
}
const clean = (s, max) => String(s == null ? '' : s).replace(/[\u0000-\u001f\u007f]/g, '').trim().slice(0, max);

// 育ち途中の作物か（小麦 25〜27、にんじん 50〜52、じゃがいも 54〜56。それぞれ次の番号が1段階先）
const growing = b => (b >= WHEAT0 && b < WHEAT3) || (b >= 50 && b <= 52) || (b >= 54 && b <= 56);
// モブを倒した: 全員から消して、ドロップを出す
function killMob(mob, by) {
  mobs.delete(mob.id);
  broadcast({ t: 'mrm', id: mob.id });
  if (mob.ruin) openVoidGate(mob);
  const def = MOB_DEF[mob.kind], [item, lo, hi] = def.drop, n = lo + Math.floor(Math.random() * (hi - lo + 1));
  const rareHit = def.rare && Math.random() < 0.15;
  if (rareHit) spawnItem({ b: def.rare[Math.floor(Math.random() * def.rare.length)], n: 1, x: mob.x, y: mob.y + 0.3, z: mob.z, vx: 0, vy: 2.5, vz: 0, delay: 0.4 }, by);
  if (def.extra) {   // 2種類目のドロップ
    const k = def.extra[1] + Math.floor(Math.random() * (def.extra[2] - def.extra[1] + 1));
    if (k > 0) spawnItem({ b: def.extra[0], n: k, x: mob.x, y: mob.y + 0.3, z: mob.z, vx: 0.8, vy: 2.5, vz: 0, delay: 0.4 }, by);
  }
  if (!rareHit && n > 0) spawnItem({ b: item, n, x: mob.x, y: mob.y + 0.3, z: mob.z, vx: 0, vy: 2.5, vz: 0, delay: 0.4 }, by);
  if (def.bonus && Math.random() < def.bonus[1]) spawnItem({ b: def.bonus[0], n: 1, d: def.bonus[2], x: mob.x, y: mob.y + 0.3, z: mob.z, vx: -0.8, vy: 2.5, vz: 0, delay: 0.4 }, by);
}
// おかかっぱを倒した: その遺跡を「倒した」にして、広間の真ん中の台（3x3）を虚空の門にする
function openVoidGate(mob) {
  cleared.add(mob.ruin); dirty = true;
  const [rx, rz] = mob.ruin.split(',').map(Number), keep = curDim, l = [];
  curDim = 1;
  for (let dz = -1; dz <= 1; dz++) for (let dx = -1; dx <= 1; dx++) { edits.set(kOf(rx + dx, mob.ry, rz + dz), 77); l.push([rx + dx, mob.ry, rz + dz, 77]); }
  bDim({ t: 'sets', l });
  curDim = keep;
  broadcast({ t: 'chat', name: '', text: 'おかかっぱが倒された。遺跡に虚空への門が開いた' });
}
// ---------- ベッドウォーズ ----------
// 1試合ずつ。最大4チーム（各最大4人）。待機 → 秒読み5秒 → 試合 → 決着（8秒後に次の待機へ）
// 待機中: 一番先に入っている人がホスト。ホストは参加者のチームを決められる（決めない人は「おまかせ」）。
// ほかの全員が R で準備完了にした後、ホストが G を押すと秒読みが始まる
const BW_DIM = 3, BW_TEAMS = ['赤', '青', '緑', '黄'];
// ベッドウォーズのマップ（サーバーとブラウザに同じ式がある。変える時は両方）。地上の島の地面は y=30
// 基地は中心から BW_R 離れた四方（赤 -x・青 +x・緑 -z・黄 +z）。途中に中継の島（黒鉄）、斜めにダイヤの島、外側の斜めに月銀の島、
// 真ん中に大きな島（虚晶・紅炎）、その周りの空中（y=42）に天晶の浮島、上空 y=50 に待合室
const BW_DIRS = [[-1, 0], [1, 0], [0, -1], [0, 1]], BW_R = 128;
function arenaBlock(x, y, z) {
  if (y >= 50 && y <= 52 && Math.abs(x) <= 6 && Math.abs(z) <= 6) return y === 50 || Math.abs(x) === 6 || Math.abs(z) === 6 ? 41 : 0;   // 待合室（ガラス）
  if (y > 43 || y < 8) return 0;
  const isl = (cx, cz, r, top, ty = 30) => {
    const d = Math.hypot(x - cx, z - cz);
    if (d > r + 0.3 || y > ty) return -1;
    const depth = Math.floor((r - d) * 0.8) + 1;
    return y < ty - depth ? -1 : y === ty ? top : y >= ty - 2 ? 2 : 3;
  };
  for (const [dx, dz] of BW_DIRS) {
    const cx = dx * BW_R, cz = dz * BW_R;
    if (y === 31 && x === cx + dx * 9 && z === cz + dz * 9) return 35;   // ベッド（外側）
    if (y === 31 && x === cx + dx * 4 + dz * 4 && z === cz + dz * 4 + dx * 4) return 45;   // チームのチェスト（同じチームだけ開けられる）
    let b = isl(cx, cz, 16, 1);          // 基地
    if (b >= 0) return y === 30 && x === cx - dx * 6 && z === cz - dz * 6 ? 36 : b;   // 鉄ブロックの所に鉄と金が湧く
    b = isl(dx * 66, dz * 66, 8, 62);    // 中継の島（黒鉄）
    if (b >= 0) return y === 30 && x === dx * 66 && z === dz * 66 ? 69 : b;
  }
  for (const sx of [-1, 1]) for (const sz of [-1, 1]) {
    let b = isl(sx * 64, sz * 64, 9, 78);      // ダイヤの島
    if (b >= 0) return y === 30 && x === sx * 64 && z === sz * 64 ? 38 : b;
    b = isl(sx * 104, sz * 104, 8, 93);        // 月銀の島（外側）
    if (b >= 0) return y === 30 && x === sx * 104 && z === sz * 104 ? 97 : b;
    b = isl(sx * 36, sz * 36, 6, 94, 42);      // 天晶の浮島（空中）
    if (b >= 0) return y === 42 && x === sx * 36 && z === sz * 36 ? 68 : b;
  }
  const b = isl(0, 0, 24, 78);           // 真ん中の島
  if (b >= 0) return y === 30 && x === 0 && z === 0 ? 71 : y === 30 && Math.abs(x) === 7 && z === 0 ? 70 : b;
  return 0;
}
const BW_BED = BW_DIRS.map(([dx, dz]) => [dx * (BW_R + 9), 31, dz * (BW_R + 9)]);
const BW_CHEST = BW_DIRS.map(([dx, dz]) => [dx * (BW_R + 4) + dz * 4, 31, dz * (BW_R + 4) + dx * 4]);   // 基地のチェスト（arenaBlock と同じ場所）
const bw = { st: 'wait', cd: 0, beds: [false, false, false, false], win: -1, up: [{}, {}, {}, {}] };
const bwPlayers = () => [...players.values()].filter(q => q.bw);
const bwHost = () => { let h = null; for (const q of bwPlayers()) if (!h || q.id < h.id) h = q; return h; };   // 一番先に入った人
const bwAllReady = () => { const ps = bwPlayers(), h = bwHost(); return ps.length >= 2 && ps.every(q => q === h || q.bw.ready); };
// 資源の湧く所: 基地（鉄・金。チームの「資源の強化」で速くなる）、中継の島（黒鉄）、斜めの島（ダイヤ）、真ん中（虚晶・紅炎）
const BW_GENS = [];
BW_DIRS.forEach(([dx, dz], t) => {
  BW_GENS.push({ b: 102, x: dx * (BW_R - 6) + 0.5, z: dz * (BW_R - 6) + 0.5, every: 1.5, cap: 48, team: t }, { b: 103, x: dx * (BW_R - 6) + 0.5, z: dz * (BW_R - 6) + 0.5, every: 8, cap: 16, team: t });
  // 資源の強化 Lv3 でダイヤ、Lv5 で紅炎と虚晶も基地に湧く（min: 必要な段階）
  BW_GENS.push({ b: 104, x: dx * (BW_R - 6) + 0.5, z: dz * (BW_R - 6) + 0.5, every: 30, cap: 3, team: t, min: 3 }, { b: 152, x: dx * (BW_R - 6) + 0.5, z: dz * (BW_R - 6) + 0.5, every: 45, cap: 2, team: t, min: 5 }, { b: 153, x: dx * (BW_R - 6) + 0.5, z: dz * (BW_R - 6) + 0.5, every: 60, cap: 2, team: t, min: 5 });
  BW_GENS.push({ b: 151, x: dx * 66 + 0.5, z: dz * 66 + 0.5, every: 20, cap: 4 });
});
for (const sx of [-1, 1]) for (const sz of [-1, 1]) BW_GENS.push({ b: 104, x: sx * 64 + 0.5, z: sz * 64 + 0.5, every: 25, cap: 4 },
  { b: 168, x: sx * 104 + 0.5, z: sz * 104 + 0.5, every: 30, cap: 3 },            // 月銀（外側の島）
  { b: 169, x: sx * 36 + 0.5, z: sz * 36 + 0.5, every: 40, cap: 3, y: 43.3 });    // 天晶（空中の浮島）
BW_GENS.push({ b: 153, x: 0.5, z: 0.5, every: 45, cap: 3 }, { b: 152, x: 7.5, z: 0.5, every: 35, cap: 3 }, { b: 152, x: -6.5, z: 0.5, every: 35, cap: 3 });
for (const g of BW_GENS) g.acc = 0;
function bwSend() {   // 試合の状態を参加者に配る
  const ps = bwPlayers(), alive = [0, 0, 0, 0], total = [0, 0, 0, 0];
  for (const q of ps) if (q.bw.team >= 0) { total[q.bw.team]++; if (!q.bw.out) alive[q.bw.team]++; }
  const h = bwHost();
  const o = JSON.stringify({ t: 'bw', st: bw.st, cd: bw.cd, beds: bw.beds, win: bw.win, n: ps.length, alive, total, host: h ? h.id : 0, up: bw.up,
    roster: ps.map(q => [q.id, q.bw.team, q.bw.out ? 1 : 0, q.bw.ready ? 1 : 0, q.name, q.bw.pick]) });
  for (const q of ps) if (q.ws.readyState === 1) q.ws.send(o);
}
function bwReset() {   // 試合場をまっさらに戻す（置かれたブロック・落ちている物・チェスト・かまど）
  for (const k of [...edits.keys()]) if (k.startsWith('3:')) edits.delete(k);
  for (const [id, it] of items) if (it.dim === BW_DIM) items.delete(id);
  for (const k of [...chests.keys()]) if (k.startsWith('3:')) chests.delete(k);
  for (const k of [...furnaces.keys()]) if (k.startsWith('3:')) furnaces.delete(k);
  for (const g of BW_GENS) g.acc = 0;
  curDim = BW_DIM;
  for (const q of bwPlayers()) sendTo(q.ws, { t: 'dim', ...dimState(q) });
}
// チーム分け: ホストが決めた人はそのチーム。「おまかせ」の人は、使われているチームのうち人数の少ない所へ。
// 誰も決めていなければ赤と青。使われているチームが1つだけなら、もう1つ足す
function bwAssign() {
  const ps = bwPlayers(), cnt = [0, 0, 0, 0];
  for (const q of ps) { q.bw.team = q.bw.pick; q.bw.out = false; if (q.bw.pick >= 0) cnt[q.bw.pick]++; }
  const used = [0, 1, 2, 3].filter(t => cnt[t]);
  for (let t = 0; t < 4 && used.length < 2; t++) if (!used.includes(t)) used.push(t);
  for (const q of ps.filter(q => q.bw.pick < 0).sort(() => Math.random() - 0.5)) {
    const t = used.filter(t => cnt[t] < 4).sort((a, b) => cnt[a] - cnt[b] || a - b)[0];
    if (t === undefined) { q.bw.out = true; continue; }   // 満員: 観戦
    q.bw.team = t; cnt[t]++;
  }
  return cnt;
}
function bwStart() {
  bwReset();
  const cnt = bwAssign();
  bw.st = 'play'; bw.beds = cnt.map(n => n > 0); bw.win = -1; bw.up = [{}, {}, {}, {}];
  for (const q of bwPlayers()) if (q.bw.team >= 0) sendTo(q.ws, { t: 'bwstart', team: q.bw.team });
  curDim = BW_DIM; bDim({ t: 'chat', name: '', text: 'ベッドウォーズ開始！ 相手のベッドを壊して全員倒せば勝ち' });
}
function bwCheckWin() {
  if (bw.st !== 'play') return;
  const alive = [0, 0, 0, 0];
  for (const q of bwPlayers()) if (q.bw.team >= 0 && !q.bw.out) alive[q.bw.team]++;
  const left = [0, 1, 2, 3].filter(t => alive[t]);
  if (left.length > 1) return;
  bw.st = 'end'; bw.cd = 8; bw.win = left.length ? left[0] : -1;
  curDim = BW_DIM; bDim({ t: 'chat', name: '', text: bw.win >= 0 ? `${BW_TEAMS[bw.win]}チームの勝ち！` : '引き分け' });
}
function bwCanHit(p, q) {
  if (!q || !q.bw) return false;
  if (bw.st !== 'play' || p.bw.out || q.bw.out || p.bw.team < 0 || q.bw.team < 0) return false;
  return p.bw.team !== q.bw.team;
}
// 置く・壊すのを許すか: 試合中の参加者だけ。マップのブロックは壊せない。ベッドは相手チームだけが壊せる
function bwEditOK(p, x, y, z, b, cur) {
  if (bw.st !== 'play' || !p.bw || p.bw.out || p.bw.team < 0 || y < 1 || y > 48) return false;
  if (cur !== undefined) return true;   // 試合中に置かれたブロック（またはその跡）
  const map = arenaBlock(x, y, z);
  if (map === 0) return true;           // 空いている所に置く
  const bt = BW_BED.findIndex(q => q[0] === x && q[1] === y && q[2] === z);
  if (bt < 0 || b !== 0 || bt === p.bw.team || !bw.beds[bt]) return false;
  if (bw.up[bt].bed > 0) {   // ベッドの結界: 1枚割れて、ベッドは残る
    bw.up[bt].bed--;
    curDim = BW_DIM; bDim({ t: 'chat', name: '', text: `${BW_TEAMS[bt]}チームのベッドの結界が ${p.name} に割られた（残り ${bw.up[bt].bed}）` });
    bwSend();
    return false;
  }
  bw.beds[bt] = false;                  // 相手のベッドを壊した
  curDim = BW_DIM; bDim({ t: 'chat', name: '', text: `${BW_TEAMS[bt]}チームのベッドが ${p.name} に壊された！` });
  bwSend();
  return true;
}
setInterval(() => {   // 試合の進行（0.5秒ごと）
  const ps = bwPlayers();
  bw.half = !bw.half;
  if (bw.st === 'count') { if (!bwAllReady()) bw.st = 'wait'; else if (bw.half && --bw.cd <= 0) bwStart(); }   // 秒読み中に誰かが準備を取り消した・新しく来た → 待機に戻す
  else if (bw.st === 'play') {
    curDim = BW_DIM;
    const total = [0, 0, 0, 0];
    for (const q of ps) if (q.bw.team >= 0) total[q.bw.team]++;
    for (const g of BW_GENS) {   // 資源を湧かせる（近くに上限以上たまっていたら止める。人のいないチームの基地は止める）
      if (g.team !== undefined && !total[g.team]) continue;
      const fl = g.team !== undefined ? bw.up[g.team].forge || 0 : 0;
      if (g.min && fl < g.min) continue;
      g.acc += 0.5 * (g.team !== undefined && !g.min ? [1, 1.5, 2, 2, 2.5, 2.5][fl] : 1);   // 鉄と金: Lv1 1.5倍、Lv2 2倍、Lv4 2.5倍
      if (g.acc < g.every) continue;
      g.acc = 0;
      let n = 0;
      for (const it of items.values()) if (it.dim === BW_DIM && it.b === g.b && Math.abs(it.x - g.x) < 2 && Math.abs(it.z - g.z) < 2) n += it.n;
      if (n < g.cap) spawnItem({ b: g.b, n: 1, x: g.x, y: g.y || 31.3, z: g.z, vx: 0, vy: 0, vz: 0, delay: 0 }, 0);
    }
    // 防衛塔（2秒ごと）と警報の鐘: 基地に入ってきた敵
    bw.tick = (bw.tick || 0) + 1;
    BW_DIRS.forEach(([dx, dz], t) => {
      const up = bw.up[t];
      if (!total[t] || (!up.tower && !up.alarm)) return;
      let near = false;
      for (const q of ps) {
        if (q.bw.team < 0 || q.bw.team === t || q.bw.out || Math.abs(q.y - 31) > 12) continue;
        const d = Math.hypot(q.x - dx * BW_R, q.z - dz * BW_R);
        if (d < 22) near = true;
        if (up.tower && d < 15 && bw.tick % 4 === 0) sendTo(q.ws, { t: 'hurt', dmg: 1 + up.tower, kx: 0, kz: 0, cause: BW_TEAMS[t] + 'の防衛塔', pierce: 0.5 });
      }
      if (up.alarm && near && !(bw.alarmAt && bw.alarmAt[t] > Date.now())) {
        (bw.alarmAt = bw.alarmAt || [0, 0, 0, 0])[t] = Date.now() + 12000;
        for (const q of ps) if (q.bw.team === t) sendTo(q.ws, { t: 'chat', name: '', text: '【警報】敵が基地に近づいている！' });
      }
    });
    bwCheckWin();
  } else if (bw.st === 'end' && bw.half && --bw.cd <= 0) {
    bw.st = 'wait'; bw.win = -1;
    for (const q of ps) { q.bw.team = -1; q.bw.out = false; q.bw.ready = false; }   // ホストが決めたチーム（pick）は次の試合にも残す
    bwReset();
    for (const q of ps) sendTo(q.ws, { t: 'bwlobby' });
  }
  if (bw.half) bwSend();
}, 500);
// かまどが壊された → 中身をその場に落とす
function dropFurnace(key, b, x, y, z, by) {
  const f = furnaces.get(key);
  if (!f || b === FURNACE) return;
  furnaces.delete(key);
  const u = players.get(f.user);
  if (u) sendTo(u.ws, { t: 'fgone' });
  for (const st of f.slots) if (st) spawnItem({ b: st.b, n: st.n, x: x + 0.5, y: y + 0.3, z: z + 0.5, vx: (Math.random() - 0.5) * 2, vy: 2.5, vz: (Math.random() - 0.5) * 2, delay: 0.4 }, by);
}
// 作物・苗木の場所を覚えておく（成長させる対象）
function track(key, b) {
  if (growing(b)) crops.add(key); else crops.delete(key);
  if (b === SAPLING) saplings.add(key); else saplings.delete(key);
}
// 寝ている人を数えて、全員寝ていたら朝にする
function checkSleep() {
  const ps = [...players.values()].filter(p => p.y > -50 && p.dim === 0);   // 地上にいる人だけで数える
  if (!ps.length || !ps.every(p => p.sleep)) return;
  const night = isNight();   // 夜に寝たら朝、昼に寝たら夜（日暮れ直後）にする
  tod = night ? 0.26 : 0.78; dirty = true;
  for (const p of ps) p.sleep = false;
  broadcast({ t: 'tod', v: tod });
  broadcast({ t: 'wake', msg: night ? '朝になった' : '夜になった' });
}
const handlers = {
  // ブロックの破壊・設置。was は「変える前に何があったか」。
  // 2人が同時に同じブロックを壊した時に、アイテムが2個出ないよう先着1人だけ通す。
  set(p, m) {
    const { x, y, z, b, was } = m;
    if (![x, y, z].every(Number.isInteger) || y < 1 || y >= H || !validBlock(b)) return;
    const key = kOf(x, y, z), cur = edits.get(key);
    if (curDim === BW_DIM && !bwEditOK(p, x, y, z, b, cur)) { sendTo(p.ws, { t: 'set', x, y, z, b: cur === undefined ? arenaBlock(x, y, z) : cur }); return; }
    if (cur !== undefined && cur !== was) {            // すでに他の人が変えていた → 正しい状態を送り返す
      sendTo(p.ws, { t: 'set', x, y, z, b: cur });
      if (b !== 0) sendTo(p.ws, { t: 'give', b, n: 1 });   // 置こうとしたブロックは返す
      return;
    }
    if (cur === undefined && b !== CHEST && isRuinChest(curDim, x, y, z) && !chests.has(key)) chests.set(key, { slots: ruinLoot(), user: 0 });   // 開けずに壊した遺跡のチェストも中身を落とす
    edits.set(key, b); dirty = true;
    track(key, b);
    bDim({ t: 'set', x, y, z, b }, p.ws);
    dropFurnace(key, b, x, y, z, p.id);
    const ch = chests.get(key);
    if (ch && b !== CHEST) {   // チェストが壊された → 中身をその場に落とす
      chests.delete(key);
      const u = players.get(ch.user);
      if (u) sendTo(u.ws, { t: 'cbusy' });
      for (const st of ch.slots) if (st) spawnItem({ b: st.b, n: st.n, d: st.d, x: x + 0.5, y: y + 0.3, z: z + 0.5,
        vx: (Math.random() - 0.5) * 2, vy: 2.5, vz: (Math.random() - 0.5) * 2, delay: 0.4 }, p.id);
    }
    if (b === 0 && Array.isArray(m.drop)) {   // 壊した時のドロップ（小麦は 小麦＋種 のように複数ある）
      for (const d of m.drop.slice(0, 4)) {
        if (validItem(d)) spawnItem({ b: d, n: 1, x: x + 0.5, y: y + 0.3, z: z + 0.5,
          vx: (Math.random() - 0.5) * 1.6, vy: 2.5, vz: (Math.random() - 0.5) * 1.6, delay: 0.4 }, p.id);
      }
    }
  },
  // まとめてブロックを変える（苗木が木に育つ時）。l は [x, y, z, 新しいブロック, 元のブロック] の並び。ドロップは出ない
  sets(p, m) {
    if (!Array.isArray(m.l)) return;
    const ok = [];
    for (const e of m.l.slice(0, 400)) {   // 爆発で一度に数百マス消えることがある
      if (!Array.isArray(e)) continue;
      const [x, y, z, b, was] = e;
      if (![x, y, z].every(Number.isInteger) || y < 1 || y >= H || !validBlock(b) || Math.abs(x) > WORLD_LIMIT || Math.abs(z) > WORLD_LIMIT) continue;
      const key = kOf(x, y, z), cur = edits.get(key);
      if (curDim === BW_DIM && !bwEditOK(p, x, y, z, b, cur)) { sendTo(p.ws, { t: 'set', x, y, z, b: cur === undefined ? arenaBlock(x, y, z) : cur }); continue; }
      if (cur !== undefined && cur !== was) { sendTo(p.ws, { t: 'set', x, y, z, b: cur }); continue; }
      if (cur === undefined && b !== CHEST && isRuinChest(curDim, x, y, z) && !chests.has(key)) chests.set(key, { slots: ruinLoot(), user: 0 });
      edits.set(key, b); dirty = true; track(key, b);
      ok.push([x, y, z, b]);
      dropFurnace(key, b, x, y, z, p.id);
      const ch = chests.get(key);
      if (ch && b !== CHEST) {   // 爆発などでチェストが消えた → 中身を落とす
        chests.delete(key);
        for (const st of ch.slots) if (st) spawnItem({ b: st.b, n: st.n, d: st.d, x: x + 0.5, y: y + 0.3, z: z + 0.5, vx: (Math.random() - 0.5) * 2, vy: 2.5, vz: (Math.random() - 0.5) * 2, delay: 0.4 }, p.id);
      }
    }
    if (ok.length) bDim({ t: 'sets', l: ok }, p.ws);
  },
  // ---- チェスト ----
  // 中身はサーバーが持つ。同時に開けるのは1人だけ（2人が同時にいじって物が増えたり消えたりしないように）
  copen(p, m) {
    const { x, y, z } = m;
    if (![x, y, z].every(Number.isInteger)) return;
    const key = kOf(x, y, z);
    const ruin = !edits.has(key) && isRuinChest(curDim, x, y, z);   // まだ誰も触っていない遺跡のチェスト
    const bwc = curDim === BW_DIM && !edits.has(key) ? BW_CHEST.findIndex(c => c[0] === x && c[1] === y && c[2] === z) : -1;   // ベッドウォーズの基地のチェスト
    if (bwc >= 0 && (!p.bw || bw.st !== 'play' || p.bw.out || p.bw.team !== bwc)) { sendTo(p.ws, { t: 'bwmsg', text: bwc === (p.bw && p.bw.team) ? '今は開けられない' : BW_TEAMS[bwc] + 'チームのチェストは開けられない' }); return; }
    if ((edits.get(key) !== CHEST && !ruin && bwc < 0) || (p.x - x) ** 2 + (p.z - z) ** 2 > 100) return;
    let ch = chests.get(key);
    if (!ch) { ch = { slots: ruin ? ruinLoot() : Array(27).fill(null), user: 0 }; chests.set(key, ch); dirty = true; }
    if (ch.user && ch.user !== p.id && players.has(ch.user)) { sendTo(p.ws, { t: 'cbusy' }); return; }
    for (const c of chests.values()) if (c.user === p.id) c.user = 0;   // 前に開いていた物は閉じた扱い
    ch.user = p.id;
    sendTo(p.ws, { t: 'copen', key, slots: ch.slots });
  },
  // 開いている人から、中身が変わるたびに全体が送られてくる
  cput(p, m) {
    const ch = chests.get(m.key);
    if (!ch || ch.user !== p.id || !Array.isArray(m.slots) || m.slots.length !== 27) return;
    const out = [];
    for (const st of m.slots) {
      if (st == null) { out.push(null); continue; }
      if (typeof st !== 'object' || !validItem(st.b) || !Number.isInteger(st.n) || st.n < 1 || st.n > 64) return;   // おかしな中身は丸ごと受け付けない
      const o = { b: st.b, n: st.n };
      if (num(st.d)) o.d = st.d;
      out.push(o);
    }
    ch.slots = out; dirty = true;
  },
  cclose(p, m) { const ch = chests.get(m.key); if (ch && ch.user === p.id) ch.user = 0; },
  fopen(p, m) {
    const { x, y, z } = m;
    if (![x, y, z].every(Number.isInteger)) return;
    const key = kOf(x, y, z);
    if (edits.get(key) !== FURNACE || (p.x - x) ** 2 + (p.z - z) ** 2 > 100) return;
    let f = furnaces.get(key);
    if (!f) { f = { slots: [null, null, null], burn: 0, prog: 0, user: 0 }; furnaces.set(key, f); }
    if (f.user && f.user !== p.id && players.has(f.user)) { sendTo(p.ws, { t: 'fbusy' }); return; }
    for (const o of furnaces.values()) if (o.user === p.id) o.user = 0;
    f.user = p.id;
    sendTo(p.ws, { t: 'fopen', key, slots: f.slots, burn: f.burn, prog: f.prog });
  },
  fput(p, m) {
    const f = furnaces.get(m.key);
    if (!f || f.user !== p.id || !Array.isArray(m.slots) || m.slots.length !== 3) return;
    const out = [];
    for (const st of m.slots) {
      if (st == null) { out.push(null); continue; }
      if (typeof st !== 'object' || !validItem(st.b) || !Number.isInteger(st.n) || st.n < 1 || st.n > 64) return;
      out.push({ b: st.b, n: st.n });
    }
    f.slots = out; f.burn = num(m.burn) ? Math.max(0, Math.min(64, m.burn)) : 0; f.prog = num(m.prog) ? Math.max(0, Math.min(1, m.prog)) : 0; dirty = true;
  },
  fclose(p, m) { const f = furnaces.get(m.key); if (f && f.user === p.id) f.user = 0; },
  // ベッドに入った・出た
  sleep(p, m) {
    if (m.v && p.dim !== 0) { sendTo(p.ws, { t: 'wake', msg: '寝られるのは地上だけ' }); return; }
    if (!!m.v === !!p.sleep) return;
    p.sleep = !!m.v;
    if (p.sleep) {
      const ps = [...players.values()].filter(q => q.y > -50 && q.dim === 0);
      broadcast({ t: 'chat', name: '', text: `${p.name} がベッドに入った（${ps.filter(q => q.sleep).length}/${ps.length}人）` });
      checkSleep();
    }
  },
  // 羊の毛を刈る（倒さずに羊毛が1〜3個取れる。毛は90秒ほどで生えそろう）
  shear(p, m) {
    const mob = mobs.get(m.id);
    if (!mob || mob.kind !== 'sheep' || mob.sheared || dist2(p, mob) > 36) return;
    mob.sheared = true; mob.shearAt = Date.now();
    broadcast({ t: 'mshear', id: mob.id, v: 1 });
    spawnItem({ b: WOOL, n: 1 + Math.floor(Math.random() * 3), x: mob.x, y: mob.y + 0.6, z: mob.z, vx: 0, vy: 2.5, vz: 0, delay: 0.4 }, p.id);
  },
  // アイテムを捨てる
  drop(p, m) {
    if (!validItem(m.b) || !Number.isInteger(m.n) || m.n < 1 || m.n > 64) return;
    if (![m.x, m.y, m.z, m.vx, m.vy, m.vz].every(num)) return;
    spawnItem({ b: m.b, n: m.n, d: m.d, x: m.x, y: m.y, z: m.z, vx: m.vx, vy: m.vy, vz: m.vz, delay: 1.5 }, p.id);
  },
  // アイテムを拾う（先に届いた1人だけがもらえる）
  pick(p, m) {
    const it = items.get(m.id);
    if (!it || it.dim !== p.dim) return;
    items.delete(m.id);
    broadcast({ t: 'rm', id: m.id });
    sendTo(p.ws, { t: 'give', b: it.b, n: it.n, d: it.d });
  },
  // アイテムが地面に落ち着いた位置（後から入った人にも正しい場所で見せるため）
  rest(p, m) {
    const it = items.get(m.id);
    if (!it || it.by !== p.id || ![m.x, m.y, m.z].every(num)) return;
    it.x = m.x; it.y = m.y; it.z = m.z; it.vx = it.vy = it.vz = 0;
  },
  pos(p, m) {
    if (![m.x, m.y, m.z, m.yaw, m.pitch].every(num)) return;
    p.x = m.x; p.y = m.y; p.z = m.z; p.yaw = m.yaw; p.pitch = m.pitch; p.sn = m.sn ? 1 : 0; p.moved = true;
    if (typeof m.eq === 'string' && /^[0-7]{4}$/.test(m.eq)) p.eq = m.eq;
    p.held = Number.isInteger(m.h) ? m.h : 0;   // 手に持っている物（紅炎の大剣の判定用）   // 着ている防具（他の人に見せる用）
  },
  chat(p, m) {
    const text = clean(m.text, 100);
    if (text) broadcast({ t: 'chat', name: p.name, text });
  },
  // ---- 戦闘 ----
  // プレイヤーを殴った → 殴られた本人のブラウザに伝える（体力は各自のブラウザが持っている）
  hit(p, m) {
    if (Number.isInteger(m.h)) p.held = m.h;   // 殴った時に持っていた物（止まったまま持ち替えた直後でも合うように）
    if (p.bw && !bwCanHit(p, players.get(m.id))) return;   // ベッドウォーズ: 同じチーム・試合の外・脱落した人は殴れない
    const q = players.get(m.id);
    if (!q || q === p || q.dim !== p.dim || !num(m.dmg) || dist2(p, q) > (m.ranged ? 60 * 60 : 36)) return;   // ranged: 矢
    sendTo(q.ws, { t: 'hurt', dmg: Math.max(1, Math.min(15, Math.floor(m.dmg))), slow: m.slow && m.ranged ? 4 : 0, kx: clampK(m.kx), kz: clampK(m.kz), ky: num(m.ky) ? Math.max(0, Math.min(14, m.ky)) : 0, cause: p.name });
    if (m.burn && (p.eq === '6666' || p.held === 155 || p.held === 172) && !m.ranged) { q.burn = 3; q.burnBy = p.name; }   // 172=毒の短剣   // 紅炎の全身で殴られた: 3秒燃える
  },
  // モブを殴った → 体力はサーバーが持つ
  mhit(p, m) {
    const mob = mobs.get(m.id);
    if (!mob || mob.dim !== p.dim || !num(m.dmg)) return;
    mob.hp -= Math.max(1, Math.min(12, Math.floor(m.dmg)));
    if (m.burn && (p.eq === '6666' || p.held === 155)) { mob.burn = 3; mob.burnBy = p.id; }   // 紅炎の全身か紅炎の大剣
    if (mob.hp > 0) { broadcast({ t: 'mhurt', id: mob.id, kx: clampK(m.kx), kz: clampK(m.kz), hp: mob.hp }); return; }
    killMob(mob, p.id);
  },
  // ゾンビが誰かを殴った（ゾンビを動かしているブラウザからの報告）
  mattack(p, m) {
    const mob = mobs.get(m.id), q = players.get(m.target);
    if (!mob || mob.owner !== p.id || !MOB_DEF[mob.kind].hostile || !q || dist2(mob, q) > (m.ranged ? 30 * 30 : 16)) return;
    const l = Math.hypot(q.x - mob.x, q.z - mob.z) || 1;
    const def = MOB_DEF[mob.kind], kb = m.ranged ? 4 : 5;
    sendTo(q.ws, { t: 'hurt', dmg: def.atk, kx: (q.x - mob.x) / l * kb, kz: (q.z - mob.z) / l * kb, cause: def.name, pierce: def.pierce || 0 });
  },
  // 矢を撃った（他の人の画面にも同じ矢を飛ばすための合図。当たり判定は撃った側がやる）
  shoot(p, m) {
    if (![m.x, m.y, m.z, m.vx, m.vy, m.vz].every(num) || dist2(p, m) > 40 * 40) return;
    bDim({ t: 'arrow', x: m.x, y: m.y, z: m.z, vx: m.vx, vy: m.vy, vz: m.vz, k: [1, 2, 3, 4, 5, 6, 7].includes(m.k) ? m.k : 0 }, p.ws);
  },
  // 爆発した（タルボム・爆薬）。壊すブロックは sets で別に届く。ここでは合図を配って、巻き込まれたモブにダメージを与える。
  // プレイヤーへのダメージは、合図を受けた各自のブラウザが自分との距離で計算する
  boom(p, m) {
    if (![m.x, m.y, m.z, m.r].every(num) || m.r < 1 || m.r > 5 || dist2(p, m) > 64 * 64) return;
    const pw = num(m.pw) ? Math.max(0.2, Math.min(1, m.pw)) : 1;   // 強さの倍率（おかかっぱの岩・紅炎の矢は弱め）
    const pi = num(m.pi) ? Math.max(0, Math.min(0.5, m.pi)) : 0;   // 防具を無視する割合
    bDim({ t: 'boom', x: m.x, y: m.y, z: m.z, r: m.r, fake: m.fake ? 1 : 0, pw, pi }, p.ws);
    if (m.fake || m.nb) return;   // nb: モブには当たらない（おかかっぱの岩）   // 門が開く時の見た目だけの爆発: モブにもダメージなし
    const self = mobs.get(m.mob);
    if (self && self.owner === p.id && self.kind === 'boomer') { mobs.delete(self.id); broadcast({ t: 'mrm', id: self.id }); }   // 自爆したタルボム（何も落とさない）
    const R = m.r * 1.8;
    for (const mob of [...mobs.values()]) {
      const d = Math.hypot(mob.x - m.x, mob.y - m.y, mob.z - m.z);
      if (d >= R || mob.dim !== p.dim) continue;
      mob.hp -= Math.min(MOB_DEF[mob.kind].boss ? 10 : 99, Math.ceil(24 * pw * (1 - d / R)));   // ボスは爆発1回で最大10まで
      if (mob.hp <= 0) killMob(mob, p.id);
      else broadcast({ t: 'mhurt', id: mob.id, kx: clampK((mob.x - m.x) / (d || 1) * 6), kz: clampK((mob.z - m.z) / (d || 1) * 6), hp: mob.hp });
    }
  },
  // 爆薬に火がついた（他の人の画面にも点滅する爆薬を見せる）
  fuse(p, m) {
    if (![m.x, m.y, m.z].every(Number.isInteger) || !num(m.s) || m.s < 0 || m.s > 5) return;
    bDim({ t: 'fuse', x: m.x, y: m.y, z: m.z, s: m.s }, p.ws);
  },
  // 別の世界へ移る。行き先の中身一式を返し、他の人には「この人は今どの世界にいるか」を知らせる
  dim(p, m) {
    if (!Number.isInteger(m.d) || m.d < 0 || m.d >= 3 || m.d === p.dim || p.bw) return;   // ベッドウォーズの人・試合場へは移れない
    for (const c of chests.values()) if (c.user === p.id) c.user = 0;
    p.sleep = false;
    p.dim = m.d; p.y = -100; p.moved = false;   // 新しい世界での位置は、次の位置報告で決まる
    curDim = p.dim;
    broadcast({ t: 'pdim', id: p.id, dim: p.dim }, p.ws);
    sendTo(p.ws, { t: 'dim', ...dimState(p) });
  },
  bwready(p, m) {   // 準備完了の切り替え（待機中だけ）
    if (!p.bw || (bw.st !== 'wait' && bw.st !== 'count')) return;
    p.bw.ready = !!m.v; bwSend();
  },
  bwgo(p) {   // ホストが開始を押した: ほかの全員が準備完了なら秒読み
    if (!p.bw || bw.st !== 'wait') return;
    if (bwHost() !== p) { sendTo(p.ws, { t: 'bwmsg', text: '開始できるのはホストだけ' }); return; }
    if (bwPlayers().length < 2) { sendTo(p.ws, { t: 'bwmsg', text: '2人以上いないと始められない' }); return; }
    if (!bwAllReady()) { sendTo(p.ws, { t: 'bwmsg', text: 'まだ準備ができていない人がいる' }); return; }
    { const ps = bwPlayers(); if (ps.every(q => q.bw.pick >= 0 && q.bw.pick === ps[0].bw.pick)) { sendTo(p.ws, { t: 'bwmsg', text: '全員が同じチームになっている。2チーム以上に分けてね' }); return; } }
    bw.st = 'count'; bw.cd = 5; bwSend();
  },
  bwteam(p, m) {   // ホストが参加者のチームを決める（-1 = おまかせ）
    if (!p.bw || bw.st !== 'wait' || bwHost() !== p) return;
    const q = players.get(m.id);
    if (!q || !q.bw || !Number.isInteger(m.team) || m.team < -1 || m.team > 3) return;
    if (m.team >= 0 && bwPlayers().filter(o => o !== q && o.bw.pick === m.team).length >= 4) { sendTo(p.ws, { t: 'bwmsg', text: BW_TEAMS[m.team] + 'チームはもう4人いる' }); return; }
    q.bw.pick = m.team; bwSend();
  },
  bwup(p, m) {   // チーム強化を買った（支払いはブラウザ側）
    const MAX = { forge: 5, sharp: 3, prot: 4, heal: 2, tower: 3, alarm: 1, bed: 3, revive: 2 }, NM = { forge: '資源の強化', sharp: '鋭い刃', prot: '守りの加護', heal: '回復の泉', tower: '防衛塔', alarm: '警報の鐘', bed: 'ベッドの結界', revive: '素早い復活' };
    if (m.k === 'bed' && p.bw && p.bw.team >= 0 && !bw.beds[p.bw.team]) { sendTo(p.ws, { t: 'bwmsg', text: 'ベッドがもう無い' }); return; }
    if (!p.bw || bw.st !== 'play' || p.bw.team < 0 || p.bw.out || !MAX[m.k]) return;
    const up = bw.up[p.bw.team], lv = up[m.k] || 0;
    if (lv >= MAX[m.k]) return;
    up[m.k] = lv + 1;
    for (const q of bwPlayers()) if (q.bw.team === p.bw.team) sendTo(q.ws, { t: 'chat', name: '', text: `${p.name} がチーム強化「${NM[m.k]}」を買った` });
    bwSend();
  },
  bwdie(p, m) {   // ベッドウォーズで倒れた: ベッドがあれば5秒後に復活、無ければ脱落
    if (!p.bw) return;
    const cause = clean(m.cause, 20);
    curDim = BW_DIM; bDim({ t: 'chat', name: '', text: cause ? `${p.name} が倒れた（${cause}）` : `${p.name} が倒れた` });
    if (bw.st !== 'play' || p.bw.team < 0 || p.bw.out) return;
    if (bw.beds[p.bw.team]) sendTo(p.ws, { t: 'bwres', wait: [5, 3, 1][bw.up[p.bw.team].revive || 0] });
    else { p.bw.out = true; sendTo(p.ws, { t: 'bwout' }); bDim({ t: 'chat', name: '', text: `${p.name} は脱落した` }); bwCheckWin(); }
    bwSend();
  },
  died(p, m) {
    const cause = clean(m.cause, 20);
    broadcast({ t: 'chat', name: '', text: cause ? `${p.name} が倒れた（${cause}）` : `${p.name} が倒れた` });
  },
  // ---- モブ ----
  // 「近くに湧かせて」と頼まれたブラウザが、地形を見て決めた場所を返してくる
  spawn(p, m) {
    if (!MOB_DEF[m.kind] || ![m.x, m.y, m.z].every(num) || dist2(p, m) > 64 * 64 || mobs.size >= 80) return;
    const mob = { id: nextMob++, kind: m.kind, x: m.x, y: m.y, z: m.z, yaw: 0, hp: MOB_DEF[m.kind].hp, owner: p.id, dim: p.dim };
    mobs.set(mob.id, mob);
    bDim({ t: 'mob', m: mob });
  },
  // 担当しているモブの現在位置
  mobs(p, m) {
    if (!Array.isArray(m.l)) return;
    for (const e of m.l.slice(0, 80)) {
      const mob = mobs.get(e[0]);
      if (!mob || mob.owner !== p.id || !e.slice(1, 5).every(num)) continue;
      mob.x = e[1]; mob.y = e[2]; mob.z = e[3]; mob.yaw = e[4]; mob.moved = true;
      mob.f = num(e[5]) ? e[5] : 0;   // タルボムの導火線の進み具合
    }
  },
};

// ---------- 接続の管理（連打制限・二重ログイン・接続確認） ----------
// 1人あたり・種類ごとの上限 [1秒に何回, まとめて何回まで]。超えた分は黙って捨てる。
// 普通に遊んでいて届く回数よりかなり多めにしてある（改造したブラウザからの連打・アイテム湧かせを防ぐ用）。
// チャットは制限しない。ここに無い種類は DEFAULT_RATE。新しい種類を足して回数が多いならここにも足すこと。
const RATE = {
  pos: [20, 40], mobs: [20, 40], set: [60, 120], pick: [30, 60], rest: [10, 30], drop: [10, 40],
  hit: [8, 16], mhit: [8, 16], mattack: [10, 20], spawn: [2, 10], died: [1, 3],
  dim: [1, 3], sets: [10, 30], sleep: [2, 6], shear: [4, 8], shoot: [8, 16], boom: [4, 12], fuse: [8, 20], copen: [4, 8], cput: [30, 60], cclose: [4, 8], bwdie: [2, 4], bwready: [4, 8], bwgo: [2, 4], bwteam: [10, 20], bwup: [20, 40], fopen: [4, 8], fput: [30, 60], fclose: [4, 8],
};
const DEFAULT_RATE = [30, 60];
const WORLD_LIMIT = 500000;   // これより遠い座標のブロック変更は受け付けない（クライアントのチャンク番号が壊れる範囲）
function allow(p, m) {
  if (players.get(p.id) !== p) return false;   // 二重ログインで切られた側の残りのメッセージ
  if (m.t === 'chat') return true;
  if (m.t === 'set' && !(Math.abs(m.x) <= WORLD_LIMIT && Math.abs(m.z) <= WORLD_LIMIT)) return false;
  const [rate, burst] = RATE[m.t] || DEFAULT_RATE, now = Date.now();
  const b = p.bucket || (p.bucket = {}), s = b[m.t] || (b[m.t] = { tk: burst, at: now });
  s.tk = Math.min(burst, s.tk + (now - s.at) / 1000 * rate); s.at = now;
  if (s.tk < 1) return false;
  s.tk--;
  return true;
}
// 同じブラウザ（cid が同じ）から同じ名前でまた入ってきたら、古い方を切る（別タブ・回線断で残った接続）。
// 同じブラウザでも名前が違えば別プレイヤー扱い（タブ2つで2人プレイの確認ができるように）。
// 別の人と名前がかぶったら「名前(2)」にして区別する。
function admit(name, cid) {
  if (cid) for (const q of players.values()) if (q.cid === cid && q.base === name) {
    players.delete(q.id);
    broadcast({ t: 'leave', id: q.id });
    console.log(`二重ログインのため切断: ${q.name}`);
    q.ws.close(4000, 'duplicate');   // 4000 を受け取ったブラウザは自動で入り直さない
  }
  let n = name, k = 2;
  while ([...players.values()].some(q => q.name === n)) n = `${name}(${k++})`;
  return n;
}
// 接続確認: 20秒ごとに ping を送り、次の回までに返事が無い接続は切る
// （スマホのスリープや回線断で、いない人がずっと立ったままになるのを防ぐ）
setInterval(() => {
  for (const ws of wss.clients) {
    if (!ws.isAlive) { ws.terminate(); continue; }
    ws.isAlive = false;
    try { ws.ping(); } catch (e) {}
  }
}, 20000);

wss.on('connection', ws => {
  let p = null;
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });
  ws.on('message', raw => {
    let m;
    try { m = JSON.parse(raw); } catch (e) { return; }
    if (!m || typeof m !== 'object') return;
    if (!p) {
      if (m.t !== 'join') return;
      const cid = clean(m.cid, 40), base = clean(m.name, 16) || 'プレイヤー';
      p = { id: nextPlayer++, name: admit(base, cid), base, cid, x: 0, y: -100, z: 0, yaw: 0, pitch: 0, sn: 0, eq: '0000', sleep: false, dim: 0, ws, moved: false };
      if (m.mode === 'bw') { p.dim = BW_DIM; p.bw = { team: -1, out: false, ready: false, pick: -1 }; }   // ベッドウォーズで入った: 試合場の待合室へ
      sendTo(ws, { t: 'init', id: p.id, seed, tod, ...dimState(p) });
      players.set(p.id, p);
      broadcast({ t: 'join', id: p.id, name: p.name, dim: p.dim }, ws);
      if (p.bw) bwSend();
      console.log(`参加: ${p.name} (${players.size}人)`);
      return;
    }
    const h = handlers[m.t];
    curDim = p.dim;
    if (h && allow(p, m)) h(p, m);
  });
  ws.on('close', () => {
    if (!p || players.get(p.id) !== p) return;   // 二重ログインで切った側は admit で退出済み
    players.delete(p.id);
    for (const c of chests.values()) if (c.user === p.id) c.user = 0;   // 開いたまま切断したチェストを解放
    broadcast({ t: 'leave', id: p.id });
    if (p.bw) { bwCheckWin(); bwSend(); }
    if (!players.size) mobs.clear();   // 誰もいなくなったらモブは消す
    else checkSleep();                 // 起きていた人が抜けて、残り全員が寝ている場合
    console.log(`退出: ${p.name} (${players.size}人)`);
  });
  ws.on('error', () => {});
});

// 位置は 1秒に10回、動いた人の分だけまとめて配る
setInterval(() => {
  const l = Array.from({ length: DIM_COUNT }, () => []), ml = Array.from({ length: DIM_COUNT }, () => []);   // 世界ごとに分けて配る
  for (const p of players.values()) if (p.moved) { p.moved = false; l[p.dim].push([p.id, p.x, p.y, p.z, p.yaw, p.pitch, p.sn, p.eq]); }
  for (const m of mobs.values()) if (m.moved) { m.moved = false; ml[m.dim].push([m.id, m.x, m.y, m.z, m.yaw, m.f || 0]); }
  for (curDim = 0; curDim < DIM_COUNT; curDim++) {
    if (l[curDim].length) bDim({ t: 'ps', l: l[curDim] });
    if (ml[curDim].length) bDim({ t: 'ms', l: ml[curDim] });
  }
}, 100);
// モブの管理: 担当の割り当て、湧かせる依頼、朝になったらゾンビを消す
setInterval(() => {
  const all = [...players.values()].filter(p => p.y > -50);
  const night = isNight();
  for (const m of mobs.values()) {
    curDim = m.dim;
    const ps = all.filter(p => p.dim === m.dim);   // 同じ世界にいる人だけが相手
    let near = null, nd = Infinity;
    for (const p of ps) { const d = dist2(m, p); if (d < nd) { nd = d; near = p; } }
    const gone = !near || nd > 96 * 96 || (m.dim === 0 && !night && MOB_DEF[m.kind].hostile && Math.random() < 0.4);   // 誰もいない・朝のゾンビ
    if (gone) { mobs.delete(m.id); broadcast({ t: 'mrm', id: m.id }); continue; }
    if (m.sheared && Date.now() - m.shearAt > (FAST ? 2000 : 90000)) { m.sheared = false; broadcast({ t: 'mshear', id: m.id, v: 0 }); }   // 羊の毛が生えそろう
    if (m.kind === 'chicken' && Math.random() < (FAST ? 0.5 : 0.02)) spawnItem({ b: 137, n: 1, x: m.x, y: m.y + 0.2, z: m.z, vx: 0, vy: 1, vz: 0, delay: 0.4 }, 0);   // 鶏が卵を産む（1羽あたり平均2分半に1個）
    const owner = players.get(m.owner);
    if (!owner || owner.dim !== m.dim || dist2(m, owner) > nd + 24 * 24) { m.owner = near.id; broadcast({ t: 'mown', id: m.id, owner: near.id }); }   // 一番近い人が動かす
  }
  // 地底: 遺跡の大広間に近づいた人がいて、まだ倒していなければ、おかかっぱを台の上に出す
  for (const p of all) {
    if (p.dim !== 1) continue;
    const c = ruinCenter(Math.floor(p.x), Math.floor(p.z));
    if (!c) continue;
    const key = c.x + ',' + c.z;
    if (cleared.has(key) || (p.x - c.x - 0.5) ** 2 + (p.z - c.z - 0.5) ** 2 > 22 * 22 || Math.abs(p.y - c.y) > 10) continue;
    if ([...mobs.values()].some(m => m.ruin === key)) continue;
    const mob = { id: nextMob++, kind: 'okakappa', x: c.x + 0.5, y: c.y + 1, z: c.z + 0.5, yaw: 0, hp: MOB_DEF.okakappa.hp, owner: p.id, dim: 1, ruin: key, ry: c.y };
    mobs.set(mob.id, mob);
    curDim = 1; bDim({ t: 'mob', m: mob });
  }
  if (mobs.size >= 80) return;
  for (const p of all) {
    if (p.dim !== 0) continue;   // 別世界の普通のモブはまだ無い
    let z = 0, a = 0;
    for (const m of mobs.values()) if (m.dim === 0 && dist2(m, p) < 64 * 64) { if (MOB_DEF[m.kind].hostile) z++; else a++; }
    if (night && z < 5) { const r = Math.random(); sendTo(p.ws, { t: 'wantspawn', kind: r < 0.4 ? 'zombie' : r < 0.6 ? 'spider' : r < 0.8 ? 'skeleton' : r < 0.92 ? 'boomer' : 'wisp' }); }   // ゾンビ4割・クモ2割・スケルトン2割・タルボム1.2割・カスミ0.8割
    else if (!night && a < 6) sendTo(p.ws, { t: 'wantspawn', kind: ANIMALS[Math.floor(Math.random() * ANIMALS.length)] });
  }
}, FAST ? 300 : 3000);
// 作物: 育ち途中の小麦を、ときどき1段階進める（植えてから収穫までおよそ4分）
setInterval(() => {
  for (const key of crops) {
    if (Math.random() > (FAST ? 1 : 0.06)) continue;
    const b = edits.get(key) + 1;
    edits.set(key, b); dirty = true;
    if (!growing(b)) crops.delete(key);
    const { d, x, y, z } = pk(key);
    curDim = d;
    bDim({ t: 'set', x, y, z, b });
  }
}, FAST ? 300 : 5000);
// 苗木: ときどき、オンラインの誰か1人に「この苗木を木にして」と頼む（平均3分ほど）。
// サーバーは地形を知らないので、周りの空きを確かめて木を組み立てるのは頼まれたブラウザ。sets で結果が返ってくる
setInterval(() => {
  const all = [...players.values()].filter(p => p.y > -50);
  for (const key of saplings) {
    if (edits.get(key) !== SAPLING) { saplings.delete(key); continue; }
    if (Math.random() > (FAST ? 1 : 0.03)) continue;
    const { d, x, y, z } = pk(key), ps = all.filter(p => p.dim === d);
    if (!ps.length) continue;   // その世界に誰もいなければ、育つのは誰か来てから
    let near = ps[0], nd = Infinity;
    for (const p of ps) { const d = (p.x - x) ** 2 + (p.z - z) ** 2; if (d < nd) { nd = d; near = p; } }
    sendTo(near.ws, { t: 'grow', x, y, z });
  }
  if (!isNight()) for (const p of players.values()) if (p.sleep) { p.sleep = false; sendTo(p.ws, { t: 'wake' }); }   // 朝になったら起こす
}, FAST ? 300 : 5000);
// 時刻を進めて、5秒ごとに全員の時計を合わせる。古いアイテムも消す
setInterval(() => {
  tod = (tod + 5 / DAYLEN) % 1; dirty = true;
  broadcast({ t: 'tod', v: tod });
  const now = Date.now();
  for (const it of items.values()) if (now - it.born > ITEM_TTL * 1000) { items.delete(it.id); broadcast({ t: 'rm', id: it.id }); }
}, 5000);

server.listen(PORT, () => console.log(`起動: ポート ${PORT}`));
