/* Peta Berbicara: prototipe.
   Seluruh data dibangkitkan secara sintetis di peramban. Di produksi: PostGIS + vector tiles (Martin),
   LLM memilih alat analisis; di sini pengenalan kalimat memakai kata kunci. */
(() => {
'use strict';

/* ================= 1. util ================= */
const $ = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => Array.from(r.querySelectorAll(s));
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const lerp = (a, b, t) => a + (b - a) * t;
const smoothstep = t => { t = clamp(t, 0, 1); return t * t * (3 - 2 * t); };
const NF0 = new Intl.NumberFormat('id-ID', { maximumFractionDigits: 0 });
const NF1 = new Intl.NumberFormat('id-ID', { minimumFractionDigits: 1, maximumFractionDigits: 1 });
const NF2 = new Intl.NumberFormat('id-ID', { minimumFractionDigits: 2, maximumFractionDigits: 2 });
const f0 = n => NF0.format(n), f1 = n => NF1.format(n), f2 = n => NF2.format(n);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const sleep = ms => new Promise(r => setTimeout(r, ms));
const reduceMotion = () => window.matchMedia && matchMedia('(prefers-reduced-motion: reduce)').matches;
function el(tag, cls, html) { const e = document.createElement(tag); if (cls) e.className = cls; if (html != null) e.innerHTML = html; return e; }
function ringkas(n) {
  if (n >= 1e6) return f1(n / 1e6) + ' juta';
  if (n >= 1e4) return f0(n / 1e3) + ' ribu';
  if (n >= 1e3) return f1(n / 1e3) + ' ribu';
  return f0(Math.round(n / 10) * 10);
}
function mulberry32(a) { return function () { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
function makeNoise(seed) {
  const r = mulberry32(seed), N = 256, p = new Float32Array(N * N);
  for (let i = 0; i < p.length; i++) p[i] = r();
  const g = (i, j) => p[((j & 255) * N) + (i & 255)];
  return (x, y) => {
    const xi = Math.floor(x), yi = Math.floor(y), u = smoothstep(x - xi), v = smoothstep(y - yi);
    return (g(xi, yi) * (1 - u) + g(xi + 1, yi) * u) * (1 - v) + (g(xi, yi + 1) * (1 - u) + g(xi + 1, yi + 1) * u) * v;
  };
}

/* ================= 2. dunia sintetis ================= */
const W = 24, H = 17, CELL = 0.1, GX = 240, GY = 170, NCELL = GX * GY;   // km
const ORIGIN = { lon: 110.30, lat: -7.08 }, KM_LON = 110.49, KM_LAT = 110.57;
const toLonLat = (x, y) => ({ lon: ORIGIN.lon + x / KM_LON, lat: ORIGIN.lat + y / KM_LAT });
const fmtLL = (x, y) => { const p = toLonLat(x, y); return `${Math.abs(p.lat).toFixed(4)}° LS, ${p.lon.toFixed(4)}° BT`; };
const cellOf = (x, y) => { const gx = Math.floor(x / CELL), gy = Math.floor(y / CELL); return (gx < 0 || gy < 0 || gx >= GX || gy >= GY) ? -1 : gy * GX + gx; };

const rnd = mulberry32(20261216);
const nzA = makeNoise(7), nzB = makeNoise(13), nzC = makeNoise(29);
const fbm = (x, y) => 0.55 * nzC(x, y) + 0.3 * nzC(x * 2.1 + 5, y * 2.1 + 9) + 0.15 * nzC(x * 4.3 + 11, y * 4.3 + 2);
const coastY = x => 14.3 + 0.7 * Math.sin(x * 0.55 + 1.2) + 0.35 * Math.sin(x * 1.7) + (nzA(x * 0.6, 3.3) - 0.5) * 0.8;
const RIVERS = [{ x0: 5.5, a: 0.9, f: 0.6, ph: 0.3 }, { x0: 11.8, a: 1.2, f: 0.45, ph: 2.1 }, { x0: 18.6, a: 0.8, f: 0.7, ph: 4.0 }];
const riverX = (r, y) => r.x0 + r.a * Math.sin(y * r.f + r.ph) + y * 0.05;
const riverDist = (x, y) => { let m = 9; for (const r of RIVERS) m = Math.min(m, Math.abs(x - riverX(r, y))); return m; };

function elevation(x, y) {
  const d = coastY(x) - y;                       // km ke daratan
  if (d <= 0) return d * 6 - 0.3;                // laut
  let e = 0.2 + 1.2 * Math.pow(d, 1.1);
  e += 160 * smoothstep((d - 8.5) / 6.5) * (0.6 + 0.8 * nzB(x * 0.35, y * 0.35));
  e += (fbm(x * 0.9, y * 0.9) - 0.5) * 1.4 * Math.min(1, d / 2);
  if (d < 9) { const rd = riverDist(x, y); e -= 1.4 * Math.exp(-(rd * rd) / (2 * 0.25 * 0.25)) * Math.min(1, d / 1.2); }
  return Math.max(-0.3, e);
}
function density(x, y) {   // jiwa/km²
  const g = (cx, cy, s) => Math.exp(-((x - cx) ** 2 + (y - cy) ** 2) / (2 * s * s));
  return 1200 + 14000 * g(11.2, 11.0, 3.6) + 7000 * g(17.5, 7.5, 2.8) + 4500 * g(5, 8, 2.5);
}
const elev = new Float32Array(NCELL), land = new Uint8Array(NCELL), pop = new Float32Array(NCELL);
let totalPop = 0, landCells = 0;
for (let gy = 0; gy < GY; gy++) for (let gx = 0; gx < GX; gx++) {
  const x = (gx + .5) * CELL, y = (gy + .5) * CELL, c = gy * GX + gx, e = elevation(x, y);
  elev[c] = e;
  if (coastY(x) - y > 0) {
    land[c] = 1; landCells++;
    const slope = e > 80 ? 0.15 : e > 40 ? 0.5 : 1;
    pop[c] = density(x, y) * (0.75 + 0.5 * nzA(x * 1.3, y * 1.3)) * slope * CELL * CELL;
    totalPop += pop[c];
  }
}
const landArea = landCells * CELL * CELL;

/* ---- jaringan jalan ---- */
const DX = 0.121, ANG = -14 * Math.PI / 180, CA = Math.cos(ANG), SA = Math.sin(ANG);
let nodeX = [], nodeY = [];
const IR = 200, JR = 170, NI = 2 * IR + 1;
const gridId = new Int32Array(NI * (2 * JR + 1)).fill(-1);
const gk = (i, j) => (j + JR) * NI + (i + IR);
for (let j = -JR; j <= JR; j++) for (let i = -IR; i <= IR; i++) {
  const px = i * DX, py = j * DX;
  const x = 12 + (px * CA - py * SA) + (rnd() - 0.5) * 0.03, y = 8.5 + (px * SA + py * CA) + (rnd() - 0.5) * 0.03;
  if (x < 0.1 || x > W - 0.1 || y < 0.1 || y > H - 0.1) continue;
  if (y > coastY(x) - 0.05) continue;
  gridId[gk(i, j)] = nodeX.length; nodeX.push(x); nodeY.push(y);
}
let ea = [], eb = [], ecls = [];
for (let j = -JR; j <= JR; j++) for (let i = -IR; i <= IR; i++) {
  const a = gridId[gk(i, j)]; if (a < 0) continue;
  for (let dir = 0; dir < 2; dir++) {
    const ii = i + (dir === 0 ? 1 : 0), jj = j + (dir === 1 ? 1 : 0);
    if (ii > IR || jj > JR) continue;
    const b = gridId[gk(ii, jj)]; if (b < 0) continue;
    const line = dir === 0 ? j : i;                         // baris/kolom tempat ruas berada
    const cls = (line % 14 === 0) ? 1 : (line % 7 === 0) ? 2 : 3;
    const mx = (nodeX[a] + nodeX[b]) / 2, my = (nodeY[a] + nodeY[b]) / 2;
    const r = rnd();
    if (cls === 3 || cls === 2) {
      const dens = density(mx, my), p = (cls === 3 ? 0.03 : 0.01) + (cls === 3 ? 0.22 : 0.06) * (1 - Math.min(1, dens / 6000));
      if (r < p) continue;                                   // jaringan lebih jarang di kawasan renggang
      if (riverDist(mx, my) < 0.17 && ((i * 7 + j * 13) % 9 !== 0)) continue;   // sungai memotong jalan kecuali di jembatan
    }
    ea.push(a); eb.push(b); ecls.push(cls);
  }
}
/* simpan hanya komponen jaringan terbesar: tidak ada pulau jalan yang terputus */
{
  const n0 = nodeX.length, par = new Int32Array(n0); for (let i = 0; i < n0; i++) par[i] = i;
  const find = a => { while (par[a] !== a) { par[a] = par[par[a]]; a = par[a]; } return a; };
  for (let k = 0; k < ea.length; k++) { const ra = find(ea[k]), rb = find(eb[k]); if (ra !== rb) par[ra] = rb; }
  const size = new Map(); for (let n = 0; n < n0; n++) { const r = find(n); size.set(r, (size.get(r) || 0) + 1); }
  let best = -1, bs = 0; for (const [r, c] of size) if (c > bs) { bs = c; best = r; }
  const remap = new Int32Array(n0).fill(-1), nx2 = [], ny2 = []; let m = 0;
  for (let n = 0; n < n0; n++) if (find(n) === best) { remap[n] = m++; nx2.push(nodeX[n]); ny2.push(nodeY[n]); }
  const ea2 = [], eb2 = [], ec2 = [];
  for (let k = 0; k < ea.length; k++) if (remap[ea[k]] >= 0 && remap[eb[k]] >= 0) { ea2.push(remap[ea[k]]); eb2.push(remap[eb[k]]); ec2.push(ecls[k]); }
  nodeX = nx2; nodeY = ny2; ea = ea2; eb = eb2; ecls = ec2;
}
const NN = nodeX.length;
const isArteriNode = new Uint8Array(NN);
const E = ea.length;
const EA = Int32Array.from(ea), EB = Int32Array.from(eb), ECLS = Uint8Array.from(ecls);
const ELEN = new Float32Array(E), EMX = new Float32Array(E), EMY = new Float32Array(E), ECELL = new Int32Array(E);
for (let k = 0; k < E; k++) {
  const a = EA[k], b = EB[k];
  ELEN[k] = Math.hypot(nodeX[a] - nodeX[b], nodeY[a] - nodeY[b]);
  EMX[k] = (nodeX[a] + nodeX[b]) / 2; EMY[k] = (nodeY[a] + nodeY[b]) / 2; ECELL[k] = cellOf(EMX[k], EMY[k]);
  if (ECLS[k] === 1) { isArteriNode[a] = 1; isArteriNode[b] = 1; }
}
const NX = Float32Array.from(nodeX), NY = Float32Array.from(nodeY);
const arteriNodes = []; for (let n = 0; n < NN; n++) if (isArteriNode[n]) arteriNodes.push(n);

/* indeks spasial ruas (bucket 1 km, CSR) */
const NBX = W, NBY = H, NB = NBX * NBY;
const bStart = new Int32Array(NB + 1), bItems = new Int32Array(E);
{
  const cnt = new Int32Array(NB), bOf = new Int32Array(E);
  for (let k = 0; k < E; k++) { const b = clamp(Math.floor(EMY[k]), 0, NBY - 1) * NBX + clamp(Math.floor(EMX[k]), 0, NBX - 1); bOf[k] = b; cnt[b]++; }
  for (let b = 0; b < NB; b++) bStart[b + 1] = bStart[b] + cnt[b];
  const pos = bStart.slice(0, NB);
  for (let k = 0; k < E; k++) bItems[pos[bOf[k]]++] = k;
}
/* graf untuk analisis jaringan */
const adjStart = new Int32Array(NN + 1), adjTo = new Int32Array(2 * E), adjLen = new Float32Array(2 * E);
{
  const deg = new Int32Array(NN);
  for (let k = 0; k < E; k++) { deg[EA[k]]++; deg[EB[k]]++; }
  for (let n = 0; n < NN; n++) adjStart[n + 1] = adjStart[n] + deg[n];
  const pos = adjStart.slice(0, NN);
  for (let k = 0; k < E; k++) {
    adjTo[pos[EA[k]]] = EB[k]; adjLen[pos[EA[k]]++] = ELEN[k];
    adjTo[pos[EB[k]]] = EA[k]; adjLen[pos[EB[k]]++] = ELEN[k];
  }
}
/* simpul terdekat tiap sel */
const NBK = 0.5, NBKX = Math.ceil(W / NBK), NBKY = Math.ceil(H / NBK), nodeBuckets = Array.from({ length: NBKX * NBKY }, () => []);
for (let n = 0; n < NN; n++) nodeBuckets[Math.floor(NY[n] / NBK) * NBKX + Math.floor(NX[n] / NBK)].push(n);
function nearNodes(x, y, r, cb) {
  const bx = Math.floor(x / NBK), by = Math.floor(y / NBK), R = Math.ceil(r / NBK);
  for (let yy = Math.max(0, by - R); yy <= Math.min(NBKY - 1, by + R); yy++) for (let xx = Math.max(0, bx - R); xx <= Math.min(NBKX - 1, bx + R); xx++) for (const n of nodeBuckets[yy * NBKX + xx]) cb(n);
}
const nodeOfCell = new Int32Array(NCELL).fill(-1), nodePop = new Float32Array(NN);
{
  const BS = NBK, nbx = NBKX, nby = NBKY, buckets = nodeBuckets;
  for (let c = 0; c < NCELL; c++) {
    if (!land[c]) continue;
    const x = ((c % GX) + .5) * CELL, y = (Math.floor(c / GX) + .5) * CELL, bx = Math.floor(x / BS), by = Math.floor(y / BS);
    let best = -1, bd = 1e9;
    for (let R = 1; R <= 4 && best < 0; R++)
      for (let yy = Math.max(0, by - R); yy <= Math.min(nby - 1, by + R); yy++)
        for (let xx = Math.max(0, bx - R); xx <= Math.min(nbx - 1, bx + R); xx++)
          for (const n of buckets[yy * nbx + xx]) { const d = (NX[n] - x) ** 2 + (NY[n] - y) ** 2; if (d < bd) { bd = d; best = n; } }
    nodeOfCell[c] = best;
    if (best >= 0) nodePop[best] += pop[c];
  }
}

/* ---- fasilitas dan mall eksisting ---- */
const FAC = [], FTYPE = ['Rumah sakit', 'Puskesmas', 'Sekolah'];
{
  const want = [26, 48, 90];
  for (let t = 0; t < 3; t++) {
    let got = 0, guard = 0;
    while (got < want[t] && guard++ < 50000) {
      const n = Math.floor(rnd() * NN);
      if (rnd() < density(NX[n], NY[n]) / 15000) { FAC.push({ x: NX[n], y: NY[n], t, c: cellOf(NX[n], NY[n]), n }); got++; }
    }
  }
}
const MALLS = [[11.0, 10.6], [17.4, 7.8], [5.2, 8.4], [13.5, 12.4], [8.5, 4.0]].map(([tx, ty]) => {
  let best = arteriNodes[0], bd = 1e9;
  for (const n of arteriNodes) { const d = (NX[n] - tx) ** 2 + (NY[n] - ty) ** 2; if (d < bd) { bd = d; best = n; } }
  return { x: NX[best], y: NY[best] };
});

/* ---- zonasi sintetis (blok 1 km) ---- */
const ZONES = {
  dagang: { label: 'Perdagangan dan jasa', color: '#b8447f', mall: 'ok' },
  permukiman: { label: 'Permukiman', color: '#e0b23c', mall: 'cond' },
  industri: { label: 'Industri', color: '#6c7a89', mall: 'no' },
  rth: { label: 'Ruang terbuka hijau', color: '#4f9a5b', mall: 'no' },
  lindung: { label: 'Kawasan lindung', color: '#2c6b4a', mall: 'no' },
  laut: { label: 'Laut', color: '#9bb8c9', mall: 'no' }
};
const blockZone = new Array(NB), blockLandFrac = new Float32Array(NB);
{
  const arteriInBlock = new Int32Array(NB);
  for (const n of arteriNodes) arteriInBlock[clamp(Math.floor(NY[n]), 0, NBY - 1) * NBX + clamp(Math.floor(NX[n]), 0, NBX - 1)]++;
  for (let by = 0; by < NBY; by++) for (let bx = 0; bx < NBX; bx++) {
    const b = by * NBX + bx; let lf = 0, de = 0, el = 0, cnt = 0;
    for (let gy = by * 10; gy < by * 10 + 10; gy++) for (let gx = bx * 10; gx < bx * 10 + 10; gx++) {
      const c = gy * GX + gx; cnt++; if (land[c]) { lf++; de += pop[c] / (CELL * CELL); el += elev[c]; }
    }
    blockLandFrac[b] = lf / cnt;
    const h = rnd(), avgD = lf ? de / lf : 0, avgE = lf ? el / lf : 0, cx = bx + .5, cy = by + .5;
    let z = 'permukiman';
    if (lf / cnt < 0.25) z = 'laut';
    else if (avgE > 110) z = 'lindung';
    else if (h < 0.05) z = 'rth';
    else if (cx > 15 && coastY(cx) - cy < 3.5 && h < 0.6) z = 'industri';
    else if (avgD > 7000 && arteriInBlock[b] > 0) z = 'dagang';
    else if (avgD > 4500 && arteriInBlock[b] > 0 && h > 0.6) z = 'dagang';
    blockZone[b] = z;
  }
}
const zoneAt = (x, y) => blockZone[clamp(Math.floor(y), 0, NBY - 1) * NBX + clamp(Math.floor(x), 0, NBX - 1)];
function areaName(x, y) {
  const d = coastY(x) - y, col = x < 8 ? 'Barat' : x < 16 ? 'Tengah' : 'Timur';
  return (d < 3.5 ? 'Pesisir ' : d < 9 ? 'Kota ' : 'Perbukitan ') + col;
}

/* ---- banjir: genangan terhubung ke laut ("bathtub") ---- */
const floodCache = new Map();
function floodFor(level) {
  const key = Math.round(level * 10);
  if (floodCache.has(key)) return floodCache.get(key);
  const mask = new Uint8Array(NCELL), q = new Int32Array(NCELL); let qh = 0, qt = 0;
  for (let c = 0; c < NCELL; c++) {
    if (!land[c] || elev[c] > level) continue;
    const gx = c % GX, gy = (c / GX) | 0;
    if ((gy < GY - 1 && !land[c + GX]) || (gy > 0 && !land[c - GX]) || (gx > 0 && !land[c - 1]) || (gx < GX - 1 && !land[c + 1])) { mask[c] = 1; q[qt++] = c; }
  }
  while (qh < qt) {
    const c = q[qh++], gx = c % GX, gy = (c / GX) | 0;
    const nb = [gy < GY - 1 ? c + GX : -1, gy > 0 ? c - GX : -1, gx > 0 ? c - 1 : -1, gx < GX - 1 ? c + 1 : -1];
    for (const n of nb) if (n >= 0 && land[n] && !mask[n] && elev[n] <= level) { mask[n] = 1; q[qt++] = n; }
  }
  const out = { mask, level, cells: qt };
  floodCache.set(key, out); return out;
}
const statCache = new Map();
function floodStats(level) {
  const key = Math.round(level * 10);
  if (statCache.has(key)) return statCache.get(key);
  const { mask, cells } = floodFor(level);
  let popHit = 0; const zonePop = new Map(); let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
  for (let c = 0; c < NCELL; c++) if (mask[c]) {
    popHit += pop[c];
    const gx = c % GX, gy = (c / GX) | 0, x = (gx + .5) * CELL, y = (gy + .5) * CELL, zn = areaName(x, y);
    zonePop.set(zn, (zonePop.get(zn) || 0) + pop[c]);
    if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
  }
  let roads = 0, km = 0; const byCls = [0, 0, 0, 0];
  for (let k = 0; k < E; k++) if (mask[ECELL[k]]) { roads++; km += ELEN[k]; byCls[ECLS[k]]++; }
  const fac = [0, 0, 0]; for (const f of FAC) if (mask[f.c]) fac[f.t]++;
  let top = null, tp = 0; for (const [k, v] of zonePop) if (v > tp) { tp = v; top = k; }
  const out = { level, area: cells * CELL * CELL, share: cells * CELL * CELL / landArea, pop: popHit, roads, km, byCls, fac, topZone: top, topPop: tp, bbox: cells ? [x0, y0, x1, y1] : null };
  statCache.set(key, out); return out;
}

/* ---- jaringan: Dijkstra multi-sumber ---- */
function dijkstra(sources, extra) {
  const dist = new Float32Array(NN).fill(Infinity);
  const cap = adjTo.length + NN + 64, hk = new Float32Array(cap), hn = new Int32Array(cap); let hs = 0;
  const xa = new Map();
  if (extra) for (const [a, b, len] of extra) { (xa.get(a) || xa.set(a, []).get(a)).push([b, len]); (xa.get(b) || xa.set(b, []).get(b)).push([a, len]); }
  const push = (k, v) => { let i = hs++; while (i > 0) { const p = (i - 1) >> 1; if (hk[p] <= k) break; hk[i] = hk[p]; hn[i] = hn[p]; i = p; } hk[i] = k; hn[i] = v; };
  for (const s of sources) { dist[s] = 0; push(0, s); }
  while (hs > 0) {
    const k = hk[0], v = hn[0]; hs--;
    if (hs > 0) { const lk = hk[hs], lv = hn[hs]; let i = 0; for (;;) { let c = 2 * i + 1; if (c >= hs) break; if (c + 1 < hs && hk[c + 1] < hk[c]) c++; if (hk[c] >= lk) break; hk[i] = hk[c]; hn[i] = hn[c]; i = c; } hk[i] = lk; hn[i] = lv; }
    if (k > dist[v]) continue;
    for (let p = adjStart[v]; p < adjStart[v + 1]; p++) { const u = adjTo[p], nd = k + adjLen[p]; if (nd < dist[u]) { dist[u] = nd; push(nd, u); } }
    const xs = xa.get(v); if (xs) for (const [u, len] of xs) { const nd = k + len; if (nd < dist[u]) { dist[u] = nd; push(nd, u); } }
  }
  return dist;
}
const CAPD = 10;
function accessMetrics(dist, thr = 2) {
  let sw = 0, s = 0, far = 0;
  for (let n = 0; n < NN; n++) { const w = nodePop[n]; if (!w) continue; const d = Math.min(CAPD, dist[n]); sw += w; s += w * d; if (d > thr) far += w; }
  return { mean: s / sw, shareFar: far / sw, farPop: far };
}
let _distArteri = null;
const distArteri = () => _distArteri || (_distArteri = dijkstra(arteriNodes));

/* ---- daya tampung untuk analisis mall ---- */
function catchment(x, y, r) {
  const gx0 = Math.max(0, Math.floor((x - r) / CELL)), gx1 = Math.min(GX - 1, Math.floor((x + r) / CELL));
  const gy0 = Math.max(0, Math.floor((y - r) / CELL)), gy1 = Math.min(GY - 1, Math.floor((y + r) / CELL)); let s = 0; const r2 = r * r;
  for (let gy = gy0; gy <= gy1; gy++) for (let gx = gx0; gx <= gx1; gx++) {
    const dx = (gx + .5) * CELL - x, dy = (gy + .5) * CELL - y; if (dx * dx + dy * dy <= r2) s += pop[gy * GX + gx];
  }
  return s;
}
let _maxCatch = 0;
const maxCatch = () => { if (_maxCatch) return _maxCatch; for (let by = 0; by < NBY; by++) for (let bx = 0; bx < NBX; bx++) if (blockLandFrac[by * NBX + bx] > 0.5) _maxCatch = Math.max(_maxCatch, catchment(bx + .5, by + .5, 3)); return _maxCatch; };

/* ================= 3. keadaan ================= */
const state = {
  layers: { genangan: false, dampak: false, fasilitas: true, mall: true, jalan: false, penduduk: false, zonasi: false, sungai: false, hujan: false, longsor: false },
  base: 'osm', dark: false, sel: null, baseUserSet: false, jalanTouched: false,
  level: 1.5, impact: false, point: null, proposals: [], cands: [], awaitMall: false,
  voice: 'speechSynthesis' in window, drawAll: false, busy: false
};
const view = { cx: W / 2, cy: H / 2, z: 30, zy: 30 };

/* ================= 4. kanvas pra-render ================= */
function mkCanvas(w, h) { const c = document.createElement('canvas'); c.width = w; c.height = h; return c; }
const TAU = Math.PI * 2;
const mx = (a, b, t, o) => { o[0] = a[0] + (b[0] - a[0]) * t; o[1] = a[1] + (b[1] - a[1]) * t; o[2] = a[2] + (b[2] - a[2]) * t; return o; };
function rampInto(R, e, o) {
  if (e <= R[0][0]) { o[0] = R[0][1][0]; o[1] = R[0][1][1]; o[2] = R[0][1][2]; return o; }
  for (let i = 1; i < R.length; i++) if (e <= R[i][0]) return mx(R[i - 1][1], R[i][1], (e - R[i - 1][0]) / (R[i][0] - R[i - 1][0]), o);
  const l = R[R.length - 1][1]; o[0] = l[0]; o[1] = l[1]; o[2] = l[2]; return o;
}
// interpolasi bilinear dari grid sel (pusat sel di (i+.5)*CELL), x,y dalam km
function bil(arr, x, y) {
  const fx = clamp(x / CELL - 0.5, 0, GX - 1.001), fy = clamp(y / CELL - 0.5, 0, GY - 1.001);
  const i = fx | 0, j = fy | 0, u = fx - i, v = fy - j, k = j * GX + i;
  return (arr[k] * (1 - u) + arr[k + 1] * u) * (1 - v) + (arr[k + GX] * (1 - u) + arr[k + GX + 1] * u) * v;
}
// elevasi dihaluskan (hanya sel darat) dan gradiennya (m per km), dipakai untuk bayangan bukit dan kontur
const elevS = new Float32Array(NCELL), gEx = new Float32Array(NCELL), gEy = new Float32Array(NCELL);
for (let gy = 0; gy < GY; gy++) for (let gx = 0; gx < GX; gx++) {
  const c = gy * GX + gx; let s = 0, w = 0;
  for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
    const cc = clamp(gy + dy, 0, GY - 1) * GX + clamp(gx + dx, 0, GX - 1); if (!land[cc]) continue;
    const ww = (dx ? 1 : 2) * (dy ? 1 : 2); s += elev[cc] * ww; w += ww;
  }
  elevS[c] = land[c] && w ? s / w : elev[c];
}
for (let gy = 0; gy < GY; gy++) for (let gx = 0; gx < GX; gx++) {
  const c = gy * GX + gx;
  gEx[c] = (elevS[gy * GX + Math.min(GX - 1, gx + 1)] - elevS[gy * GX + Math.max(0, gx - 1)]) / (2 * CELL);
  gEy[c] = (elevS[Math.min(GY - 1, gy + 1) * GX + gx] - elevS[Math.max(0, gy - 1) * GX + gx]) / (2 * CELL);
}
const coastCols = S => { const a = new Float32Array(GX * S); for (let i = 0; i < a.length; i++) a[i] = coastY((i + 0.5) * CELL / S); return a; };

/* ---- terrain beresolusi tinggi: laut berlapis, pantai, vegetasi, kawasan terbangun, bayangan bukit, kontur ---- */
const TS = 4, TW = GX * TS, TH = GY * TS, TKM = CELL / TS;
const LAND_RAMP = [[0, [213, 227, 184]], [8, [203, 223, 172]], [30, [189, 212, 161]], [80, [172, 197, 148]], [150, [152, 180, 134]], [240, [130, 159, 118]]];
const URBAN = [225, 220, 209], SAND = [241, 232, 204], WETSAND = [220, 207, 176], FLAT = [233, 237, 226], CONT = [110, 94, 66], FOAM = [255, 255, 255];
const SEA_A = [192, 231, 233], SEA_B = [124, 186, 213], SEA_C = [76, 139, 184];
function buildTerrain(relief) {
  const cv = mkCanvas(TW, TH), g = cv.getContext('2d'), im = g.createImageData(TW, TH), d = im.data, cy = coastCols(TS);
  const LX = -0.55, LY = 0.55, LZ = 0.63, EX = 3.5;
  const s1 = [0, 0, 0], s2 = [0, 0, 0], l1 = [0, 0, 0], l2 = [0, 0, 0], l3 = [0, 0, 0];
  for (let py = 0; py < TH; py++) {
    const y = (TH - 1 - py + 0.5) * TKM;
    for (let px = 0; px < TW; px++) {
      const x = (px + 0.5) * TKM, o = (py * TW + px) * 4, dco = cy[px] - y;
      let r, gr, b;
      const cover = clamp(dco / TKM + 0.5, 0, 1);   // porsi daratan pada piksel (antialias garis pantai)
      let sea = null, ln = null;
      if (cover < 1) {
        const off = Math.max(0, -dco), t1 = smoothstep(off / 0.9), t2 = smoothstep((off - 0.7) / 2.6);
        sea = mx(mx(SEA_A, SEA_B, t1, s1), SEA_C, t2, s2);
        const wv = Math.sin(off * 30 + nzA(x * 2.2, y * 2.2) * 6) * Math.exp(-off * 0.9) * 4.5;
        sea[0] += wv; sea[1] += wv; sea[2] += wv * 0.7;
      }
      if (cover > 0) {
        const e = bil(elevS, x, y), rho = density(x, y);
        const nv = nzC(x * 7, y * 7) * 0.6 + nzC(x * 17 + 3, y * 17 + 8) * 0.4;
        if (relief) { rampInto(LAND_RAMP, e, l1); l1[0] *= 0.97 + 0.06 * nv; l1[1] *= 0.98 + 0.05 * nv; l1[2] *= 0.97 + 0.06 * nv; }
        else { l1[0] = FLAT[0]; l1[1] = FLAT[1]; l1[2] = FLAT[2]; }
        ln = mx(l1, URBAN, smoothstep((rho - 3500) / 8000) * 0.62, l2);
        const bw = 0.10 + 0.08 * nzC(x * 5, y * 5), sandT = 1 - smoothstep(Math.max(0, dco) / bw);
        if (sandT > 0) { ln = mx(ln, SAND, sandT * 0.95, l3); if (dco < 0.035) ln = mx(ln, WETSAND, (1 - Math.max(0, dco) / 0.035) * 0.8, l3); }
        if (relief) {
          const ex = bil(gEx, x, y), ey = bil(gEy, x, y), sx = ex / 1000 * EX, sy = ey / 1000 * EX;
          let sh = (-sx * LX - sy * LY + LZ) / Math.sqrt(1 + sx * sx + sy * sy) / LZ;
          sh += (nzC(x * 11 + 1, y * 11 + 4) - 0.5) * 0.04 * smoothstep((e - 20) / 70);
          const k = clamp(1 + (sh - 1) * 1.0, 0.8, 1.16);
          ln[0] *= k; ln[1] *= k; ln[2] *= k;
          if (e > 12) {
            const per = Math.hypot(ex, ey) * TKM;   // perubahan elevasi (m) per piksel tekstur
            if (per > 0.03) {
              const r1 = e / 25, a1 = clamp(1 - Math.abs(r1 - Math.round(r1)) * 25 / per / 0.9, 0, 1);
              const r2 = e / 100, a2 = clamp(1 - Math.abs(r2 - Math.round(r2)) * 100 / per / 0.9, 0, 1);
              const al = Math.max(a1 * 0.11, a2 * 0.24);
              if (al > 0.004) ln = mx(ln, CONT, al, l3);
            }
          }
        }
      }
      if (cover >= 1) { r = ln[0]; gr = ln[1]; b = ln[2]; }
      else if (cover <= 0) { r = sea[0]; gr = sea[1]; b = sea[2]; }
      else { r = sea[0] + (ln[0] - sea[0]) * cover; gr = sea[1] + (ln[1] - sea[1]) * cover; b = sea[2] + (ln[2] - sea[2]) * cover; }
      const foam = Math.max(0, 1 - Math.abs(dco) / 0.04) * 0.75;   // buih tipis di garis pantai
      if (foam > 0) { r += (255 - r) * foam; gr += (255 - gr) * foam; b += (255 - b) * foam; }
      d[o] = r; d[o + 1] = gr; d[o + 2] = b; d[o + 3] = 255;
    }
  }
  g.putImageData(im, 0, 0); return cv;
}
let _terrRelief = null, _terrFlat = null;
const terrain = relief => relief ? (_terrRelief || (_terrRelief = buildTerrain(true))) : (_terrFlat || (_terrFlat = buildTerrain(false)));

const FS = 3;   // skala tekstur kepadatan dan genangan
const popCanvas = (() => {
  const w = GX * FS, h = GY * FS, k = CELL / FS, cv = mkCanvas(w, h), g = cv.getContext('2d'), im = g.createImageData(w, h), d = im.data, cy = coastCols(FS);
  const rho = new Float32Array(NCELL); for (let c = 0; c < NCELL; c++) rho[c] = land[c] ? pop[c] / (CELL * CELL) : 0;
  const a0 = [252, 224, 160], m0 = [214, 96, 38], z0 = [120, 26, 40], col = [0, 0, 0];
  for (let py = 0; py < h; py++) {
    const y = (h - 1 - py + 0.5) * k;
    for (let px = 0; px < w; px++) {
      const x = (px + 0.5) * k, dco = cy[px] - y; if (dco <= -k) continue;
      const t = clamp(Math.sqrt(bil(rho, x, y) / 16000), 0, 1), o = (py * w + px) * 4;
      if (t < .5) mx(a0, m0, t * 2, col); else mx(m0, z0, (t - .5) * 2, col);
      d[o] = col[0]; d[o + 1] = col[1]; d[o + 2] = col[2]; d[o + 3] = 200 * Math.min(1, t * 2.4) * clamp(dco / k + 0.5, 0, 1);
    }
  }
  g.putImageData(im, 0, 0); return cv;
})();
const floodCanvases = new Map(), fcy = coastCols(FS);
function floodCanvas(level) {
  const key = Math.round(level * 10); if (floodCanvases.has(key)) return floodCanvases.get(key);
  const { mask } = floodFor(level), w = GX * FS, h = GY * FS, k = CELL / FS, cv = mkCanvas(w, h), g = cv.getContext('2d'), im = g.createImageData(w, h), d = im.data;
  const mv = new Float32Array(NCELL); for (let c = 0; c < NCELL; c++) mv[c] = (mask[c] || !land[c]) ? 1 : 0;   // laut dianggap air agar menyatu dengan genangan
  for (let py = 0; py < h; py++) {
    const y = (h - 1 - py + 0.5) * k;
    for (let px = 0; px < w; px++) {
      const x = (px + 0.5) * k, dco = fcy[px] - y; if (dco <= -k) continue;
      const m = bil(mv, x, y); if (m < 0.3) continue;
      const a = smoothstep(clamp((m - 0.3) / 0.4, 0, 1)) * clamp(dco / k + 0.5, 0, 1); if (a < 0.004) continue;
      const t = clamp((level - bil(elevS, x, y)) / 3.5, 0, 1), rim = Math.exp(-(((m - 0.5) / 0.16) ** 2)), o = (py * w + px) * 4, dk = 1 + 0.3 * rim;
      d[o] = lerp(120, 30, t) * dk; d[o + 1] = lerp(215, 110, t) * dk; d[o + 2] = lerp(255, 215, t) * dk;
      d[o + 3] = Math.min(255, (lerp(125, 225, t) + 40 * rim) * a);
    }
  }
  g.putImageData(im, 0, 0); floodCanvases.set(key, cv);
  if (floodCanvases.size > 14) floodCanvases.delete(floodCanvases.keys().next().value);
  return cv;
}
// geometri sungai: titik dan lebar (km), melebar ke arah muara
const riverGeo = RIVERS.map(r => {
  const pts = [], w = []; let yEnd = H;
  for (let y = 0; y <= H; y += 0.1) { const x = riverX(r, y); if (y > coastY(x)) { yEnd = y; break; } pts.push([x, y]); }
  { const xe = riverX(r, yEnd), ye = coastY(xe) + 0.02; pts.push([riverX(r, ye), ye]); }   // sambung tepat sampai garis pantai
  pts.forEach(([, y]) => w.push(0.02 + 0.075 * smoothstep(y / yEnd) * smoothstep(y / yEnd)));
  return { pts, w };
});

/* ================= 5. peta (MapLibre GL + OpenFreeMap) =================
   Peta dasar vektor OpenFreeMap (data OSM, tanpa API key). Tampilan awal datar seperti peta biasa;
   saat zoom >= Z3D kamera miring otomatis dan bangunan OSM tumbuh menjadi 3D, zoom keluar kembali datar.
   Lapisan sintetis: raster (terrain, kepadatan, genangan) sebagai canvas source yang menempel di tanah,
   vektor (jalan, sungai, zonasi, usulan ruas) sebagai GeoJSON. Penanda tetap elemen DOM. */
const mapEl = $('#mapEl');
const lngLatOf = (x, y) => [ORIGIN.lon + x / KM_LON, ORIGIN.lat + y / KM_LAT];
const llOf = (x, y) => new maplibregl.LngLat(ORIGIN.lon + x / KM_LON, ORIGIN.lat + y / KM_LAT);
const xyOf = ll => ({ x: (ll.lng - ORIGIN.lon) * KM_LON, y: (ll.lat - ORIGIN.lat) * KM_LAT });
const zOfZoom = zm => 512 * Math.pow(2, zm) / (360 * KM_LON);      // px per km pada zoom MapLibre (tile 512 px)
const zoomOfZ = z => Math.log2(z * 360 * KM_LON / 512);
const mobile = () => window.matchMedia('(max-width: 820px)').matches;
const mapSize = () => ({ x: mapEl.clientWidth, y: mapEl.clientHeight });

const STYLE = { dark: 'https://tiles.openfreemap.org/styles/fiord', light: 'https://tiles.openfreemap.org/styles/liberty' };
const BLANK_STYLE = { version: 8, sources: {}, layers: [{ id: 'bg', type: 'background', paint: { 'background-color': '#0b1820' } }] };
const Z3D = 15, Z2D = 14.4, PITCH3D = 58;   // ambang masuk dan keluar tampilan 3D (histeresis agar tidak bolak-balik)
const map = new maplibregl.Map({
  container: mapEl, style: STYLE.light, center: lngLatOf(W / 2, H / 2), zoom: 11, minZoom: 9.5, maxZoom: 18.5, maxPitch: 70,
  maxBounds: [lngLatOf(-45, -40), lngLatOf(W + 45, H + 40)], attributionControl: false, canvasContextAttributes: { antialias: true }
});
map.addControl(new maplibregl.AttributionControl({ compact: false }), 'bottom-right');

const C = {
  arteri: '#ffd479', kolektor: 'rgba(255,255,255,.7)', lokal: 'rgba(255,255,255,.4)',
  hit: '#ff6a4d', river: '#8cc4e4', riverEdge: '#5a9bc4', accent: '#35d6c0', purple: '#9b8cff'
};
const stats = { drawn: 0, ms: 0 };
const ROADCOL = {   // [arteri, kolektor, lokal] per tema peta dasar
  dark: ['#ffd479', 'rgba(255,255,255,.7)', 'rgba(255,255,255,.4)'],
  light: ['#e89a1c', 'rgba(52,66,80,.6)', 'rgba(52,66,80,.34)']
};
const PROP = '#ff2f92';   // warna usulan ruas: kontras terhadap jalan kuning/abu, genangan biru, dan penanda fasilitas
// kelas tinggi bangunan OSM (data OpenFreeMap tidak memuat jenis bangunan, hanya tinggi)
const BLDG = [
  { max: 7, label: 'Rumah, 1 sampai 2 lantai', light: '#efd9b4', dark: '#c9b48e' },
  { max: 16, label: 'Ruko atau bangunan 3 sampai 4 lantai', light: '#eba86a', dark: '#d58f52' },
  { max: 40, label: 'Gedung menengah, 5 sampai 12 lantai', light: '#7fa9dc', dark: '#6f9bd3' },
  { max: Infinity, label: 'Gedung tinggi, di atas 12 lantai', light: '#3f63b8', dark: '#8fb4ff' }
];
const bldgClass = h => BLDG.findIndex(b => h <= b.max);
const bldgColorExpr = () => { const k = state.dark ? 'dark' : 'light', e = ['step', ['coalesce', ['get', 'render_height'], 0], BLDG[0][k]]; for (let i = 1; i < BLDG.length; i++) e.push(BLDG[i - 1].max + 0.01, BLDG[i][k]); return e; };

/* ---- data GeoJSON dari dunia sintetis (dibangun sekali) ---- */
const fc = features => ({ type: 'FeatureCollection', features });
const REGION = [lngLatOf(0, H), lngLatOf(W, H), lngLatOf(W, 0), lngLatOf(0, 0)];   // sudut kanvas: kiri atas, kanan atas, kanan bawah, kiri bawah
let _roadF = null;
const roadFeatures = () => _roadF || (_roadF = Array.from({ length: E }, (_, k) => ({
  type: 'Feature', properties: { c: ECLS[k] }, geometry: { type: 'LineString', coordinates: [lngLatOf(NX[EA[k]], NY[EA[k]]), lngLatOf(NX[EB[k]], NY[EB[k]])] }
})));
const riverGJ = () => fc(riverGeo.map(R => {
  const P = R.pts, n = P.length, Lf = [], Rt = [];
  for (let i = 0; i < n; i++) {
    const a = P[Math.max(0, i - 1)], b = P[Math.min(n - 1, i + 1)], dx = b[0] - a[0], dy = b[1] - a[1], l = Math.hypot(dx, dy) || 1, hw = R.w[i] / 2;
    Lf.push(lngLatOf(P[i][0] - dy / l * hw, P[i][1] + dx / l * hw)); Rt.push(lngLatOf(P[i][0] + dy / l * hw, P[i][1] - dx / l * hw));
  }
  const ring = Lf.concat(Rt.reverse()); ring.push(ring[0]);
  return { type: 'Feature', properties: {}, geometry: { type: 'Polygon', coordinates: [ring] } };
}));
const riverLineGJ = () => fc(riverGeo.map((R, i) => ({ type: 'Feature', properties: { name: 'Kali ' + ['Barat', 'Tengah', 'Timur'][i] }, geometry: { type: 'LineString', coordinates: R.pts.map(p => lngLatOf(p[0], p[1])) } })));
const zoneGJ = () => {
  const f = [];
  for (let by = 0; by < NBY; by++) for (let bx = 0; bx < NBX; bx++) {
    const k = blockZone[by * NBX + bx]; if (k === 'laut') continue;
    f.push({ type: 'Feature', properties: { col: ZONES[k].color }, geometry: { type: 'Polygon', coordinates: [[lngLatOf(bx, by), lngLatOf(bx + 1, by), lngLatOf(bx + 1, by + 1), lngLatOf(bx, by + 1), lngLatOf(bx, by)]] } });
  }
  return fc(f);
};
const regionGJ = () => fc([{ type: 'Feature', properties: {}, geometry: { type: 'LineString', coordinates: [...REGION, REGION[0]] } }]);
const labelGJ = () => {
  const f = [{ type: 'Feature', properties: { name: 'LAUT JAWA (SINTETIS)', k: 'laut' }, geometry: { type: 'Point', coordinates: lngLatOf(12, 15.9) } }];
  for (const [cx, nm] of [[4, 'Barat'], [12, 'Tengah'], [20, 'Timur']]) {
    const cy = coastY(cx);
    for (const [t, yy] of [['PESISIR ' + nm.toUpperCase(), cy - 1.4], ['KOTA ' + nm.toUpperCase(), cy - 6.2], ['PERBUKITAN ' + nm.toUpperCase(), Math.max(1.3, cy - 12.4)]])
      f.push({ type: 'Feature', properties: { name: t, k: 'wil' }, geometry: { type: 'Point', coordinates: lngLatOf(cx, yy) } });
  }
  return fc(f);
};
const propGJ = () => fc(state.proposals.flatMap((p, i) => [
  { type: 'Feature', properties: {}, geometry: { type: 'LineString', coordinates: [lngLatOf(p.ax, p.ay), lngLatOf(p.bx, p.by)] } },
  { type: 'Feature', properties: { lbl: `Usulan ${i + 1} · ${f0(p.len * 1000)} m${p.river ? ' · jembatan' : ''}` }, geometry: { type: 'Point', coordinates: lngLatOf((p.ax + p.bx) / 2, (p.ay + p.by) / 2) } },
  { type: 'Feature', properties: { end: 1 }, geometry: { type: 'Point', coordinates: lngLatOf(p.ax, p.ay) } },
  { type: 'Feature', properties: { end: 1 }, geometry: { type: 'Point', coordinates: lngLatOf(p.bx, p.by) } }
]));

/* ---- kanvas raster: satu elemen per sumber; isi diganti lalu diunggah ulang ke GPU ---- */
const terrCv = mkCanvas(TW, TH), floodCv = mkCanvas(GX * FS, GY * FS), floodCtx = floodCv.getContext('2d');
let terrDrawn = false, floodKey = null;
const pushT = {};
function pushCanvas(id) {   // canvas source statis hanya mengunggah tekstur saat diputar; putar satu frame lalu jeda
  const s = map.getSource(id); if (!s) return;
  s.play(); clearTimeout(pushT[id]);   // diputar sebentar: lapisan bisa baru terlihat di frame berikutnya
  pushT[id] = setTimeout(() => { const t = map.getSource(id); if (t) t.pause(); }, 450);
}
function ensureTerrain() { if (terrDrawn) return; terrDrawn = true; terrCv.getContext('2d').drawImage(terrain(true), 0, 0); pushCanvas('pb-terr'); }
function updateFlood() {
  const key = Math.round(state.level * 10); if (key === floodKey) return; floodKey = key;
  floodCtx.clearRect(0, 0, floodCv.width, floodCv.height); floodCtx.drawImage(floodCanvas(state.level), 0, 0); pushCanvas('pb-flood');
}
let hitSigMap = '';
function updateHits(on) {
  const sig = on ? String(state.level) : 'off'; if (sig === hitSigMap) return; hitSigMap = sig;
  const s = map.getSource('pb-hit'); if (!s) return;
  if (!on) { s.setData(fc([])); return; }
  const mask = floodFor(state.level).mask, rf = roadFeatures(), out = [];
  for (let k = 0; k < E; k++) if (mask[ECELL[k]]) out.push(rf[k]);
  s.setData(fc(out));
}
let propSig = '';
function updateProps() {
  const sig = JSON.stringify(state.proposals.map(p => [p.ax, p.ay, p.bx, p.by])); if (sig === propSig) return; propSig = sig;
  const s = map.getSource('pb-prop'); if (s) s.setData(propGJ());
}

/* ---- pasang lapisan (dipanggil ulang tiap gaya peta dimuat, misalnya saat ganti tema) ---- */
let styleLayerIds = [], overlaysReady = false, styleFailed = false;
const ROAD_MINZ = { 1: 0, 2: 11.5, 3: 12.6 };
function installOverlays() {
  // sisipkan di atas semua isian/garis peta dasar dan di bawah label: sebelum simbol pertama setelah lapisan non-simbol terakhir
  const st = map.getStyle(), hasGlyphs = !!st.glyphs;
  let li = -1; st.layers.forEach((l, i) => { if (l.type !== 'symbol') li = i; });
  const firstSym = (st.layers[li + 1] || {}).id;
  styleLayerIds = st.layers.filter(l => !(l.layout && l.layout.visibility === 'none')).map(l => l.id);
  const add = (layer, before) => { if (!map.getLayer(layer.id)) map.addLayer(Object.assign({ layout: {} }, layer, { layout: Object.assign({ visibility: 'none' }, layer.layout) }), before); };
  if (!map.getSource('pb-terr')) map.addSource('pb-terr', { type: 'canvas', canvas: terrCv, coordinates: REGION, animate: false });
  if (!map.getSource('pb-pop')) map.addSource('pb-pop', { type: 'canvas', canvas: popCanvas, coordinates: REGION, animate: false });
  if (!map.getSource('pb-flood')) map.addSource('pb-flood', { type: 'canvas', canvas: floodCv, coordinates: REGION, animate: false });
  const gj = (id, data) => { if (!map.getSource(id)) map.addSource(id, { type: 'geojson', data }); };
  gj('pb-zone', zoneGJ()); gj('pb-river', riverGJ()); gj('pb-river-line', riverLineGJ()); gj('pb-road', fc(roadFeatures()));
  gj('pb-hit', fc([])); gj('pb-region', regionGJ()); gj('pb-prop', fc([])); gj('pb-label', labelGJ());
  // cuaca: bayangan awan, genangan hujan, kilau air, rawan longsor, jalan putus, peredup suasana
  [['pb-wx-storm', wxStormCv], ['pb-wx-water', wxWaterCv], ['pb-wx-shine', wxShineCv], ['pb-wx-slide', wxSlideCv]].forEach(([id, cv]) => { if (!map.getSource(id)) map.addSource(id, { type: 'canvas', canvas: cv, coordinates: REGION, animate: false }); });
  gj('pb-wx-cut', fc([])); gj('pb-wx-dim', fc([{ type: 'Feature', properties: {}, geometry: { type: 'Polygon', coordinates: [[lngLatOf(-60, -60), lngLatOf(W + 60, -60), lngLatOf(W + 60, H + 60), lngLatOf(-60, H + 60), lngLatOf(-60, -60)]] } }]));   // seluas batas geser peta
  wx.shinePlaying = false;
  // rencana Gombel: relief SRTM nyata, kelas lereng, aliran limpasan, zona getaran, bangunan terdampak, massa mall
  const dem = { type: 'raster-dem', tiles: [DEM_URL], tileSize: 256, encoding: 'terrarium', maxzoom: 14, attribution: 'Elevasi: SRTM via AWS Terrain Tiles' };
  if (!map.getSource('pb-dem')) map.addSource('pb-dem', dem);
  if (!map.getSource('pb-dem-hs')) map.addSource('pb-dem-hs', Object.assign({}, dem));
  if (!map.getSource('pb-gb-slope')) map.addSource('pb-gb-slope', { type: 'canvas', canvas: gbSlopeCv, coordinates: gb.info ? gb.info.slopeCorners : REGION, animate: false });
  ['pb-gb-flow', 'pb-gb-ring', 'pb-gb-pulse', 'pb-gb-bld', 'pb-gb-mall'].forEach(id => gj(id, fc([])));
  hitSigMap = ''; propSig = ''; floodKey = null;
  // urutan dari bawah: terrain, zonasi, kepadatan, genangan, sungai, jalan, ruas terdampak, batas, usulan, bangunan 3D, label
  add({ id: 'pb-wx-dim', type: 'fill', source: 'pb-wx-dim', paint: { 'fill-color': '#1b2631', 'fill-opacity': 0 } }, firstSym);
  add({ id: 'pb-hillshade', type: 'hillshade', source: 'pb-dem-hs', paint: { 'hillshade-exaggeration': 0.45, 'hillshade-shadow-color': '#3d2f1e', 'hillshade-highlight-color': '#fffaf0' } }, firstSym);
  add({ id: 'pb-terr', type: 'raster', source: 'pb-terr', paint: { 'raster-opacity': 0, 'raster-resampling': 'linear', 'raster-fade-duration': 0 } }, firstSym);
  add({ id: 'pb-zone', type: 'fill', source: 'pb-zone', paint: { 'fill-color': ['get', 'col'], 'fill-opacity': 0 } }, firstSym);
  add({ id: 'pb-zone-line', type: 'line', source: 'pb-zone', paint: { 'line-color': 'rgba(255,255,255,.35)', 'line-width': 1, 'line-opacity': 0 } }, firstSym);
  add({ id: 'pb-pop', type: 'raster', source: 'pb-pop', paint: { 'raster-opacity': 0, 'raster-resampling': 'linear', 'raster-fade-duration': 0 } }, firstSym);
  add({ id: 'pb-flood', type: 'raster', source: 'pb-flood', paint: { 'raster-opacity': 0, 'raster-resampling': 'linear', 'raster-fade-duration': 0 } }, firstSym);
  const rs = { 'raster-opacity': 0, 'raster-resampling': 'linear', 'raster-fade-duration': 0 };
  add({ id: 'pb-wx-storm', type: 'raster', source: 'pb-wx-storm', paint: Object.assign({}, rs) }, firstSym);
  add({ id: 'pb-wx-slide', type: 'raster', source: 'pb-wx-slide', paint: Object.assign({}, rs) }, firstSym);
  add({ id: 'pb-wx-water', type: 'raster', source: 'pb-wx-water', paint: Object.assign({}, rs) }, firstSym);
  add({ id: 'pb-wx-shine', type: 'raster', source: 'pb-wx-shine', paint: Object.assign({}, rs) }, firstSym);
  add({ id: 'pb-river', type: 'fill', source: 'pb-river', paint: { 'fill-color': C.river, 'fill-outline-color': C.riverEdge, 'fill-opacity': 0 } }, firstSym);
  const wd = (mn, km) => ['interpolate', ['exponential', 2], ['zoom'], 10, mn, 18, Math.max(mn, km * zOfZoom(18))];
  [[3, C.lokal, 0.8, 0.009], [2, C.kolektor, 1.15, 0.0145], [1, C.arteri, 1.6, 0.024]].forEach(([c, col, mn, km]) =>
    add({ id: 'pb-road-' + c, type: 'line', source: 'pb-road', minzoom: state.drawAll ? 0 : ROAD_MINZ[c], filter: ['==', ['get', 'c'], c], layout: { 'line-cap': 'round', 'line-join': 'round' }, paint: { 'line-color': col, 'line-width': wd(mn, km), 'line-opacity': 0 } }, firstSym));
  const hw = add0 => ['interpolate', ['exponential', 2], ['zoom'], 10, 1.9 + add0, 18, Math.max(1.9, 0.015 * zOfZoom(18)) + add0];
  add({ id: 'pb-hit-glow', type: 'line', source: 'pb-hit', layout: { 'line-cap': 'round' }, paint: { 'line-color': C.hit, 'line-width': hw(7), 'line-opacity': 0, 'line-blur': 3 } }, firstSym);
  add({ id: 'pb-hit', type: 'line', source: 'pb-hit', layout: { 'line-cap': 'round' }, paint: { 'line-color': C.hit, 'line-width': hw(0), 'line-opacity': 0 } }, firstSym);
  add({ id: 'pb-gb-slope', type: 'raster', source: 'pb-gb-slope', paint: { 'raster-opacity': 0.6, 'raster-resampling': 'linear', 'raster-fade-duration': 0 } }, firstSym);
  add({ id: 'pb-gb-flow', type: 'line', source: 'pb-gb-flow', layout: { 'line-cap': 'round', 'line-join': 'round' }, paint: { 'line-color': '#1f7ae0', 'line-width': ['interpolate', ['linear'], ['zoom'], 12, 2.5, 17, 6], 'line-dasharray': [2, 1] } }, firstSym);
  add({ id: 'pb-gb-ring', type: 'line', source: 'pb-gb-ring', paint: { 'line-color': ['get', 'col'], 'line-width': 2.4, 'line-dasharray': [3, 2] } }, firstSym);
  add({ id: 'pb-gb-pulse', type: 'line', source: 'pb-gb-pulse', paint: { 'line-color': '#f46036', 'line-width': 3.5, 'line-opacity': ['get', 'o'], 'line-blur': 1.5 } }, firstSym);
  add({ id: 'pb-gb-mall-line', type: 'line', source: 'pb-gb-mall', paint: { 'line-color': '#6e5be8', 'line-width': 2.5 } }, firstSym);
  add({ id: 'pb-wx-cut', type: 'line', source: 'pb-wx-cut', layout: { 'line-cap': 'round' }, paint: { 'line-color': '#b3122e', 'line-width': ['interpolate', ['exponential', 2], ['zoom'], 10, 0.7, 13, 1.6, 18, 8], 'line-opacity': 0, 'line-dasharray': [1.2, 0.9] } }, firstSym);
  add({ id: 'pb-region', type: 'line', source: 'pb-region', layout: { visibility: 'visible' }, paint: { 'line-color': 'rgba(53,214,192,.5)', 'line-width': 1.2, 'line-dasharray': [5, 5] } }, firstSym);
  const pw = (a, b) => ['interpolate', ['linear'], ['zoom'], 10, a, 16, b];
  const isLine = ['==', ['geometry-type'], 'LineString'];
  add({ id: 'pb-prop-glow', type: 'line', source: 'pb-prop', filter: isLine, layout: { visibility: 'visible', 'line-cap': 'round' }, paint: { 'line-color': PROP, 'line-width': pw(16, 34), 'line-blur': pw(8, 16), 'line-opacity': 0.45 } }, firstSym);
  add({ id: 'pb-prop-case', type: 'line', source: 'pb-prop', filter: isLine, layout: { visibility: 'visible', 'line-cap': 'round' }, paint: { 'line-color': '#1a0612', 'line-width': pw(9, 17), 'line-opacity': 0.85 } }, firstSym);
  add({ id: 'pb-prop-white', type: 'line', source: 'pb-prop', filter: isLine, layout: { visibility: 'visible', 'line-cap': 'round' }, paint: { 'line-color': '#fff', 'line-width': pw(6.5, 13) } }, firstSym);
  add({ id: 'pb-prop', type: 'line', source: 'pb-prop', filter: isLine, layout: { visibility: 'visible', 'line-cap': 'butt' }, paint: { 'line-color': PROP, 'line-width': pw(4, 8.5), 'line-dasharray': [2, 1.2] } }, firstSym);
  add({ id: 'pb-prop-end', type: 'circle', source: 'pb-prop', filter: ['has', 'end'], layout: { visibility: 'visible' }, paint: { 'circle-radius': pw(4.5, 8), 'circle-color': '#fff', 'circle-stroke-color': PROP, 'circle-stroke-width': pw(2.5, 4) } }, firstSym);
  st.layers.forEach(l => { if (l.type === 'fill-extrusion') map.setLayoutProperty(l.id, 'visibility', 'none'); });   // ganti ekstrusi bawaan gaya dengan pb-3d
  styleLayerIds = styleLayerIds.filter(id => (st.layers.find(l => l.id === id) || {}).type !== 'fill-extrusion');
  if (map.getSource('openmaptiles')) {
    // bangunan OSM: tinggi tumbuh dari 0 (zoom 14,5) ke tinggi asli (zoom 15,5), bersamaan dengan kamera yang miring
    add({
      id: 'pb-3d', type: 'fill-extrusion', source: 'openmaptiles', 'source-layer': 'building', minzoom: 14.5, filter: ['!=', ['get', 'hide_3d'], true],
      layout: { visibility: 'visible' },
      paint: {
        'fill-extrusion-color': bldgColorExpr(),
        'fill-extrusion-height': ['interpolate', ['linear'], ['zoom'], 14.5, 0, 15.5, ['coalesce', ['get', 'render_height'], 6]],
        'fill-extrusion-base': ['interpolate', ['linear'], ['zoom'], 14.5, 0, 15.5, ['coalesce', ['get', 'render_min_height'], 0]],
        'fill-extrusion-opacity': 0.94, 'fill-extrusion-vertical-gradient': true
      }
    }, firstSym);
  }
  add({ id: 'pb-gb-bld', type: 'fill-extrusion', source: 'pb-gb-bld', paint: { 'fill-extrusion-color': ['get', 'col'], 'fill-extrusion-height': ['get', 'h'], 'fill-extrusion-opacity': 0.95, 'fill-extrusion-vertical-gradient': true } }, firstSym);
  add({ id: 'pb-gb-mall', type: 'fill-extrusion', source: 'pb-gb-mall', paint: { 'fill-extrusion-color': '#9b8cff', 'fill-extrusion-height': ['get', 'h'], 'fill-extrusion-opacity': 0.78 } }, firstSym);
  if (hasGlyphs) {
    add({ id: 'pb-gb-ring-lbl', type: 'symbol', source: 'pb-gb-ring', layout: { 'symbol-placement': 'line', 'text-field': ['get', 'lbl'], 'text-font': ['Noto Sans Bold'], 'text-size': 11, 'symbol-spacing': 420 }, paint: { 'text-color': ['get', 'col'], 'text-halo-color': '#fff', 'text-halo-width': 1.8 } });
    add({ id: 'pb-gb-flow-lbl', type: 'symbol', source: 'pb-gb-flow', layout: { 'symbol-placement': 'line', 'text-field': 'aliran limpasan dari tapak ›', 'text-font': ['Noto Sans Bold'], 'text-size': 11.5, 'symbol-spacing': 360 }, paint: { 'text-color': '#1f5fbf', 'text-halo-color': '#fff', 'text-halo-width': 1.8 } });
  }
  // label panjang usulan di sepanjang garis (di atas label peta dasar)
  if (hasGlyphs) add({ id: 'pb-prop-lbl', type: 'symbol', source: 'pb-prop', filter: ['has', 'lbl'], layout: { visibility: 'visible', 'text-field': ['get', 'lbl'], 'text-font': ['Noto Sans Bold'], 'text-size': 12.5, 'text-anchor': 'top', 'text-offset': [0, 1.7], 'text-allow-overlap': true, 'text-ignore-placement': true }, paint: { 'text-color': '#fff', 'text-halo-color': PROP, 'text-halo-width': 2.2 } });
  // cahaya dari barat laut agar sisi bangunan berbeda terang dan tinggi lebih mudah dibaca
  try { baseSky = map.getSky ? map.getSky() : null; } catch (err) { baseSky = null; }
  map.setLight(normalLight());
  if (hasGlyphs) {
    add({ id: 'pb-region-lbl', type: 'symbol', source: 'pb-region', layout: { visibility: 'visible', 'symbol-placement': 'line', 'text-field': 'WILAYAH CONTOH (DATA SINTETIS)', 'text-font': ['Noto Sans Regular'], 'text-size': 11, 'text-letter-spacing': 0.1, 'symbol-spacing': 600, 'text-offset': [0, -0.9] }, paint: { 'text-color': 'rgba(53,214,192,.85)', 'text-halo-color': 'rgba(6,14,20,.6)', 'text-halo-width': 1 } });
    add({ id: 'pb-label', type: 'symbol', source: 'pb-label', maxzoom: 14, layout: { 'text-field': ['get', 'name'], 'text-font': ['Noto Sans Bold'], 'text-size': ['interpolate', ['linear'], ['zoom'], 10, 9, 13, 12], 'text-letter-spacing': 0.18 }, paint: { 'text-opacity': 0, 'text-halo-width': 1.6 } });
    add({ id: 'pb-river-lbl', type: 'symbol', source: 'pb-river-line', minzoom: 12, layout: { 'symbol-placement': 'line', 'text-field': ['get', 'name'], 'text-font': ['Noto Sans Italic'], 'text-size': 11, 'symbol-spacing': 400 }, paint: { 'text-opacity': 0, 'text-halo-width': 1.4 } });
  }
  overlaysReady = true;
}

/* ---- tampil/sembunyi dengan transisi opasitas bawaan MapLibre ---- */
const OPACITY = { raster: 'raster-opacity', fill: 'fill-opacity', line: 'line-opacity', symbol: 'text-opacity' }, fadeT = {};
function fade(id, val) {
  const L = map.getLayer(id); if (!L) return; const p = OPACITY[L.type]; clearTimeout(fadeT[id]);
  if (val > 0) { if (map.getLayoutProperty(id, 'visibility') !== 'visible') map.setLayoutProperty(id, 'visibility', 'visible'); map.setPaintProperty(id, p, val); }
  else if (map.getLayoutProperty(id, 'visibility') !== 'none') { map.setPaintProperty(id, p, 0); fadeT[id] = setTimeout(() => { if (map.getLayer(id)) map.setLayoutProperty(id, 'visibility', 'none'); }, reduceMotion() ? 0 : 420); }
}
function syncMap() {
  if (!overlaysReady) return;
  const Ls = state.layers, syn = state.base === 'sintetis', hitOn = !!(Ls.genangan && Ls.dampak);
  if (syn) ensureTerrain();
  fade('pb-terr', syn ? 1 : 0);
  if (map.getLayer('pb-terr')) map.setPaintProperty('pb-terr', 'raster-brightness-max', state.dark ? 0.5 : 1);
  fade('pb-zone', Ls.zonasi ? 0.42 : 0); fade('pb-zone-line', Ls.zonasi ? 0.6 : 0);
  fade('pb-pop', Ls.penduduk ? 0.85 : 0);
  if (Ls.genangan) updateFlood(); fade('pb-flood', Ls.genangan ? 1 : 0);
  fade('pb-river', Ls.sungai ? 1 : 0);
  const rc = ROADCOL[state.dark ? 'dark' : 'light'], dim = state.proposals.length ? 0.38 : 1;
  [1, 2, 3].forEach(c => { if (map.getLayer('pb-road-' + c)) map.setPaintProperty('pb-road-' + c, 'line-color', rc[c - 1]); fade('pb-road-' + c, Ls.jalan ? dim : 0); });
  propDash(state.proposals.length > 0);
  updateHits(hitOn); fade('pb-hit', hitOn ? 1 : 0); fade('pb-hit-glow', hitOn ? 0.3 : 0);
  const wsim = !!TL.sim, wOn = wsim && Ls.hujan, shineOn = wOn && wx.on;
  fade('pb-wx-storm', wOn && wxRaining() ? 1 : 0); fade('pb-wx-water', wOn ? 0.95 : 0); fade('pb-wx-shine', shineOn ? 0.85 : 0);
  fade('pb-wx-slide', wsim && Ls.longsor ? 0.9 : 0); fade('pb-wx-cut', wOn ? 0.85 : 0);
  if (shineOn !== wx.shinePlaying) { const sh = map.getSource('pb-wx-shine'); if (sh) { wx.shinePlaying = shineOn; shineOn ? sh.play() : sh.pause(); } }
  updateProps();
  const ink = state.dark ? ['rgba(225,240,244,.8)', 'rgba(6,14,20,.75)', 'rgba(150,215,245,.9)'] : ['rgba(19,34,45,.62)', 'rgba(255,255,255,.78)', 'rgba(36,98,140,.85)'];
  if (map.getLayer('pb-label')) { map.setPaintProperty('pb-label', 'text-color', ['match', ['get', 'k'], 'laut', ink[2], ink[0]]); map.setPaintProperty('pb-label', 'text-halo-color', ink[1]); }
  if (map.getLayer('pb-river-lbl')) { map.setPaintProperty('pb-river-lbl', 'text-color', ink[2]); map.setPaintProperty('pb-river-lbl', 'text-halo-color', ink[1]); }
  fade('pb-label', syn ? 1 : 0); fade('pb-river-lbl', syn && Ls.sungai ? 1 : 0);
}
// garis usulan berjalan (pola dash bergeser), hanya saat ada usulan dan gerak tidak dibatasi
const DASH = [[0, 2, 1.2], [0.4, 2, 0.8], [0.8, 2, 0.4], [1.2, 2, 0], [0, 0.4, 2, 0.8], [0, 0.8, 2, 0.4], [0, 1.2, 2]];
let dashT = 0, dashI = 0;
function propDash(on) {
  if (!on || reduceMotion()) { clearInterval(dashT); dashT = 0; return; }
  if (dashT) return;
  dashT = setInterval(() => { if (!map.getLayer('pb-prop') || document.hidden) return; dashI = (dashI + 1) % DASH.length; map.setPaintProperty('pb-prop', 'line-dasharray', DASH[dashI]); }, 90);
}
// tooltip bangunan 3D: kelas, perkiraan lantai, tinggi
const bldPop = new maplibregl.Popup({ closeButton: false, closeOnClick: false, className: 'tt bld', offset: 10, maxWidth: '260px' });
let bldRaf = 0;
map.on('mousemove', e => {
  if (bldRaf) return; bldRaf = requestAnimationFrame(() => {
    bldRaf = 0;
    const wc = TL.sim ? (() => { const p = xyOf(e.lngLat); return cellOf(p.x, p.y); })() : -1, wd = wc >= 0 ? tlDepth(wc) : 0;
    if (wd >= 0.02) { const k = wclassOf(wd); bldPop.setLngLat(e.lngLat).setHTML(`<b>${WCLASS[k].label}</b><br>Kedalaman ${f2(wd)} m · ${esc(WCLASS[k].note)}`).addTo(map); return; }
    if (!is3D || !map.getLayer('pb-3d') || state.base === 'sintetis') { bldPop.remove(); return; }
    const f = map.queryRenderedFeatures(e.point, { layers: ['pb-3d'] })[0];
    if (!f) { bldPop.remove(); map.getCanvas().style.cursor = ''; return; }
    const h = +f.properties.render_height || 0, b0 = +f.properties.render_min_height || 0, k = bldgClass(h), fl = Math.max(1, Math.round((h - b0) / 3.4));
    bldPop.setLngLat(e.lngLat).setHTML(`<b>${BLDG[k].label.split(',')[0]}</b><br>± ${fl} lantai · tinggi ${f0(h)} m`).addTo(map);
  });
});
map.on('mouseout', () => bldPop.remove());
let dirty = false;
function requestDraw() { if (!dirty) { dirty = true; requestAnimationFrame(frame); } }
function frame() { dirty = false; syncDom(); syncMap(); }
const draw = frame;

/* ---- statistik gambar: jumlah ruas yang benar-benar dirender dan waktu per frame ---- */
let lastRender = 0;
map.on('render', () => { const t = performance.now(), d = t - lastRender; lastRender = t; if (d < 250) stats.ms = stats.ms ? stats.ms * 0.8 + d * 0.2 : d; });
map.on('idle', () => {
  const ids = ['pb-road-1', 'pb-road-2', 'pb-road-3', 'pb-hit'].filter(id => map.getLayer(id) && map.getLayoutProperty(id, 'visibility') === 'visible');
  stats.drawn = ids.length ? map.queryRenderedFeatures({ layers: ids }).length : 0;
  $('#pDrawn').textContent = f0(stats.drawn); $('#pMs').textContent = f1(stats.ms);
});
function setDrawAll(on) { state.drawAll = on; [2, 3].forEach(c => { if (map.getLayer('pb-road-' + c)) map.setLayerZoomRange('pb-road-' + c, on ? 0 : ROAD_MINZ[c], 24); }); }

/* ---- penanda DOM ---- */
const FCOL = ['#d8473a', '#12a594', '#d98a00'], FGLY = ['H', 'P', 'S'];
const tipPop = new maplibregl.Popup({ closeButton: false, closeOnClick: false, className: 'tt', offset: 16, anchor: 'bottom' });
function marker(html, cls, x, y, opts = {}) {
  const e = el('div', 'mk ' + (cls || ''), html), ll = lngLatOf(x, y);
  if (opts.tip) { e.addEventListener('mouseenter', () => tipPop.setLngLat(ll).setText(opts.tip).addTo(map)); e.addEventListener('mouseleave', () => tipPop.remove()); }
  if (opts.click) e.addEventListener('click', ev => { ev.stopPropagation(); tipPop.remove(); opts.click(); });
  return new maplibregl.Marker({ element: e, anchor: 'center' }).setLngLat(ll).addTo(map);
}
const facMk = [];
{
  const n = [0, 0, 0];
  FAC.forEach(f => { f.label = `${FTYPE[f.t]} ${String(++n[f.t]).padStart(2, '0')}`; facMk.push(marker(`<i class="pin t${f.t}"><b>${FGLY[f.t]}</b></i>`, 'fac', f.x, f.y, { tip: f.label, click: () => selectPoint(f.x, f.y, f) })); });
  MALLS.forEach((m, i) => { m.label = `Mall eksisting ${i + 1}`; marker('<i class="pin mall"><b>M</b></i>', 'mall-mk', m.x, m.y, { tip: m.label, click: () => selectPoint(m.x, m.y, m) }); });
}
let hitSig = '';
function syncHits() {   // cincin merah pada fasilitas yang terkena genangan
  const on = !!(state.layers.genangan && state.layers.dampak), sig = on + '|' + state.level; if (sig === hitSig) return; hitSig = sig;
  const mask = on ? floodFor(state.level).mask : null;
  facMk.forEach((mk, i) => { const e = mk.getElement(); if (e && e.firstChild) e.firstChild.classList.toggle('hit', !!(mask && mask[FAC[i].c])); });
}
let anaMk = [], anaSig = '';
const PIN_SVG = '<svg viewBox="0 0 30 40" aria-hidden="true"><path d="M15 39C15 39 3 25 3 14a12 12 0 0 1 24 0c0 11-12 25-12 25z" fill="#35d6c0" stroke="#fff" stroke-width="2.4"/><circle cx="15" cy="14" r="4.6" fill="#08121a"/></svg>';
function syncAnalysis() {
  const sig = JSON.stringify([state.point, state.proposals.map(p => [p.ax, p.ay, p.bx, p.by]), state.cands.map(c => [c.x, c.y, c.label])]);
  if (sig === anaSig) return; anaSig = sig; anaMk.forEach(m => m.remove()); anaMk = [];
  state.proposals.forEach((p, i) => anaMk.push(marker(`<i class="cand-mk prop"><b>${i + 1}</b></i>`, 'ana', (p.ax + p.bx) / 2, (p.ay + p.by) / 2)));
  state.cands.forEach((c, i) => anaMk.push(marker(`<i class="cand-mk"><b>${i + 1}</b>${c.label ? `<span class="cand-tag">${esc(c.label)}</span>` : ''}</i>`, 'ana', c.x, c.y)));
  if (state.point) anaMk.push(marker(`<i class="pt-pin">${PIN_SVG}</i>`, 'ana', state.point.x, state.point.y));
  updateProps();
}
function syncPanes() { const Ls = state.layers; document.body.classList.toggle('off-fac', !Ls.fasilitas); document.body.classList.toggle('off-mall', !Ls.mall); }
let lgSig = '';
function syncDom() { syncAnalysis(); syncHits(); syncPanes(); const sg = state.proposals.length + '|' + state.dark; if (sg !== lgSig) { lgSig = sg; renderLegend(); } }
const zoomClass = zm => { mapEl.classList.toggle('z-lo', zm < 12.4); mapEl.classList.toggle('z-mid', zm >= 12.4 && zm < 14.5); mapEl.classList.toggle('z-hi', zm >= 15); };
const setZoomClass = () => zoomClass(map.getZoom());

/* ---- 2D ke 3D otomatis menurut zoom ---- */
let is3D = false;
function setViewUI() {
  const b = $('#viewBtn'); b.textContent = is3D ? '3D' : '2D'; b.title = is3D ? 'Kembali ke peta datar 2D' : 'Masuk ke tampilan 3D'; b.setAttribute('aria-pressed', String(is3D));
  $('#hudMode').textContent = is3D ? '3D · klik kanan + seret: putar' : `2D · zoom ${Z3D}+ untuk 3D`;
  if (!is3D) bldPop.remove(); renderLegend();
}
map.on('moveend', () => {
  const zm = map.getZoom();
  if (!is3D && zm >= Z3D) { is3D = true; if (map.getPitch() < 20) map.easeTo({ pitch: PITCH3D, duration: reduceMotion() ? 0 : 900 }); }
  else if (is3D && zm < Z2D) { is3D = false; if (map.getPitch() > 0.5 || Math.abs(map.getBearing()) > 0.5) map.easeTo({ pitch: 0, bearing: 0, duration: reduceMotion() ? 0 : 800 }); }
  setViewUI();
});
$('#viewBtn').onclick = () => {
  if (is3D) map.easeTo({ zoom: Z2D - 0.6, pitch: 0, bearing: 0, duration: 1000 });
  else map.easeTo({ zoom: Math.max(map.getZoom(), Z3D + 0.8), pitch: PITCH3D, bearing: -18, duration: 1200 });
};

/* ---- gaya peta: pasang lapisan tiap kali gaya dimuat; cadangan sintetis bila OpenFreeMap tidak terjangkau ---- */
let tileOk = 0, tileBad = 0;
map.on('style.load', () => { overlaysReady = false; installOverlays(); applyBase(); syncMap(); applyWxLook(); if (TL.sim) tlRender(true); if (gb.active) { gbSync(); gbDrawStatic(); } });
map.on('sourcedata', e => { if (e.sourceId === 'openmaptiles' && e.tile) tileOk++; });
function fallbackSynth(msg) {
  if (state.base === 'sintetis' || state.baseUserSet) return;
  setBase('sintetis'); state.fallback = true;
  if (!state.jalanTouched) { state.layers.jalan = true; syncRows(); }
  toast(msg, 10000);
}
map.on('error', e => {
  if (!styleFailed && !overlaysReady && !(map.getStyle() && map.getStyle().layers && map.getStyle().layers.length)) {
    styleFailed = true; map.setStyle(BLANK_STYLE);
    fallbackSynth('Peta dasar OpenFreeMap tidak bisa dimuat (tidak ada internet atau diblokir). Saya pakai peta sintetis sebagai cadangan.');
  } else if (e.sourceId === 'openmaptiles' && ++tileBad >= 3 && !tileOk) {
    fallbackSynth('Tile OpenFreeMap tidak bisa dimuat di lingkungan ini. Saya pakai peta sintetis sebagai cadangan.');
  }
});

/* ---- tampilan, kamera, dan transisi ---- */
const toastEl = $('#toast'); let toastT = 0;
function toast(msg, ms = 4200) { toastEl.textContent = msg; toastEl.classList.add('on'); clearTimeout(toastT); toastT = setTimeout(() => toastEl.classList.remove('on'), ms); }
const panelEl = $('#panel');
const panelOpen = () => panelEl.classList.contains('open');
const layersShown = () => (mobile() ? document.body.classList.contains('layers-mobile') : !document.body.classList.contains('layers-shut'));
function insets() {
  const m = mobile();
  return { l: panelOpen() && !m ? 392 : 0, r: layersShown() && !m ? 312 : 0, t: 0, b: m ? (panelOpen() ? Math.round(innerHeight * 0.62) : 120) : 104 };
}
function setTab(t) {
  $$('.tab').forEach(b => { const on = b.dataset.tab === t; b.classList.toggle('on', on); b.setAttribute('aria-selected', String(on)); });
  $('#paneAnalisis').classList.toggle('on', t === 'analisis'); $('#paneTitik').classList.toggle('on', t === 'titik');
}
function openPanel(t) {
  if (t) setTab(t);
  if (!panelOpen()) { panelEl.classList.add('open'); document.body.classList.add('panel-open'); if (!mobile()) document.documentElement.style.setProperty('--lp', '392px'); }
}
function closePanel() { panelEl.classList.remove('open'); document.body.classList.remove('panel-open'); document.documentElement.style.setProperty('--lp', '0px'); }
$('#panelClose').onclick = closePanel;
$$('.tab').forEach(b => { b.onclick = () => setTab(b.dataset.tab); });
$('#layersClose').onclick = () => {
  if (mobile()) document.body.classList.remove('layers-mobile');
  else { $('#layersPanel').classList.add('shut'); document.body.classList.add('layers-shut'); document.documentElement.style.setProperty('--rp', '0px'); }
};
$('#layersOpen').onclick = () => {
  if (mobile()) document.body.classList.add('layers-mobile');
  else { $('#layersPanel').classList.remove('shut'); document.body.classList.remove('layers-shut'); document.documentElement.style.setProperty('--rp', '312px'); }
};
$('#aiRow').onclick = () => { if (mobile()) document.body.classList.remove('layers-mobile'); $('#q').focus(); };

function fit(box, pad = 0.82) {
  const [x0, y0, x1, y1] = box, bw = Math.max(1.2, x1 - x0), bh = Math.max(1.2, y1 - y0), s = mapSize(), I = insets();
  const aw = Math.max(200, s.x - I.l - I.r), ah = Math.max(160, s.y - I.t - I.b);
  return { cx: (x0 + x1) / 2, cy: (y0 + y1) / 2, z: clamp(Math.min(aw / bw, ah / bh) * pad, zOfZoom(map.getMinZoom()), zOfZoom(map.getMaxZoom())) };
}
const camPadding = () => { const I = insets(); return { left: I.l, right: I.r, top: I.t, bottom: I.b }; };
// pindah kamera ke sasaran sehingga sasaran tampil di tengah area yang tidak tertutup panel; kemiringan mengikuti aturan 2D/3D
function flyTo(t, ms = 900) {
  const zoom = clamp(zoomOfZ(t.z), map.getMinZoom(), map.getMaxZoom());
  const pitch = zoom >= Z3D ? Math.max(map.getPitch(), PITCH3D) : zoom < Z2D ? 0 : map.getPitch();
  const o = { center: lngLatOf(t.cx, t.cy), zoom, pitch, bearing: pitch ? map.getBearing() : 0, padding: camPadding() };
  if (ms <= 0 || reduceMotion()) map.jumpTo(o);
  else if (ms < 350) map.easeTo(Object.assign(o, { duration: ms }));
  else map.flyTo(Object.assign(o, { duration: ms, essential: true }));
}
function ensureVisible(ll) {
  const p = map.project(ll), s = mapSize(), I = insets(); let dx = 0, dy = 0;
  if (p.x < I.l + 90) dx = p.x - (I.l + 90); else if (p.x > s.x - I.r - 90) dx = p.x - (s.x - I.r - 90);
  if (p.y < 110) dy = p.y - 110; else if (p.y > s.y - I.b - 30) dy = p.y - (s.y - I.b - 30);
  if (dx || dy) map.panBy([dx, dy], { duration: 600 });
}
$('#zin').onclick = () => map.zoomIn(); $('#zout').onclick = () => map.zoomOut();
$('#zfit').onclick = () => flyTo(fit([0, 0, W, H], 0.96), 1000);

/* ---- peta dasar dan tema ---- */
function applyBase() {   // dasar sintetis: sembunyikan semua lapisan gaya OpenFreeMap, tampilkan terrain sintetis
  if (!overlaysReady) return; const syn = state.base === 'sintetis';
  styleLayerIds.forEach(id => { if (map.getLayer(id)) map.setLayoutProperty(id, 'visibility', syn ? 'none' : 'visible'); });
  if (map.getLayer('pb-3d')) map.setLayoutProperty('pb-3d', 'visibility', syn ? 'none' : 'visible');
}
function setBase(mode) {
  state.base = mode; document.body.dataset.base = mode; applyBase();
  $('#baseBtn').textContent = mode === 'osm' ? 'Dasar: OSM' : 'Dasar: Sintetis'; requestDraw();
}
$('#baseBtn').onclick = () => { state.baseUserSet = true; setBase(state.base === 'osm' ? 'sintetis' : 'osm'); };
$('#themeBtn').onclick = () => {
  state.dark = !state.dark; document.body.classList.toggle('base-light', !state.dark);
  const b = $('#themeBtn'); b.textContent = state.dark ? 'Gelap' : 'Terang'; b.setAttribute('aria-pressed', String(state.dark));
  overlaysReady = false; map.setStyle(styleFailed ? BLANK_STYLE : state.dark ? STYLE.dark : STYLE.light, { diff: false });
};

/* ---- tampilan 3D: Streets GL (https://github.com/strandedkitty/streets-gl) ----
   Streets GL adalah aplikasi WebGL2 mandiri, bukan pustaka, jadi dipasang sebagai iframe.
   Kameranya dibaca ulang dari hash URL "#lat,lon,pitch,yaw,jarak" setiap frame; mengganti hash
   iframe hanya memindah kamera tanpa memuat ulang halaman. Jarak dibatasi Streets GL maksimal 4000 m. */
const SGL_URL = 'https://streets.gl/';
const sgl = { open: false, big: false, follow: true, hold: 0, hash: '', ready: false };
const sglEl = $('#sgl'), sglFrame = $('#sglFrame');
const hasWebGL2 = (() => { try { return !!document.createElement('canvas').getContext('webgl2'); } catch (e) { return false; } })();
function sglView() {   // pusat area peta yang tidak tertutup panel, dan jarak kamera setara zoom Leaflet
  const ll = map.getCenter(), I = insets();   // pusat kamera MapLibre sudah memperhitungkan padding panel
  const mpp = 40075016.686 * Math.cos(ll.lat * Math.PI / 180) / (512 * Math.pow(2, map.getZoom()));
  return { lat: ll.lat, lon: ll.lng, dist: mpp * Math.max(240, mapEl.clientHeight - I.t - I.b) * 0.9 };
}
function sglApply(lat, lon, o = {}) {
  const h = [lat.toFixed(5), lon.toFixed(5), (o.pitch != null ? o.pitch : 42).toFixed(2), (o.yaw != null ? o.yaw : 0).toFixed(2), clamp(o.dist || 1200, 80, 4000).toFixed(2)].join(',');
  sgl.hash = h; $('#sglOpenTab').href = SGL_URL + '#' + h;
  $('#sglCap').textContent = o.label || (sgl.follow ? 'Mengikuti peta' : 'Kamera bebas');
  if (sgl.open && sglFrame.src) sglFrame.src = SGL_URL + '#' + h;   // hanya hash berubah: kamera pindah, tidak memuat ulang
}
function sglFollowMap() { if (!sgl.follow) return; const v = sglView(); sglApply(v.lat, v.lon, { dist: v.dist }); }
// pusatkan kamera 3D ke koordinat wilayah contoh (km); dipakai oleh titik, kandidat mall, dan usulan ruas
function sglFocus(x, y, o = {}) {
  const p = toLonLat(x, y); sgl.hold = performance.now() + 1800;   // tahan agar flyTo di peta 2D tidak menimpa fokus ini
  sglApply(p.lat, p.lon, { dist: o.dist || 700, pitch: o.pitch != null ? o.pitch : 36, yaw: o.yaw, label: o.label });
}
function sglShow(x, y, o) { if (x != null) sglFocus(x, y, o); setSgl(true); }
function setSgl(on) {
  if (on && !hasWebGL2) { toast('Peramban ini tidak mendukung WebGL2, jadi tampilan 3D Streets GL tidak bisa dibuka.', 6000); return; }
  if (on === sgl.open) return;
  sgl.open = on; sglEl.hidden = !on; $('#sglBtn').setAttribute('aria-pressed', String(on));
  if (on) {
    if (!sgl.hash || (sgl.follow && performance.now() > sgl.hold)) sglFollowMap();
    $('#sglLoad').classList.remove('done'); sgl.ready = false;
    sglFrame.src = SGL_URL + '#' + sgl.hash;
  } else {
    setSglBig(false); sglFrame.src = 'about:blank';   // bebaskan GPU saat ditutup
  }
}
function setSglBig(on) { sgl.big = on; sglEl.classList.toggle('big', on); document.body.classList.toggle('sgl-big', on); const b = $('#sglBig'); b.setAttribute('aria-pressed', String(on)); b.title = on ? 'Perkecil' : 'Perbesar'; b.setAttribute('aria-label', on ? 'Perkecil tampilan 3D' : 'Perbesar tampilan 3D'); }
sglFrame.addEventListener('load', () => { if (!sgl.open) return; sgl.ready = true; $('#sglLoad').classList.add('done'); });
$('#sglBtn').onclick = () => setSgl(!sgl.open);
$('#sglClose').onclick = () => setSgl(false);
$('#sglBig').onclick = () => setSglBig(!sgl.big);
$('#sglFollow').addEventListener('change', e => { sgl.follow = e.target.checked; if (sgl.follow) sglFollowMap(); else $('#sglCap').textContent = 'Kamera bebas'; });
document.addEventListener('keydown', e => { if (e.key === 'Escape' && sgl.big && !dlg.open) setSglBig(false); });
map.on('moveend', () => { if (sgl.open && performance.now() > sgl.hold) sglFollowMap(); });

/* ---- cuaca: butiran hujan, awan hujan, petir, langit mendung + kabut, cahaya redup, genangan basah berkilau ----
   Hujan, awan, dan petir digambar three.js di custom layer MapLibre (berbagi depth buffer, jadi tertutup bangunan 3D).
   three.js dimuat hanya saat cuaca pertama kali dinyalakan. Koordinat lokal: meter dari pusat wilayah contoh, z ke atas. */
const THREE_URL = 'https://cdn.jsdelivr.net/npm/three@0.170.0/build/three.module.min.js';
let THREE = null, threeLoading = null;
const loadThree = () => threeLoading || (threeLoading = import(THREE_URL).then(m => { THREE = m; return m; }));
const wx = {
  on: false, rain: true, clouds: true, bolts: true,
  storms: [],          // sel badai aktif: { x, y, r (km), i (0..1) }
  sim: null, day: 0, playT: 0,
  nextBolt: 0, bolts: [], audio: null
};
const WX_SKY = { 'sky-color': '#46525f', 'horizon-color': '#7d8894', 'fog-color': '#66717c', 'sky-horizon-blend': 0.7, 'horizon-fog-blend': 0.85, 'fog-ground-blend': 0.25 };
const CLOUD_ALT = 900;   // m
const NIGHT_SKY = { 'sky-color': '#0d1728', 'horizon-color': '#26384f', 'fog-color': '#1c2a3b', 'sky-horizon-blend': 0.6, 'horizon-fog-blend': 0.8, 'fog-ground-blend': 0.2 };
const wxLocal = (x, y) => [(x - W / 2) * 1000, (y - H / 2) * 1000];
const stormAt = (x, y, storms) => { let w = 0; for (const s of storms) { const d2 = (x - s.x) ** 2 + (y - s.y) ** 2, sg = s.r * 0.65; w += s.i * Math.exp(-d2 / (2 * sg * sg)); } return Math.min(1, w); };
const wxRaining = () => wx.storms.some(s => s.i > 0.05);
const normalLight = () => ({ anchor: 'viewport', color: '#ffffff', intensity: state.dark ? 0.32 : 0.42, position: [1.4, 300, 40] });

const RAIN_VS = `
uniform float uTime, uBox, uH, uLen, uSpeed; uniform vec2 uCenter, uWind; uniform vec4 uS[6]; uniform int uN;
attribute float aEnd; varying float vA;
float storm(vec2 p) { float w = 0.0; for (int i = 0; i < 6; i++) { if (i >= uN) break; vec2 d = p - uS[i].xy; float sg = uS[i].z * 0.65; w += uS[i].w * exp(-dot(d, d) / (2.0 * sg * sg)); } return clamp(w, 0.0, 1.0); }
void main() {
  vec2 xy = uCenter + mod(position.xy * uBox - uCenter, uBox) - 0.5 * uBox;   // butiran terikat ke dunia, diulang di sekitar kamera
  float z = mod(position.z * uH - uTime * uSpeed, uH);
  xy += uWind * (uH - z) * 0.25;
  float w = storm(xy);
  z += aEnd * uLen; xy -= aEnd * uWind * uLen * 0.6;
  float edge = 1.0 - smoothstep(0.36 * uBox, 0.5 * uBox, length(xy - uCenter));
  vA = smoothstep(0.12, 0.45, w) * edge * (1.0 - 0.75 * aEnd);
  gl_Position = projectionMatrix * modelViewMatrix * vec4(xy, z, 1.0);
}`;
const RAIN_FS = `uniform vec3 uColor; uniform float uAlpha; varying float vA; void main() { if (vA < 0.01) discard; gl_FragColor = vec4(uColor, vA * uAlpha); }`;

const wxLayer = {
  id: 'pb-wx-3d', type: 'custom', renderingMode: '3d',
  onAdd(m, gl) {
    const T = THREE;
    this.scene = new T.Scene(); this.camera = new T.Camera();
    const mc = maplibregl.MercatorCoordinate.fromLngLat(lngLatOf(W / 2, H / 2), 0), s = mc.meterInMercatorCoordinateUnits();
    this.model = new T.Matrix4().makeTranslation(mc.x, mc.y, mc.z).scale(new T.Vector3(s, -s, s));
    this.renderer = new T.WebGLRenderer({ canvas: m.getCanvas(), context: gl, antialias: true }); this.renderer.autoClear = false;
    // butiran hujan: segmen garis, posisi acak 0..1, dianimasikan di shader
    const N = 16000, pos = new Float32Array(N * 6), end = new Float32Array(N * 2);
    for (let i = 0; i < N; i++) { const a = Math.random(), b = Math.random(), c = Math.random(); pos.set([a, b, c, a, b, c], i * 6); end[i * 2 + 1] = 1; }
    const g = new T.BufferGeometry(); g.setAttribute('position', new T.BufferAttribute(pos, 3)); g.setAttribute('aEnd', new T.BufferAttribute(end, 1));
    this.rainU = {
      uTime: { value: 0 }, uBox: { value: 2000 }, uH: { value: 700 }, uLen: { value: 25 }, uSpeed: { value: 800 }, uCenter: { value: new T.Vector2() },
      uWind: { value: new T.Vector2(0.32, 0.1) }, uS: { value: Array.from({ length: 6 }, () => new T.Vector4()) }, uN: { value: 0 },
      uColor: { value: new T.Color(0xd6e6f5) }, uAlpha: { value: 0.55 }
    };
    this.rainObj = new T.LineSegments(g, new T.ShaderMaterial({ uniforms: this.rainU, vertexShader: RAIN_VS, fragmentShader: RAIN_FS, transparent: true, depthWrite: false }));
    this.rainObj.frustumCulled = false; this.scene.add(this.rainObj);
    // awan hujan: gumpalan ikosahedron pipih abu gelap
    this.scene.add(new T.AmbientLight(0xffffff, 0.75));
    const sun = new T.DirectionalLight(0xffffff, 0.9); sun.position.set(-0.5, 0.6, 1); this.scene.add(sun);
    this.cloudMat = new T.MeshLambertMaterial({ color: 0x9aa4ae, emissive: 0x000000, transparent: true, opacity: 0.8, depthWrite: false, flatShading: true });
    this.cloudGeo = new T.IcosahedronGeometry(1, 2); this.clouds = new T.Group(); this.scene.add(this.clouds); this.cloudSig = '';
    // petir
    this.boltMat = new T.LineBasicMaterial({ color: 0xf1ecff, transparent: true, opacity: 1, depthTest: false });
    this.boltGroup = new T.Group(); this.scene.add(this.boltGroup);
    this.map = m;
  },
  syncClouds() {
    const sig = wx.storms.map(s => s.r.toFixed(1)).join('|');
    if (sig !== this.cloudSig) {
      this.cloudSig = sig; while (this.clouds.children.length) this.clouds.remove(this.clouds.children[0]);
      const r = mulberry32(77);
      wx.storms.forEach((st, si) => {
        const n = Math.round(8 + st.r * 3), R = st.r * 1000;
        for (let k = 0; k < n; k++) {
          const a = r() * TAU, d = Math.sqrt(r()) * R * 0.75, sz = R * (0.22 + r() * 0.22), mesh = new THREE.Mesh(this.cloudGeo, this.cloudMat);
          mesh.userData = { si, ox: Math.cos(a) * d, oy: Math.sin(a) * d, oz: CLOUD_ALT + r() * 220, sz, sy: 0.7 + r() * 0.5 };
          mesh.rotation.z = r() * TAU; this.clouds.add(mesh);
        }
      });
    }
    for (const mesh of this.clouds.children) {   // ikuti posisi dan kekuatan badai saat ini
      const u = mesh.userData, st = wx.storms[u.si]; if (!st) { mesh.visible = false; continue; }
      const [lx, ly] = wxLocal(st.x, st.y), k = 0.6 + 0.4 * st.i; mesh.visible = st.i > 0.08;
      mesh.position.set(lx + u.ox, ly + u.oy, u.oz); mesh.scale.set(u.sz * k, u.sz * k * u.sy, u.sz * k * 0.32);
    }
  },
  render(gl, args) {
    const T = THREE, now = performance.now(), t = now / 1000, zoom = map.getZoom(), c = map.getCenter();
    this.camera.projectionMatrix = new T.Matrix4().fromArray(args.defaultProjectionData.mainMatrix).multiply(this.model);
    const raining = wx.on && wxRaining();
    // hujan: ukuran kotak mengikuti luas layar agar terlihat dari dekat maupun jauh
    const mpp = 40075016.686 * Math.cos(c.lat * Math.PI / 180) / (512 * Math.pow(2, zoom)), box = clamp(mpp * Math.max(mapEl.clientWidth, mapEl.clientHeight) * 1.35, 260, 42000);
    const p = xyOf(c), [cx, cy] = wxLocal(p.x, p.y), U = this.rainU;
    U.uTime.value = t; U.uBox.value = box; U.uH.value = box * 0.32; U.uLen.value = box * (map.getPitch() > 30 ? 0.0065 : 0.014); U.uSpeed.value = box * 0.36; U.uCenter.value.set(cx, cy);
    U.uN.value = Math.min(6, wx.storms.length);
    wx.storms.slice(0, 6).forEach((s, i) => { const [lx, ly] = wxLocal(s.x, s.y); U.uS.value[i].set(lx, ly, s.r * 1000, s.i); });
    U.uAlpha.value = state.dark ? 0.55 : 0.6; U.uColor.value.set(state.dark ? 0xd6e6f5 : 0x7f97ad);
    this.rainObj.visible = raining && wx.rain;
    // awan: tampak dari jauh, memudar saat kamera turun di bawah awan
    this.syncClouds();
    const cloudA = raining && wx.clouds ? (map.getPitch() < 25 ? 0.34 : 0.78) * (1 - smoothstep((zoom - 13.4) / 1.8)) : 0;   // dari atas tipis agar analisis tetap terbaca
    this.clouds.visible = cloudA > 0.01; this.cloudMat.opacity = cloudA;
    this.clouds.position.x = Math.sin(t * 0.05) * 120; this.clouds.position.y = (t * 6) % 400 - 200;
    // petir
    if (raining && wx.bolts && now > wx.nextBolt) { spawnBolt(this); wx.nextBolt = now + (1400 + Math.random() * 4200) / Math.max(0.35, Math.max(...wx.storms.map(s => s.i))); }
    let flash = 0;
    for (let i = this.boltGroup.children.length - 1; i >= 0; i--) {
      const b = this.boltGroup.children[i], age = now - b.userData.t0;
      if (age > 420) { this.boltGroup.remove(b); continue; }
      const on = age < 90 || (age > 150 && age < 230) || (age > 300 && age < 340); b.visible = on; if (on) flash = Math.max(flash, 1 - age / 420);
    }
    this.cloudMat.emissive.setScalar(flash * 0.55);
    this.renderer.resetState(); this.renderer.render(this.scene, this.camera);
    if (wx.on) map.triggerRepaint();
  }
};
function spawnBolt(layer) {
  // titik sambaran diambil acak, ditimbang intensitas badai
  let x = 0, y = 0, ok = false;
  for (let k = 0; k < 40 && !ok; k++) {
    const s = wx.storms[Math.floor(Math.random() * wx.storms.length)]; if (!s) return;
    x = s.x + (Math.random() - 0.5) * s.r * 1.6; y = s.y + (Math.random() - 0.5) * s.r * 1.6; ok = Math.random() < stormAt(x, y, wx.storms);
  }
  if (!ok) return;
  const T = THREE, [lx, ly] = wxLocal(x, y), group = new T.Group(), jag = CLOUD_ALT * 0.06;
  const path = (x0, y0, z0, z1, segs, spread) => { const pts = []; let px = x0, py = y0; for (let i = 0; i <= segs; i++) { const z = z0 + (z1 - z0) * i / segs; pts.push(new T.Vector3(px, py, z)); px += (Math.random() - 0.5) * spread; py += (Math.random() - 0.5) * spread; } return pts; };
  const main = path(lx + (Math.random() - 0.5) * 300, ly + (Math.random() - 0.5) * 300, CLOUD_ALT, 0, 16, jag);
  main[main.length - 1].set(lx, ly, 0);
  for (const off of [0, 3, -3]) group.add(new T.Line(new T.BufferGeometry().setFromPoints(main.map(v => v.clone().add(new T.Vector3(off, off, 0)))), layer.boltMat));
  for (let b = 0; b < 2; b++) { const at = main[3 + Math.floor(Math.random() * 6)]; group.add(new T.Line(new T.BufferGeometry().setFromPoints(path(at.x, at.y, at.z, at.z * 0.45, 6, jag * 1.4)), layer.boltMat)); }
  group.userData.t0 = performance.now(); layer.boltGroup.add(group);
  strikeFx(x, y);
}
// kilat layar, cincin sambaran di tanah, dan guruh (bila suara nyala)
function strikeFx(x, y) {
  const ll = lngLatOf(x, y), pt = map.project(ll), fl = $('#wxFlash');
  if (!reduceMotion()) {
    fl.style.setProperty('--fx', pt.x + 'px'); fl.style.setProperty('--fy', pt.y + 'px');
    [[0, 0.75], [80, 0.1], [150, 0.55], [260, 0]].forEach(([d, o]) => setTimeout(() => { fl.style.opacity = o; }, d));
  }
  const e = el('div', 'mk strike', '<i></i>'), mk = new maplibregl.Marker({ element: e, anchor: 'center' }).setLngLat(ll).addTo(map);
  setTimeout(() => mk.remove(), 1600);
  if (state.voice) thunder(Math.min(2.4, 0.35 + Math.hypot(x - view.cx, y - view.cy) * 0.35));
}
function thunder(delay) {
  try {
    const A = wx.audio || (wx.audio = new (window.AudioContext || window.webkitAudioContext)()), n = A.sampleRate * 2.6, buf = A.createBuffer(1, n, A.sampleRate), d = buf.getChannelData(0);
    let last = 0; for (let i = 0; i < n; i++) { last = (last + 0.02 * (Math.random() * 2 - 1)) / 1.02; d[i] = last * 3.2; }   // derau coklat
    const src = A.createBufferSource(), lp = A.createBiquadFilter(), g = A.createGain(), t0 = A.currentTime + delay;
    src.buffer = buf; lp.type = 'lowpass'; lp.frequency.value = 260;
    g.gain.setValueAtTime(0, t0); g.gain.linearRampToValueAtTime(0.9, t0 + 0.08); g.gain.exponentialRampToValueAtTime(0.01, t0 + 2.5);
    src.connect(lp).connect(g).connect(A.destination); src.start(t0); src.stop(t0 + 2.6);
  } catch (err) { /* audio tidak tersedia */ }
}

/* ---- tampilan suasana: langit, kabut, cahaya, redup ---- */
let baseSky = null;
function applyWxLook() {
  if (!overlaysReady) return;
  const on = wx.on && wxRaining(), night = TL.sim ? darkness(TL.t) : 0;   // simulasi waktu: malam lebih gelap
  try { map.setSky(on ? WX_SKY : night > 0.5 ? NIGHT_SKY : baseSky || undefined); } catch (err) { /* gaya tanpa langit */ }
  const L0 = on ? { anchor: 'viewport', color: '#b9c5d8', intensity: 0.2, position: [1.4, 300, 40] } : normalLight();
  map.setLight(Object.assign(L0, { intensity: L0.intensity * (1 - 0.55 * night), color: night > 0.5 ? '#9fb2d6' : L0.color }));
  fade('pb-wx-dim', Math.max(on ? (state.dark ? 0.18 : 0.24) : 0, night * 0.5));
  if (on && THREE && !map.getLayer('pb-wx-3d')) map.addLayer(wxLayer);
  else if (!on && map.getLayer('pb-wx-3d')) map.removeLayer('pb-wx-3d');
  $('#wxOn').checked = wx.on; $('#wxOut').textContent = on ? 'Hujan petir' : 'Cerah';
}
async function setWx(on) {
  wx.on = on;
  if (on && !wx.storms.length) { wx.storms = [{ x: view.cx, y: view.cy, r: 3.5, i: 1 }, { x: view.cx + 2.5, y: view.cy - 1.5, r: 2.4, i: 0.75 }]; }
  if (on && !THREE) {
    $('#wxOut').textContent = 'Memuat…';
    try { await loadThree(); } catch (err) { wx.on = false; toast('Pustaka three.js untuk efek cuaca tidak bisa dimuat. Periksa koneksi internet.', 6000); }
  }
  applyWxLook(); requestDraw();
}

/* ---- genangan basah: kilau riak bergerak di atas air (canvas source animasi, dimasker oleh kedalaman air) ---- */
const WXW = GX, WXH = GY;   // resolusi raster cuaca = sel 100 m
const wxWaterCv = mkCanvas(WXW, WXH), wxStormCv = mkCanvas(120, 85), wxSlideCv = mkCanvas(WXW, WXH), wxShineCv = mkCanvas(WXW * 2, WXH * 2);
const ripple = (() => {
  const cv = mkCanvas(96, 96), g = cv.getContext('2d'), r = mulberry32(5);
  for (let i = 0; i < 38; i++) { const x = r() * 96, y = r() * 96, w = 4 + r() * 10; g.strokeStyle = `rgba(255,255,255,${0.35 + r() * 0.5})`; g.lineWidth = 0.8; g.beginPath(); g.ellipse(x, y, w, w * 0.35, 0, 0, TAU); g.stroke(); }
  return cv;
})();
let shineT = 0;
function drawShine() {
  const g = wxShineCv.getContext('2d'), w = wxShineCv.width, h = wxShineCv.height, t = performance.now() / 1000;
  g.globalCompositeOperation = 'source-over'; g.clearRect(0, 0, w, h);
  const pat = g.createPattern(ripple, 'repeat'); pat.setTransform(new DOMMatrix().translate((t * 9) % 96, (t * 4) % 96));
  g.fillStyle = pat; g.globalAlpha = 0.55 + 0.25 * Math.sin(t * 2.1); g.fillRect(0, 0, w, h); g.globalAlpha = 1;
  g.globalCompositeOperation = 'destination-in'; g.imageSmoothingEnabled = true; g.drawImage(wxWaterCv, 0, 0, w, h);
}
function shineLoop() { if (wx.on && state.layers.hujan && TL.sim) { const n = performance.now(); if (n - shineT > 80) { shineT = n; drawShine(); } } requestAnimationFrame(shineLoop); }
requestAnimationFrame(shineLoop);

/* ---- pilih titik dan detail koordinat ---- */
let _FL = null;
function floodLevelGrid() {   // tinggi muka air minimum agar tiap sel tergenang (model bathtub terhubung ke laut)
  if (_FL) return _FL;
  const fl = new Float32Array(NCELL).fill(Infinity), hc = [], hv = [];
  const push = (c, v) => { hc.push(c); hv.push(v); let i = hc.length - 1; while (i > 0) { const p = (i - 1) >> 1; if (hv[p] <= hv[i]) break; [hc[p], hc[i]] = [hc[i], hc[p]]; [hv[p], hv[i]] = [hv[i], hv[p]]; i = p; } };
  const pull = () => {
    const c = hc[0], v = hv[0], lc = hc.pop(), lv = hv.pop();
    if (hc.length) { hc[0] = lc; hv[0] = lv; let i = 0; for (;;) { const l = 2 * i + 1, r = l + 1; let m = i; if (l < hc.length && hv[l] < hv[m]) m = l; if (r < hc.length && hv[r] < hv[m]) m = r; if (m === i) break; [hc[m], hc[i]] = [hc[i], hc[m]]; [hv[m], hv[i]] = [hv[i], hv[m]]; i = m; } }
    return [c, v];
  };
  for (let c = 0; c < NCELL; c++) {
    if (!land[c]) continue; const gx = c % GX, gy = (c / GX) | 0;
    if ((gy < GY - 1 && !land[c + GX]) || (gy > 0 && !land[c - GX]) || (gx > 0 && !land[c - 1]) || (gx < GX - 1 && !land[c + 1])) { fl[c] = elev[c]; push(c, fl[c]); }
  }
  while (hc.length) {
    const [c, v] = pull(); if (v > fl[c]) continue; const gx = c % GX, gy = (c / GX) | 0;
    for (const n of [gy < GY - 1 ? c + GX : -1, gy > 0 ? c - GX : -1, gx > 0 ? c - 1 : -1, gx < GX - 1 ? c + 1 : -1]) {
      if (n < 0 || !land[n]) continue; const nv = Math.max(v, elev[n]); if (nv < fl[n]) { fl[n] = nv; push(n, nv); }
    }
  }
  return (_FL = fl);
}
function nearestFac(x, y, t) { let b = 1e9; for (const f of FAC) if (f.t === t) { const d = Math.hypot(f.x - x, f.y - y); if (d < b) b = d; } return b; }
function renderDetail(sel) {
  const box = $('#detail');
  if (!sel) { box.innerHTML = '<p class="d-empty">Klik titik di peta, atau klik penanda fasilitas, untuk melihat detail koordinatnya di sini.</p>'; return; }
  const { x, y } = sel, c = cellOf(x, y), ev = evalSite(x, y, state.level), thr = Math.max(0, floodLevelGrid()[c]), lv = state.level;
  const flooded = thr <= lv, kind = sel.t != null ? FTYPE[sel.t] : sel.label ? 'Mall' : 'Titik terpilih';
  const badge = sel.t != null ? FGLY[sel.t] : sel.label ? 'M' : '+', title = sel.label || 'Titik terpilih';
  const ll = toLonLat(x, y), llTxt = `${ll.lat.toFixed(5)}, ${ll.lon.toFixed(5)}`;
  const rows = [
    ['Jenis', kind], ['Koordinat', `${llTxt}<small>${Math.abs(ll.lat).toFixed(4)}° LS, ${ll.lon.toFixed(4)}° BT</small>`], ['Wilayah', lokasiNama(x, y)],
    ['Ketinggian', `${f1(elev[c])} m dpl`], ['Zonasi', `${ZONES[zoneAt(x, y)].label}<small>zonasi sintetis</small>`],
    ['Kepadatan', `${f0(pop[c] / (CELL * CELL))} jiwa/km²`], ['Penduduk 3 km', `${ringkas(ev.cp)} jiwa`],
    ['Jalan arteri', `${f2(ev.dA)} km`], ['Mall terdekat', `${f1(ev.dm)} km`],
    ['RS terdekat', `${f1(nearestFac(x, y, 0))} km<small>garis lurus</small>`], ['Puskesmas', `${f1(nearestFac(x, y, 1))} km<small>garis lurus</small>`], ['Sekolah', `${f1(nearestFac(x, y, 2))} km<small>garis lurus</small>`],
    ['Banjir +' + f1(lv) + ' m', flooded ? `<span class="bad">Tergenang ${f1(lv - elev[c])} m</span>` : `<span class="good">Aman, ${f1(elev[c] - lv)} m di atas air</span>`],
    ['Mulai tergenang', thr <= 12 ? `+${f1(thr)} m` : 'di atas +12 m']
  ];
  const pos = v => clamp(v / 3.5 * 100, 0, 100) + '%';
  box.innerHTML = `<div class="d-title"><span class="d-badge">${badge}</span><h3>${esc(title)}</h3></div><p class="d-sub">${esc(llTxt)}</p>
  <div class="lvl"><div class="lvl-head"><span>Skenario banjir</span><b>+${f1(lv)} m</b></div><div class="lvl-bar"><i style="left:${pos(lv)}"></i>${thr <= 3.5 ? `<i class="thr" style="left:${pos(thr)}"></i>` : ''}</div><div class="lvl-scale"><span>0</span><span>+3,5 m</span></div></div>
  ${tlHydroHTML(sel)}
  <table class="kv">${rows.map(r => `<tr><th>${r[0]}</th><td>${r[1]}</td></tr>`).join('')}</table>
  <div class="d-actions"><button type="button" class="btn" data-a="center">Lihat 3D di peta</button><button type="button" class="btn" data-a="copy">Salin koordinat</button><button type="button" class="btn" data-a="sgl">Lihat di Streets GL</button><button type="button" class="btn primary" data-a="mall">Nilai untuk mall</button></div>`;
  box.querySelector('[data-a=center]').onclick = () => flyTo({ cx: x, cy: y, z: Math.max(view.z, zOfZoom(16.2)) }, 1400);
  box.querySelector('[data-a=copy]').onclick = () => { try { navigator.clipboard.writeText(llTxt).then(() => toast('Koordinat disalin: ' + llTxt, 2400), () => toast(llTxt, 4000)); } catch (e) { toast(llTxt, 4000); } };
  box.querySelector('[data-a=sgl]').onclick = () => sglShow(x, y, { label: title + ' · ' + lokasiNama(x, y) });
  box.querySelector('[data-a=mall]').onclick = () => ask('Apakah titik ini cocok untuk mall baru?');
  tlHydroMark();
}
function selectPoint(x, y, fac) {
  const c = cellOf(x, y);
  if (c < 0) { toast('Titik di luar wilayah contoh. Data sintetis hanya ada di dalam kotak putus-putus.'); return; }
  if (!land[c]) { toast('Titik ini di laut. Pilih lokasi di daratan.'); return; }
  state.point = { x, y }; state.sel = fac ? Object.assign({ x, y }, { t: fac.t, label: fac.label }) : { x, y };
  syncAnalysis(); renderChips(); renderDetail(state.sel); openPanel('titik'); ensureVisible(llOf(x, y));
  if (sgl.open) sglFocus(x, y, { label: (state.sel.label || 'Titik terpilih') + ' · ' + lokasiNama(x, y) });
  if (state.awaitMall) { state.awaitMall = false; $('#pickBanner').hidden = true; mapEl.classList.remove('picking'); ask('Apakah titik ini cocok untuk mall baru?'); }
}
map.on('click', e => { const t = e.originalEvent && e.originalEvent.target; if (t && t.closest && t.closest('.mk')) return; const p = xyOf(e.lngLat); selectPoint(p.x, p.y); });
let hoverRaf = 0;
map.on('mousemove', e => {
  if (hoverRaf) return; hoverRaf = requestAnimationFrame(() => {
    hoverRaf = 0; const p = xyOf(e.lngLat), c = cellOf(p.x, p.y);
    $('#hudCoord').textContent = `${Math.abs(e.lngLat.lat).toFixed(4)}° ${e.lngLat.lat < 0 ? 'LS' : 'LU'}, ${e.lngLat.lng.toFixed(4)}° BT`;
    $('#status').textContent = c < 0 ? 'Di luar wilayah contoh' : land[c] ? `elevasi ${f1(elev[c])} m | ${areaName(p.x, p.y)} | ${ZONES[zoneAt(p.x, p.y)].label} | ${f0(pop[c] / (CELL * CELL))} jiwa/km²` : 'laut (data sintetis)';
  });
});
function updateScale() {
  const opts = [0.05, 0.1, 0.2, 0.5, 1, 2, 5, 10, 20]; let km = opts[0];
  for (const o of opts) { km = o; if (o * view.z >= 70) break; }
  $('#scaleBar').style.width = (km * view.z) + 'px'; $('#scaleTxt').textContent = km < 1 ? `${f0(km * 1000)} m` : `${km} km`;
}
map.on('move', () => { const p = xyOf(map.getCenter()); view.cx = p.x; view.cy = p.y; view.z = view.zy = zOfZoom(map.getZoom()); updateScale(); });
map.on('zoom', setZoomClass);
setInterval(() => { try { $('#hudTime').textContent = new Date().toLocaleTimeString('id-ID', { hour12: false, timeZone: 'Asia/Jakarta' }).replace(/\./g, ':') + ' WIB'; } catch (e) { /* diabaikan */ } }, 1000);

/* ================= 6. panel lapisan ================= */
const ICONS = {
  genangan: '<path d="M2 9c2.2-2 3.8 2 6 0s3.8-2 6 0 3.8 2 6 0M2 14c2.2-2 3.8 2 6 0s3.8-2 6 0 3.8 2 6 0M2 19c2.2-2 3.8 2 6 0s3.8-2 6 0 3.8 2 6 0"/>',
  dampak: '<path d="M12 3l9.5 16.5h-19z"/><path d="M12 10v4.5M12 17.2v.3"/>',
  fasilitas: '<path d="M12 21s-6.5-5.6-6.5-11a6.5 6.5 0 0 1 13 0c0 5.4-6.5 11-6.5 11z"/><path d="M12 7.5v5M9.5 10h5"/>',
  mall: '<path d="M5 8h14l-1 12H6z"/><path d="M9 8V6.5a3 3 0 0 1 6 0V8"/>',
  jalan: '<path d="M7 21L9.5 3M17 21l-2.5-18M12 4v3M12 10v3M12 16v3"/>',
  penduduk: '<circle cx="9" cy="8" r="3.2"/><path d="M3 20c0-3.6 2.7-6 6-6s6 2.4 6 6"/><circle cx="17" cy="9" r="2.4"/><path d="M16.5 14c3 0 4.8 2 4.8 5"/>',
  zonasi: '<rect x="3.5" y="3.5" width="7" height="7"/><rect x="13.5" y="3.5" width="7" height="7"/><rect x="3.5" y="13.5" width="7" height="7"/><rect x="13.5" y="13.5" width="7" height="7"/>',
  sungai: '<path d="M4 3c4 3 0 6 4 9s0 6 4 9M14 3c4 3 0 6 4 9"/>',
  hujan: '<path d="M6 14a4 4 0 0 1 .6-7.9A6 6 0 0 1 18 7.5a3.5 3.5 0 0 1 0 6.5"/><path d="M8 17l-1 3M12 16l-1 4M16 17l-1 3"/>',
  longsor: '<path d="M3 20h18L9 6z"/><circle cx="16" cy="12" r="1.6"/><circle cx="18.5" cy="16" r="1.2"/>'
};
const LROWS = [
  { g: 'Analisis dampak' },
  { k: 'genangan', c: '#5bc8ff', lab: 'area tergenang' },
  { k: 'dampak', c: '#ff6a4d', lab: 'ruas jalan terdampak' },
  { g: 'Titik' },
  { k: 'fasilitas', c: '#12a594', lab: 'rumah sakit, puskesmas, sekolah', v: () => [FAC.length, f0, 'titik'] },
  { k: 'mall', c: '#9b8cff', lab: 'mall eksisting', v: () => [MALLS.length, f0, 'titik'] },
  { g: 'Data dasar' },
  { k: 'jalan', c: '#ffd479', lab: 'ruas jalan sintetis', v: () => [E, f0, 'ruas'] },
  { k: 'penduduk', c: '#f08a3c', lab: 'penduduk sintetis', v: () => [totalPop / 1e6, n => f1(n), 'juta'] },
  { k: 'zonasi', c: '#d65fa0', lab: 'zonasi RTRW sintetis', v: () => [5, f0, 'jenis'] },
  { k: 'sungai', c: '#8cc4e4', lab: 'sungai', v: () => [RIVERS.length, f0, 'sungai'] },
  { g: 'Cuaca (simulasi)' },
  { k: 'hujan', c: '#7fb2ff', lab: 'air pada waktu simulasi', v: () => [TL.sim ? TL.sim.stats[Math.floor(TL.t)].area : 0, f1, 'km²'] },
  { k: 'longsor', c: '#d9822b', lab: 'lereng rawan longsor tinggi', v: () => [TL.sim && TL.sim.stats[Math.floor(TL.t)].slideHi || 0, f1, 'km²'] }
];
const EYE = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2 12s4-7 10-7 10 7 10 7-4 7-10 7S2 12 2 12z"/><circle cx="12" cy="12" r="3"/><path class="slash" d="M4 4l16 16"/></svg>';
const lrowsEl = $('#lrows');
lrowsEl.innerHTML = LROWS.map(r => r.g ? `<div class="lgrp">${r.g}</div>` :
  `<div class="lrow" data-k="${r.k}" style="--c:${r.c}"><span class="ic"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${ICONS[r.k]}</svg></span><div><div class="num"><span class="nv">0</span><small class="nu"></small></div><div class="lab">${r.lab}</div></div><button type="button" class="eye" aria-label="Tampilkan atau sembunyikan lapisan ${r.k}">${EYE}</button></div>`).join('');
function tween(node, to, fmt, ms = 650) {
  const from = parseFloat(node.dataset.v || '0'), token = (node._tk = (node._tk || 0) + 1); node.dataset.v = String(to);
  if (reduceMotion() || from === to) { node.textContent = fmt(to); return; }
  const t0 = performance.now();
  (function s(now) { if (node._tk !== token) return; const k = Math.min(1, (now - t0) / ms), e = 1 - Math.pow(1 - k, 3); node.textContent = fmt(from + (to - from) * e); if (k < 1) requestAnimationFrame(s); })(t0);
}
function updateRowStats() {
  const st = floodStats(state.level), facTot = st.fac[0] + st.fac[1] + st.fac[2];
  const set = (k, to, fmt, unit, lab) => { const r = $(`.lrow[data-k=${k}]`, lrowsEl); tween($('.nv', r), to, fmt); $('.nu', r).textContent = unit; if (lab) $('.lab', r).textContent = lab; };
  set('genangan', st.area, f1, 'km²', `area tergenang pada +${f1(state.level)} m`);
  set('dampak', st.roads, f0, 'ruas', `jalan terdampak, ${f0(facTot)} fasilitas`);
  LROWS.forEach(r => { if (r.v) { const [to, fmt, unit] = r.v(); set(r.k, to, fmt, unit); } });
}
function syncRows() {
  $$('.lrow', lrowsEl).forEach(r => { const on = !!state.layers[r.dataset.k]; r.classList.toggle('off', !on); r.classList.toggle('on-glow', on); $('.eye', r).setAttribute('aria-pressed', String(on)); });
  renderLegend(); syncPanes(); requestDraw();
}
const syncLayerChecks = syncRows;
function setLayer(k, on) {
  state.layers[k] = on; if (k === 'jalan') state.jalanTouched = true;
  if (k === 'dampak' && on && !state.layers.genangan) state.layers.genangan = true;
  if (k === 'genangan' && !on) state.layers.dampak = false;
  syncRows();
}
lrowsEl.addEventListener('click', e => { const b = e.target.closest('.eye'); if (!b) return; const k = b.closest('.lrow').dataset.k; setLayer(k, !state.layers[k]); });
function renderLegend() {
  const Ls = state.layers, rows = [], ln = (bg, h, sh) => `<span class="sw line" style="background:${bg};height:${h}px;${sh ? 'box-shadow:0 0 6px ' + sh : ''}"></span>`;
  if (Ls.jalan) { const rc = ROADCOL[state.dark ? 'dark' : 'light']; rows.push(`<div class="lg-row">${ln(rc[0], 4)}Arteri</div><div class="lg-row">${ln(rc[1], 3)}Kolektor</div><div class="lg-row">${ln(rc[2], 2)}Lokal</div>`); }
  if (Ls.genangan) rows.push(`<div class="lg-title">Kedalaman genangan</div><div class="lg-row"><span class="sw ramp" style="background:linear-gradient(90deg,#78d7ff,#1e6ed7)"></span>0 sampai 3,5 m</div>`);
  if (Ls.genangan && Ls.dampak) rows.push(`<div class="lg-row">${ln(C.hit, 3, C.hit)}Ruas terdampak</div><div class="lg-row"><span class="sw pt" style="background:#d8473a;box-shadow:0 0 0 2px #ff6a4d"></span>Fasilitas terdampak</div>`);
  if (Ls.penduduk) rows.push(`<div class="lg-title">Kepadatan</div><div class="lg-row"><span class="sw ramp" style="background:linear-gradient(90deg,#fce0a0,#d66026,#781a28)"></span>rendah ke tinggi</div>`);
  if (Ls.zonasi) rows.push(`<div class="lg-title">Zonasi (sintetis)</div>` + ['dagang', 'permukiman', 'industri', 'rth', 'lindung'].map(k => `<div class="lg-row"><span class="sw" style="background:${ZONES[k].color}"></span>${ZONES[k].label}</div>`).join(''));
  if (Ls.fasilitas) rows.push(`<div class="lg-row">${FCOL.map((c, i) => `<span class="it"><span class="sw pt" style="background:${c}">${FGLY[i]}</span>${FTYPE[i]}</span>`).join('')}</div>`);
  if (Ls.mall) rows.push(`<div class="lg-row"><span class="sw pt sq" style="background:#6e5be8">M</span>Mall eksisting</div>`);
  if (TL.sim && Ls.hujan) rows.push(`<div class="lg-title">Kondisi air (simulasi waktu)</div>` + (TL.sim.kind === 'hujan' ? `<div class="lg-row"><span class="sw" style="background:rgba(38,52,72,.55)"></span>Bayangan awan: hujan turun, tanah basah</div>` : '') + WCLASS.map(wc => `<div class="lg-row wcl"><span class="sw" style="background:rgba(${wc.col.slice(0, 3).join(',')},.95)"></span><span><b>${wc.label}</b> ${wc.range}<small>${wc.note}</small></span></div>`).join('') + `<div class="lg-row">${ln('#b3122e', 3)}Jalan putus (air > 30 cm atau longsor)</div>`);
  if (TL.sim && TL.sim.kind === 'hujan' && Ls.longsor) rows.push(`<div class="lg-row"><span class="sw" style="background:#c4541c"></span>Rawan longsor tinggi</div><div class="lg-row"><span class="sw" style="background:rgba(232,150,60,.55)"></span>Rawan longsor sedang</div>`);
  if (gb.active) {
    if (gb.layers.vib) rows.push(`<div class="lg-title">Getaran paku bumi (${esc(PILE[gb.method].label)})</div>` + VIB.map(v => `<div class="lg-row"><span class="sw" style="background:${v.col}"></span>${v.label}, ≥ ${f1(v.mm)} mm/s</div>`).join(''));
    if (gb.layers.slope) rows.push(`<div class="lg-title">Kemiringan lereng (SRTM 30 m)</div>` + [['#f4a259', '15–25% agak curam'], ['#e4572e', '25–40% curam'], ['#8e1b3a', '> 40% sangat curam']].map(([c, t]) => `<div class="lg-row"><span class="sw" style="background:${c}"></span>${t}</div>`).join(''));
    if (gb.layers.flow) rows.push(`<div class="lg-row">${ln('#1f7ae0', 4)}Aliran limpasan dari tapak</div>`);
    if (gb.layers.mall) rows.push(`<div class="lg-row"><span class="sw" style="background:#9b8cff"></span>Massa mall (asumsi)</div>`);
  }
  if (state.proposals.length) rows.push(`<div class="lg-row">${ln(PROP, 5, PROP)}Usulan ruas baru</div>`);
  if (is3D && state.base !== 'sintetis') rows.push(`<div class="lg-title">Bangunan 3D (tinggi dari OSM)</div>` + BLDG.map(b => `<div class="lg-row"><span class="sw" style="background:${state.dark ? b.dark : b.light}"></span>${b.label}</div>`).join('') + `<div class="lg-note">Arahkan kursor ke bangunan untuk melihat tinggi. Bangunan tanpa data tinggi di OSM digambar rendah.</div>`);
  $('#legend').innerHTML = rows.join('');
}
function syncLevelUI() { $('#level').value = state.level; $('#levelOut').textContent = '+' + f1(state.level) + ' m'; updateRowStats(); }
$('#level').addEventListener('input', e => {
  state.level = parseFloat(e.target.value); $('#levelOut').textContent = '+' + f1(state.level) + ' m';
  if (!state.layers.genangan) { state.layers.genangan = true; state.layers.dampak = true; syncRows(); }
  updateRowStats(); if (state.sel) renderDetail(state.sel); requestDraw();
});
$('#calcImpact').onclick = () => ask('Hitung dampak banjir pada +' + f1(state.level).replace('.', ',') + ' m');
$('#drawAll').addEventListener('change', e => setDrawAll(e.target.checked));

/* ================= 7. percakapan ================= */
const log = $('#log');
const ICON_PLAY = '<svg viewBox="0 0 10 10" aria-hidden="true"><path d="M2 1l7 4-7 4z" fill="currentColor"/></svg>', ICON_STOP = '<svg viewBox="0 0 10 10" aria-hidden="true"><rect x="2" y="2" width="6" height="6" fill="currentColor"/></svg>';
const scrollLog = () => { log.scrollTop = log.scrollHeight; };
function addUser(t) { openPanel('analisis'); log.appendChild(el('div', 'msg user')).textContent = t; scrollLog(); }
function addTyping() { const m = el('div', 'msg bot', '<div class="typing" aria-label="Sedang menghitung"><i></i><i></i><i></i></div>'); log.appendChild(m); scrollLog(); return m; }
function provHTML(p) {
  return `<details class="prov"><summary>Jejak analisis</summary><div class="body">
  <h3>Layer</h3><ul>${p.layers.map(l => `<li>${esc(l)}</li>`).join('')}</ul>
  <h3>Sistem koordinat</h3><ul><li>${esc(p.crs || 'Tampil di EPSG:4326. Luas dan jarak dihitung pada bidang lokal dalam km; di produksi memakai EPSG:32749 (UTM 49S).')}</li></ul>
  <h3>Asumsi dan batas</h3><ul>${p.assum.map(l => `<li>${esc(l)}</li>`).join('')}</ul>
  ${p.sql ? `<h3>Setara di produksi (PostGIS)</h3><pre>${esc(p.sql)}</pre>` : ''}</div></details>`;
}
function toSpeech(t) {
  return t.replace(/<[^>]+>/g, '').replace(/km²/g, 'kilometer persegi').replace(/(\d)\s?km\b/g, '$1 kilometer').replace(/(\d)\s?m\b/g, '$1 meter')
    .replace(/%/g, ' persen').replace(/\+(?=\d)/g, 'plus ').replace(/\bdpl\b/g, 'di atas permukaan laut').replace(/\bRTRW\b/g, 'R T R W').replace(/\s+/g, ' ').trim();
}
let speakingBtn = null;
function pickVoice() { try { return speechSynthesis.getVoices().find(v => /^id([-_]|$)/i.test(v.lang)) || null; } catch (e) { return null; } }
function stopSpeak() { try { speechSynthesis.cancel(); } catch (e) { /* diabaikan */ } document.body.classList.remove('speaking'); if (speakingBtn) { speakingBtn.innerHTML = ICON_PLAY + '<span>Bacakan</span>'; speakingBtn = null; } }
function speak(text, btn) {
  if (!('speechSynthesis' in window)) return;
  try {
    stopSpeak(); const u = new SpeechSynthesisUtterance(toSpeech(text)); u.lang = 'id-ID'; const v = pickVoice(); if (v) u.voice = v;
    u.onstart = () => document.body.classList.add('speaking'); u.onend = u.onerror = () => { if (speakingBtn === btn) stopSpeak(); else document.body.classList.remove('speaking'); };
    if (btn) { speakingBtn = btn; btn.innerHTML = ICON_STOP + '<span>Berhenti</span>'; }
    speechSynthesis.speak(u);
  } catch (e) { /* peramban menolak suara */ }
}
function addBot(o) {
  const m = el('article', 'msg bot');
  m.innerHTML = `<div class="who"><span>Peta Berbicara</span><button type="button" class="speak" aria-label="Bacakan jawaban">${ICON_PLAY}<span>Bacakan</span></button></div>`;
  if (o.tools && o.tools.length) m.appendChild(el('ol', 'trace', o.tools.map(t => `<li><code>${esc(t[0])}</code><span>${esc(t[1])}</span></li>`).join('')));
  m.appendChild(el('p', 'lead', o.lead));
  if (o.tiles) m.appendChild(el('div', 'tiles', o.tiles.map(t => `<div class="tile ${t.cls || ''}"><div class="k">${t.k}</div><div class="v">${t.v}</div>${t.s ? `<div class="s">${t.s}</div>` : ''}</div>`).join('')));
  if (o.extra) m.appendChild(o.extra);
  if (o.note) m.appendChild(el('p', 'note', o.note));
  if (o.prov) m.insertAdjacentHTML('beforeend', provHTML(o.prov));
  const say = o.say || (o.lead + ' ' + (o.note || ''));
  const btn = $('.speak', m);
  btn.onclick = () => { if (speakingBtn === btn) stopSpeak(); else speak(say, btn); };
  if (!o.quiet) openPanel('analisis');
  log.appendChild(m); log.scrollTop = Math.max(0, m.offsetTop - 12);
  if (state.voice && o.autoSpeak !== false) speak(say, btn);
  return m;
}
function simple(text, note) { return addBot({ lead: text, note, autoSpeak: false }); }

/* ---- alat 1: genangan ---- */
async function runFlood(level) {
  level = clamp(Math.round(level * 10) / 10, 0.5, 3.5);
  state.level = level; state.layers.genangan = true; state.layers.dampak = true; state.impact = true; state.proposals = []; state.cands = []; syncLevelUI(); syncLayerChecks();
  const t0 = performance.now(), st = floodStats(level), ms = performance.now() - t0;
  const series = [0.5, 1, 1.5, 2, 2.5, 3].map(l => ({ l, p: floodStats(l).pop }));
  if (st.bbox) flyTo(fit([st.bbox[0], st.bbox[1] - 2.5, st.bbox[2], st.bbox[3] + 1.5], 0.96), 900);
  const L = f1(level), facTot = st.fac[0] + st.fac[1] + st.fac[2];
  const lead = st.cells === 0 ? `Pada tinggi muka air +${L} m tidak ada daratan yang tergenang.` :
    `Pada tinggi muka air +${L} m dpl, perkiraan genangan seluas ${f1(st.area)} km², atau ${f0(st.share * 100)}% daratan wilayah contoh. Sekitar ${ringkas(st.pop)} penduduk, ${f0(st.roads)} ruas jalan sepanjang ${f1(st.km)} km, dan ${f0(facTot)} fasilitas berada di zona genangan. Dampak penduduk terbesar ada di ${st.topZone}.`;
  const hi = series.reduce((a, b) => b.p > a.p ? b : a, series[0]);
  const extra = el('div', 'chart', barChart(series, level) + `<p class="cap">Penduduk di zona genangan menurut tinggi muka air. Batang biru: skenario yang sedang tampil.</p>`);
  // simulasi waktu 7 hari: pasang surut biasa, lalu gelombang badai mulai hari ke-4 sampai muka air +L m
  const rob = simulateRob(level); state.layers.genangan = false; state.layers.dampak = false; syncLayerChecks();
  tlLoad(rob, 0); setWx(false); tlPlay(true);
  const story = tlStory(rob);
  extra.insertAdjacentHTML('beforeend', `<h3 class="tl-h">Simulasi waktu 7 hari</h3>${tlChartHTML(rob)}`); extra.appendChild(story.box);
  addBot({
    tools: [[`analisis_genangan(tinggi=${L} m)`, `${f0(ms)} ms`], ['dampak_aset(jalan, fasilitas, penduduk)', 'sel 100 m'], ['simulasi_rob_per_jam(pasang surut + gelombang badai)', '168 jam']],
    lead: lead + ' Dalam simulasi waktu: ' + story.txt, say: lead + ' Ini perkiraan kasar: air laut dianggap naik merata, tanpa hujan, drainase, atau pompa.',
    tiles: [
      { k: 'Luas genangan', v: `${f1(st.area)} <small>km²</small>`, s: `${f0(st.share * 100)}% daratan`, cls: 'crit' },
      { k: 'Penduduk terdampak', v: ringkas(st.pop), s: `${f0(st.pop / totalPop * 100)}% dari ${ringkas(totalPop)}` },
      { k: 'Ruas jalan terdampak', v: `${f1(st.km)} <small>km</small>`, s: `${f0(st.roads)} ruas, ${f0(st.byCls[1])} arteri` },
      { k: 'Fasilitas terdampak', v: f0(facTot), s: `${st.fac[0]} RS, ${st.fac[1]} puskesmas, ${st.fac[2]} sekolah` }
    ],
    extra, note: 'Perkiraan kasar: genangan "bathtub" yang terhubung ke laut. Tidak memodelkan hujan, drainase, pompa, atau penurunan tanah. Untuk keputusan, jalankan model hidrodinamika dan tampilkan hasilnya di sini.',
    prov: {
      layers: ['dem_sintetis (sel 100 m, 240×170)', 'jalan_sintetis (' + f0(E) + ' ruas)', 'fasilitas_sintetis (' + FAC.length + ' titik)', 'penduduk_grid_sintetis (sel 100 m)'],
      assum: ['Sel tergenang bila elevasinya ≤ tinggi muka air dan terhubung ke laut lewat sel yang juga tergenang.', 'Ruas dihitung terdampak bila titik tengahnya berada di sel tergenang.', 'Penduduk disebar merata di dalam sel; angka adalah sintetis.'],
      sql: `-- Ilustrasi. dem_genangan_${L.replace(',', '_')}m: poligon hasil model, terhubung laut
SELECT count(*)                                        AS ruas,
       sum(ST_Length(ST_Transform(j.geom, 32749)))/1000 AS km
FROM   jalan j
JOIN   dem_genangan_${L.replace(',', '_')}m g ON ST_Intersects(j.geom, g.geom);`
    }
  });
}
function barChart(series, cur) {
  const w = 300, h = 118, pl = 8, pr = 8, pt = 14, pb = 22, max = Math.max(...series.map(s => s.p), 1), bw = (w - pl - pr) / series.length;
  let s = `<svg viewBox="0 0 ${w} ${h}" role="img" aria-label="Penduduk di zona genangan menurut tinggi muka air"><line class="axis" x1="${pl}" x2="${w - pr}" y1="${h - pb}" y2="${h - pb}"/>`;
  series.forEach((d, i) => {
    const bh = (h - pt - pb) * d.p / max, x = pl + i * bw + 6, y = h - pb - bh, on = Math.abs(d.l - cur) < 0.05;
    s += `<rect class="bar ${on ? 'cur' : ''}" x="${x}" y="${y}" width="${bw - 12}" height="${Math.max(1, bh)}" rx="2"/><text class="val" x="${x + (bw - 12) / 2}" y="${y - 3}" text-anchor="middle">${d.p >= 1e5 ? f0(d.p / 1e3) + 'rb' : d.p >= 1e3 ? f0(d.p / 1e3) + 'rb' : f0(d.p)}</text><text x="${x + (bw - 12) / 2}" y="${h - 8}" text-anchor="middle">+${f1(d.l)} m</text>`;
  });
  return s + '</svg>';
}

/* ---- alat 2: aksesibilitas dan ruas baru ---- */
const CITY = { x: 11.2, y: 11.0 };
function lokasiNama(x, y) {
  const dx = x - CITY.x, dy = y - CITY.y, d = Math.hypot(dx, dy);
  if (d < 0.9) return `${areaName(x, y)} (dekat pusat kota)`;
  const dirs = ['timur', 'timur laut', 'utara', 'barat laut', 'barat', 'barat daya', 'selatan', 'tenggara'];
  const k = ((Math.round(Math.atan2(dy, dx) / (Math.PI / 4)) % 8) + 8) % 8;
  return `${areaName(x, y)} (${f1(d)} km ${dirs[k]} pusat kota)`;
}
function crossesRiver(ax, ay, bx, by) { for (let i = 0; i <= 14; i++) { const t = i / 14; if (riverDist(lerp(ax, bx, t), lerp(ay, by, t)) < 0.15) return true; } return false; }
const DEST_LABEL = { '0': 'rumah sakit', '1': 'puskesmas', '2': 'sekolah', '0,1': 'rumah sakit atau puskesmas' };
function computeAccess(types) {
  const dests = [...new Set(FAC.filter(f => types.includes(f.t)).map(f => f.n))];
  const base = dijkstra(dests), m0 = accessMetrics(base), blocks = new Map();
  for (let n = 0; n < NN; n++) {
    const w = nodePop[n]; if (!w) continue; const d = Math.min(CAPD, base[n]), b = clamp(Math.floor(NY[n]), 0, NBY - 1) * NBX + clamp(Math.floor(NX[n]), 0, NBX - 1), g = w * d;
    const cur = blocks.get(b) || { sum: 0, best: -1, bestG: 0 }; cur.sum += g; if (g > cur.bestG) { cur.bestG = g; cur.best = n; } blocks.set(b, cur);
  }
  const top = [...blocks.values()].filter(b => b.best >= 0).sort((a, b) => b.sum - a.sum).slice(0, 24), cands = [];
  for (const b of top) {
    const n = b.best; let t = -1, bestC = 1e9, td = 0;
    nearNodes(NX[n], NY[n], 1.3, m => {
      if (m === n) return; const d = Math.hypot(NX[m] - NX[n], NY[m] - NY[n]); if (d < 0.35 || d > 1.3) return;
      const c = Math.min(CAPD, base[m]) + d * 1.15; if (c < bestC) { bestC = c; t = m; td = d; }
    });
    if (t < 0 || Math.min(CAPD, base[n]) - bestC < 0.6) continue;
    const len = td * 1.15, nd = dijkstra(dests, [[n, t, len]]);
    let benefit = 0, ben = 0, saved = 0;
    for (let k = 0; k < NN; k++) { const w = nodePop[k]; if (!w) continue; const g = Math.min(CAPD, base[k]) - Math.min(CAPD, nd[k]); if (g > 0) { benefit += w * g; if (g > 0.2) { ben += w; saved += w * g; } } }
    cands.push({ n, t, ax: NX[n], ay: NY[n], bx: NX[t], by: NY[t], len, benefit, ben, avgSave: ben ? saved / ben : 0, river: crossesRiver(NX[n], NY[n], NX[t], NY[t]) });
  }
  cands.sort((a, b) => b.benefit - a.benefit);
  const pick = [];
  for (const c of cands) { if (pick.length >= 3) break; if (pick.every(p => Math.hypot(p.ax - c.ax, p.ay - c.ay) > 2.5)) pick.push(c); }
  let m1 = m0;
  if (pick.length) m1 = accessMetrics(dijkstra(dests, pick.map(p => [p.n, p.t, p.len])));
  return { m0, m1, pick, nDest: dests.length, label: DEST_LABEL[types.join(',')] || 'fasilitas' };
}
async function runAccess(types) {
  types = types || [0, 1];
  const t0 = performance.now(), r = computeAccess(types), ms = performance.now() - t0;
  state.proposals = r.pick; state.cands = []; state.impact = false; state.layers.genangan = false; state.layers.dampak = false; state.layers.jalan = true; state.jalanTouched = true; syncLayerChecks();
  const tool = [`aksesibilitas(tujuan=${r.label}, n=${r.nDest})`, `${f0(ms)} ms`];
  if (!r.pick.length) { addBot({ tools: [tool], lead: `Jaringan jalan di wilayah contoh sudah menghubungkan penduduk ke ${r.label} dengan baik. Tidak ada usulan ruas baru yang menurunkan jarak secara berarti.`, autoSpeak: state.voice }); return; }
  const xs = r.pick.flatMap(p => [p.ax, p.bx]), ys = r.pick.flatMap(p => [p.ay, p.by]);
  flyTo(fit([Math.min(...xs) - .8, Math.min(...ys) - .8, Math.max(...xs) + .8, Math.max(...ys) + .8], 0.7), 900);
  if (sgl.open) sglFocusRoad(r.pick[0], 0);
  const p1 = r.pick[0], totalLen = r.pick.reduce((s, p) => s + p.len, 0), totalBen = r.pick.reduce((s, p) => s + p.ben, 0);
  const lead = `Saat ini penduduk rata-rata menempuh ${f2(r.m0.mean)} km lewat jaringan jalan ke ${r.label} terdekat, dan ${f0(r.m0.shareFar * 100)}% penduduk berjarak lebih dari 2 km. ${r.pick.length} usulan ruas baru memperpendek jarak bagi ${ringkas(totalBen)} penduduk, rata-rata ${f1(totalBen ? r.pick.reduce((s, p) => s + p.avgSave * p.ben, 0) / totalBen : 0)} km lebih dekat. Untuk seluruh wilayah, rata-rata hanya turun dari ${f2(r.m0.mean)} ke ${f2(r.m1.mean)} km karena usulannya lokal. Prioritas pertama ada di ${lokasiNama((p1.ax + p1.bx) / 2, (p1.ay + p1.by) / 2)}, sepanjang ${f0(p1.len * 1000)} m${p1.river ? ', melintasi sungai sehingga butuh jembatan' : ''}.`;
  const extra = el('div', 'list');
  r.pick.forEach((p, i) => {
    const b = el('button', 'item', `<span class="n">${i + 1}</span><span><span class="t">${lokasiNama((p.ax + p.bx) / 2, (p.ay + p.by) / 2)}${p.river ? ', lintas sungai' : ''}</span><br><span class="m">${f0(p.len * 1000)} m · ${ringkas(p.ben)} penduduk jadi lebih dekat · hemat rata-rata ${f1(p.avgSave)} km</span></span>`);
    b.type = 'button'; b.onclick = () => { flyTo(fit([Math.min(p.ax, p.bx) - .6, Math.min(p.ay, p.by) - .6, Math.max(p.ax, p.bx) + .6, Math.max(p.ay, p.by) + .6], 0.8), 700); if (sgl.open) sglFocusRoad(p, i); }; extra.appendChild(b);
  });
  addBot({
    tools: [tool, [`usulan_ruas(kandidat=24, pilih=${r.pick.length})`, `${f0(NN)} simpul`]],
    lead, say: lead + ` Ini jarak jaringan, bukan waktu tempuh. Tujuan yang dipakai adalah ${r.label}; biaya dan pembebasan lahan belum dihitung.`,
    tiles: [
      { k: `Jarak rata-rata ke ${r.label}`, v: `${f2(r.m0.mean)} → ${f2(r.m1.mean)} <small>km</small>`, cls: 'good' },
      { k: 'Penduduk > 2 km', v: `${f0(r.m0.shareFar * 100)}% → ${f0(r.m1.shareFar * 100)}%`, s: `${ringkas(r.m0.farPop)} → ${ringkas(r.m1.farPop)} jiwa` },
      { k: 'Total ruas baru', v: `${f1(totalLen)} <small>km</small>`, s: `${r.pick.length} usulan` },
      { k: 'Penduduk diuntungkan', v: ringkas(totalBen), s: 'jarak turun > 200 m' }
    ],
    extra, note: `Tujuan analisis adalah ${r.label}; itu pilihan, bukan fakta. Tanyakan juga "ruas baru ke sekolah" atau "ke rumah sakit". Usulan berbasis jarak jaringan; belum memperhitungkan biaya, pembebasan lahan, RTRW, lalu lintas, atau konstruksi jembatan.`,
    prov: {
      layers: ['jalan_sintetis (' + f0(E) + ' ruas, ' + f0(NN) + ' simpul)', `fasilitas_sintetis: ${r.label} (${r.nDest} simpul tujuan)`, 'penduduk_grid_sintetis → penduduk per simpul', 'sungai_sintetis (3 alur; jalan terputus kecuali di jembatan)'],
      assum: ['Jarak adalah panjang jaringan jalan terpendek ke fasilitas tujuan terdekat, dibatasi 10 km.', 'Ruas baru menghubungkan simpul yang terlayani paling buruk dengan simpul terdekat yang lebih dekat ke fasilitas; panjang = jarak lurus × 1,15.', 'Hasil adalah jangkauan jaringan, bukan model waktu tempuh.'],
      sql: `-- Ilustrasi (pgRouting 3.x)
SELECT node, agg_cost
FROM   pgr_drivingDistance(
         'SELECT id, source, target, cost, cost AS reverse_cost FROM jalan_edges',
         ARRAY(SELECT node FROM simpul_fasilitas WHERE jenis IN ('rumah_sakit','puskesmas')),
         10000, equicost := true);`
    }
  });
}

/* ---- alat 3: kesesuaian mall ---- */
const CRIT = [
  { k: 'pop', label: 'Pasar (≤3 km)', w: 30 }, { k: 'akses', label: 'Akses arteri', w: 25 },
  { k: 'saing', label: 'Jarak ke mall', w: 20 }, { k: 'banjir', label: 'Aman genangan', w: 25 }
];
function evalSite(x, y, level) {
  const c = cellOf(x, y), node = nodeOfCell[c], dA = node >= 0 ? Math.min(CAPD, distArteri()[node]) : CAPD;
  let dm = 1e9; for (const m of MALLS) dm = Math.min(dm, Math.hypot(x - m.x, y - m.y));
  const cp = catchment(x, y, 3), e = elev[c], fl = floodFor(level).mask[c] === 1, zk = zoneAt(x, y);
  return { x, y, cp, dA, dm, e, fl, zk, level, s: { pop: clamp(cp / maxCatch(), 0, 1), akses: 1 - clamp(dA / 2, 0, 1), saing: clamp((dm - 0.8) / 3.2, 0, 1), banjir: fl ? 0 : clamp((e - level) / 3, 0, 1) } };
}
const totalScore = (s, w) => { let a = 0, b = 0; for (const c of CRIT) { a += w[c.k] * s[c.k]; b += w[c.k]; } return b ? a / b * 100 : 0; };
function rawText(ev, k) {
  if (k === 'pop') return `${ringkas(ev.cp)} jiwa`;
  if (k === 'akses') return `${f2(ev.dA)} km`;
  if (k === 'saing') return `${f1(ev.dm)} km`;
  return ev.fl ? 'tergenang' : `+${f1(ev.e - ev.level)} m`;
}
function candHTML(ev, w, idx) {
  const sc = totalScore(ev.s, w), z = ZONES[ev.zk], chip = z.mall === 'ok' ? ['ok', 'Zonasi sesuai'] : z.mall === 'cond' ? ['cond', 'Zonasi bersyarat'] : ['no', 'Zonasi tidak sesuai'];
  return `<div class="cand-head"><div class="t">${idx ? idx + '. ' : ''}${lokasiNama(ev.x, ev.y)}<small>${fmtLL(ev.x, ev.y)}</small></div><div class="score">${f0(sc)}<small> /100</small></div></div>
  <div style="margin-top:4px"><span class="status-chip ${chip[0]}">${chip[1]}: ${z.label}</span></div>` +
    CRIT.map(c => `<div class="crit-row ${c.k === 'banjir' && ev.fl ? 'bad' : ''}"><span class="lbl">${c.label}</span><span class="track"><span class="fill" style="display:block;width:${f0(ev.s[c.k] * 100)}%"></span></span><span class="raw">${rawText(ev, c.k)}</span></div>`).join('');
}
function mallCard(evs, mode) {
  const w = {}; CRIT.forEach(c => { w[c.k] = c.w; });
  const root = el('div'), wbox = el('div', 'weights', `<h3>Bobot kriteria</h3><p>Bobot adalah keputusan kebijakan Bappeda. Ubah, lalu skor dan peringkat dihitung ulang.</p>` +
    CRIT.map(c => `<div class="wrow"><label for="w_${c.k}">${c.label}</label><input type="range" id="w_${c.k}" min="0" max="50" step="5" value="${c.w}"><output id="o_${c.k}">${c.w}</output></div>`).join(''));
  const list = el('div');
  function render() {
    let items = evs.map(ev => ({ ev, sc: totalScore(ev.s, w) }));
    if (mode === 'rank') { items.sort((a, b) => b.sc - a.sc); items = pickSeparated(items, 3); }
    list.innerHTML = ''; state.cands = [];
    items.forEach((it, i) => {
      const card = el('div', 'cand', candHTML(it.ev, w, mode === 'rank' ? i + 1 : 0)), b = el('button', 'btn small cand-3d', 'Lihat bangunan sekitar di 3D');
      b.type = 'button'; b.onclick = () => { flyTo({ cx: it.ev.x, cy: it.ev.y, z: zOfZoom(16) }, 1400); if (sgl.open) sglFocus(it.ev.x, it.ev.y, { dist: 900, label: `Kandidat mall${mode === 'rank' ? ' ' + (i + 1) : ''} · ${lokasiNama(it.ev.x, it.ev.y)}` }); };
      card.appendChild(b); list.appendChild(card); state.cands.push({ x: it.ev.x, y: it.ev.y, label: f0(it.sc) });
    });
    requestDraw();
  }
  wbox.addEventListener('input', e => { const id = e.target.id.slice(2); if (w[id] == null) return; w[id] = parseFloat(e.target.value); $('#o_' + id, wbox).textContent = w[id]; render(); });
  root.append(list, wbox); render(); return { root, initial: () => { const items = evs.map(ev => ({ ev, sc: totalScore(ev.s, w) })).sort((a, b) => b.sc - a.sc); return mode === 'rank' ? pickSeparated(items, 3) : items; } };
}
function pickSeparated(items, n) { const out = []; for (const it of items) { if (out.length >= n) break; if (out.every(o => Math.hypot(o.ev.x - it.ev.x, o.ev.y - it.ev.y) > 2.5)) out.push(it); } return out; }
const MALL_PROV = (mode) => ({
  layers: ['penduduk_grid_sintetis (radius 3 km)', 'jalan_sintetis → jarak jaringan ke arteri', 'mall_eksisting (5 titik, sintetis)', 'genangan pada tinggi muka air ' + '+' + f1(state.level) + ' m', 'zonasi_rtrw_sintetis (blok 1 km)'],
  assum: ['Skor 0 sampai 100 adalah rata-rata berbobot dari empat kriteria yang dinormalisasi 0 sampai 1.', 'Zonasi diperlakukan sebagai syarat: hanya zonasi sesuai atau bersyarat yang masuk peringkat. Zonasi di sini sintetis, bukan RTRW/RDTR yang berlaku.', 'Jarak ke mall terbaik pada 4 km atau lebih; di bawah 0,8 km mendapat skor nol.', 'Skor adalah alat bantu pemeringkatan, bukan izin atau rekomendasi investasi.'],
  sql: `-- Ilustrasi
SELECT p.id,
  (SELECT sum(g.jiwa) FROM penduduk_grid g
     WHERE ST_DWithin(g.geom::geography, p.geom::geography, 3000))      AS pasar_3km,
  (SELECT min(ST_Distance(m.geom::geography, p.geom::geography))/1000
     FROM mall m)                                                        AS jarak_mall_km,
  z.kelas_zonasi
FROM titik_kandidat p
JOIN zonasi_rtrw z ON ST_Intersects(z.geom, p.geom);`
});
async function runMallPoint(pt) {
  const t0 = performance.now(), ev = evalSite(pt.x, pt.y, state.level), ms = performance.now() - t0;
  const { root } = mallCard([ev], 'point'); state.proposals = [];
  const w0 = {}; CRIT.forEach(c => { w0[c.k] = c.w; }); const sc = totalScore(ev.s, w0), z = ZONES[ev.zk];
  const verdict = z.mall === 'no' ? 'Titik ini berada di zonasi yang tidak memperbolehkan mall, jadi tidak layak diteruskan.' : sc >= 70 ? 'Titik ini layak dikaji lebih lanjut.' : sc >= 50 ? 'Titik ini bersyarat dan perlu perbaikan pada kriteria yang lemah.' : 'Titik ini kurang cocok pada bobot saat ini.';
  const lead = `Titik di ${lokasiNama(pt.x, pt.y)} mendapat skor ${f0(sc)} dari 100 pada bobot awal. Zonasi sintetis: ${z.label.toLowerCase()}. Ada ${ringkas(ev.cp)} penduduk dalam radius 3 km, ${f2(ev.dA)} km dari jalan arteri, dan mall terdekat berjarak ${f1(ev.dm)} km. ${ev.fl ? `Titik ini tergenang pada skenario +${f1(state.level)} m.` : `Titik ini aman dari skenario +${f1(state.level)} m.`} ${verdict}`;
  addBot({ tools: [[`nilai_titik(${fmtLL(pt.x, pt.y)})`, `${f0(ms)} ms`], ['kriteria(pasar, akses, saing, banjir) + zonasi', '4 kriteria']], lead, extra: root, note: 'Skor memakai data sintetis. Bobot dan ambang adalah keputusan Bappeda; skor ini alat bantu, bukan rekomendasi akhir.', prov: MALL_PROV('point') });
  flyTo({ cx: pt.x, cy: pt.y, z: Math.max(view.z, 90) }, 700);
}
let mallEvals = null;
async function runMallRank() {
  const t0 = performance.now(), evs = [];
  for (let by = 0; by < NBY; by++) for (let bx = 0; bx < NBX; bx++) {
    const b = by * NBX + bx; if (blockLandFrac[b] < 0.5 || ZONES[blockZone[b]].mall === 'no') continue;
    evs.push(evalSite(bx + .5, by + .5, state.level));
  }
  const ms = performance.now() - t0; mallEvals = evs; state.proposals = [];
  const card = mallCard(evs, 'rank'), top = card.initial();
  const lead = `Dari ${f0(evs.length)} blok 1 km yang zonasinya memungkinkan, tiga lokasi teratas pada bobot awal adalah ${top.map((t, i) => `${i + 1}) ${lokasiNama(t.ev.x, t.ev.y)} dengan skor ${f0(t.sc)}`).join(', ')}. Lokasi pertama memiliki ${ringkas(top[0].ev.cp)} penduduk dalam radius 3 km dan berjarak ${f1(top[0].ev.dm)} km dari mall terdekat.`;
  const xs = top.map(t => t.ev.x), ys = top.map(t => t.ev.y);
  flyTo(fit([Math.min(...xs) - 1.5, Math.min(...ys) - 1.5, Math.max(...xs) + 1.5, Math.max(...ys) + 1.5], 0.8), 900);
  if (sgl.open) sglFocus(top[0].ev.x, top[0].ev.y, { dist: 900, label: 'Kandidat mall 1 · ' + lokasiNama(top[0].ev.x, top[0].ev.y) });
  addBot({ tools: [[`peringkat_lokasi(blok=1km, kandidat=${f0(evs.length)})`, `${f0(ms)} ms`], ['kriteria(pasar, akses, saing, banjir) + zonasi', '4 kriteria']], lead, say: lead + ' Bobot kriteria bisa Anda ubah. Itu keputusan kebijakan.', extra: card.root, note: 'Zonasi sintetis, bukan RTRW/RDTR yang berlaku. Peringkat adalah alat bantu, bukan rekomendasi investasi.', prov: MALL_PROV('rank') });
}

/* ---- alat 4: tampilan 3D (Streets GL) ---- */
// usulan ruas: kamera di tengah ruas, menghadap tegak lurus agar ruas melintang di layar
function sglFocusRoad(p, i) {
  const mx = (p.ax + p.bx) / 2, my = (p.ay + p.by) / 2, brg = Math.atan2(p.bx - p.ax, p.by - p.ay) * 180 / Math.PI;
  sglFocus(mx, my, { dist: clamp(p.len * 1000 * 1.6, 500, 2500), pitch: 40, yaw: ((brg + 90) % 360 + 360) % 360, label: `Usulan ruas ${i + 1} · ${lokasiNama(mx, my)}` });
}
function runMap3D() {
  const pt = state.point, v = pt || { x: view.cx, y: view.cy }, where = pt ? lokasiNama(pt.x, pt.y) : lokasiNama(v.x, v.y);
  flyTo({ cx: v.x, cy: v.y, z: Math.max(view.z, zOfZoom(16)) }, 1600);
  addBot({
    tools: [['kamera_3d(zoom=16, miring=' + PITCH3D + '°)', 'OpenFreeMap']],
    lead: `Peta saya perbesar ke ${where} dan beralih ke tampilan 3D. Bangunan berasal dari OpenStreetMap melalui OpenFreeMap; lapisan analisis yang aktif tetap tampil di permukaan tanah.`,
    note: 'Klik kanan lalu seret (atau Ctrl + seret) untuk memutar dan memiringkan. Perkecil peta untuk kembali ke tampilan datar 2D. Untuk bangunan yang lebih detail, ketik "buka streets gl".',
    autoSpeak: false
  });
}
function run3D() {
  if (!hasWebGL2) { simple('Peramban ini tidak mendukung WebGL2, jadi tampilan 3D Streets GL tidak bisa dibuka. Coba Chrome atau Edge terbaru.'); return; }
  const pt = state.point, where = pt ? lokasiNama(pt.x, pt.y) : 'tengah peta';
  if (pt) sglShow(pt.x, pt.y, { label: 'Titik terpilih · ' + where }); else { sglFollowMap(); setSgl(true); }
  addBot({
    tools: [['streets_gl(kamera=' + (pt ? 'titik terpilih' : 'pusat peta') + ')', 'OSM 3D']],
    lead: `Tampilan 3D Streets GL sudah saya buka di ${where}. Bangunan, jalan, dan pepohonan di sana berasal dari OpenStreetMap asli, dirender langsung di peramban. Kamera 3D mengikuti setiap titik, kandidat mall, dan usulan ruas yang Anda pilih.`,
    note: 'Lapisan analisis (genangan, zonasi, kandidat) masih sintetis dan belum ditumpuk di 3D. Seret di jendela 3D untuk memutar kamera; centang "Ikuti peta" agar kamera kembali sinkron dengan peta 2D.',
    autoSpeak: false
  });
}

/* ---- alat 5: simulasi hujan petir beberapa hari (neraca air sederhana per sel 100 m) ----
   Per hari: hujan × bobot sel badai → limpasan (koefisien zonasi, naik saat tanah jenuh) →
   (a) genangan lokal di cekungan bila melebihi kapasitas drainase, (b) debit tiap DAS dibanding kapasitas alur sungai,
   luapan menggenangi dataran rendah dekat sungai, (c) lereng jenuh menjadi rawan longsor, (d) sambaran petir.
   Lalu dampak: penduduk, jalan putus, fasilitas tergenang, dan akses jaringan ke RS/puskesmas. */
const RUNOFF_C = { dagang: 0.82, industri: 0.78, permukiman: 0.62, rth: 0.3, lindung: 0.22, laut: 0 };
const DRAIN_MM = { dagang: 38, industri: 34, permukiman: 30, rth: 60, lindung: 70, laut: 0 };   // kapasitas drainase per hari
const SOIL_CAP = 160;   // mm tampungan tanah sebelum jenuh
let _wxStatic = null;
function wxStatic() {   // besaran tetap per sel: DAS, elevasi relatif terhadap dasar sungai, kecekungan, kemiringan
  if (_wxStatic) return _wxStatic;
  const basin = new Int8Array(NCELL).fill(-1), rel = new Float32Array(NCELL), low = new Float32Array(NCELL), slope = new Float32Array(NCELL), rdist = new Float32Array(NCELL);
  for (let c = 0; c < NCELL; c++) {
    if (!land[c]) continue;
    const gx = c % GX, gy = (c / GX) | 0, x = (gx + .5) * CELL, y = (gy + .5) * CELL;
    let bi = 0, bd = 1e9; RIVERS.forEach((r, i) => { const d = Math.abs(x - riverX(r, y)); if (d < bd) { bd = d; bi = i; } });
    basin[c] = bi; rdist[c] = bd; rel[c] = elev[c] - elevation(riverX(RIVERS[bi], y), y);
    let s = 0, n = 0; for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) { const xx = gx + dx, yy = gy + dy; if (xx < 0 || yy < 0 || xx >= GX || yy >= GY) continue; const cc = yy * GX + xx; if (land[cc]) { s += elevS[cc]; n++; } }
    low[c] = clamp(s / n - elevS[c], 0, 2);
    slope[c] = Math.hypot(gEx[c], gEy[c]);   // m per km
  }
  const sl = []; for (let c = 0; c < NCELL; c++) if (land[c] && elev[c] > 25) sl.push(slope[c]); sl.sort((a, b) => a - b);
  const q = p => sl[Math.min(sl.length - 1, Math.floor(sl.length * p))] || 1e9;
  return (_wxStatic = { basin, rel, low, slope, rdist, slopeMed: q(0.8), slopeHi: q(0.93) });
}
let _adjEdge = null;
function adjEdge() { if (_adjEdge) return _adjEdge; const a = new Int32Array(2 * E), p = adjStart.slice(0, NN); for (let k = 0; k < E; k++) { a[p[EA[k]]++] = k; a[p[EB[k]]++] = k; } return (_adjEdge = a); }
function dijkstraBlocked(sources, blocked) {
  const ae = adjEdge(), saved = adjLen.slice();
  for (let p = 0; p < ae.length; p++) if (blocked[ae[p]]) adjLen[p] = Infinity;
  const d = dijkstra(sources); adjLen.set(saved); return d;
}
const RAIN_PATTERN = [48, 72, 40, 96, 84, 118, 62, 92, 76, 54, 66, 88, 58, 44];
function stormArea(t) {
  const col = /barat/.test(t) ? 0 : /timur/.test(t) ? 2 : 1, rx = RIVERS[col], band = /pesisir|pantai/.test(t) ? 'pesisir' : /kota|pusat/.test(t) && !/perbukitan|hulu|bukit/.test(t) ? 'kota' : 'hulu';
  const yy = { hulu: [4.2, 7.6], kota: [7.2, 10.2], pesisir: [10.5, 12.6] }[band], x = rx.x0 + 0.3;
  const names = ['Barat', 'Tengah', 'Timur'][col];
  return { label: band === 'hulu' ? `Perbukitan dan Kota ${names}` : band === 'kota' ? `Kota ${names}` : `Pesisir ${names}`, col,
    cells: [{ x: x - 0.4, y: yy[0], r: 3.3, i: 1 }, { x: x + 1.4, y: yy[1], r: 2.7, i: 0.85 }, { x: x - 2.1, y: (yy[0] + yy[1]) / 2, r: 2.1, i: 0.7 }] };
}
/* ---- simulasi berbasis waktu (per jam) dan pemutar waktu ----
   Dua skenario memakai mesin yang sama: hujan petir beberapa hari (neraca air per jam) dan banjir rob (pasang surut + gelombang badai).
   Kedalaman air tiap sel disimpan per jam (Uint8, langkah 1,5 cm), lalu diinterpolasi saat diputar dengan percepatan x1 sampai x10000. */
const DQ = 0.015;   // m per langkah kuantisasi kedalaman
const WCLASS = [   // kelas kondisi air: batas bawah (m), nama, arti di lapangan, warna
  { min: 0.02, key: 'genangan', label: 'Genangan', range: '2–10 cm', note: 'jalan licin, masih bisa dilalui', col: [150, 222, 255, 150] },
  { min: 0.1, key: 'rendah', label: 'Banjir rendah', range: '10–30 cm', note: 'motor sulit lewat, selokan meluap', col: [88, 178, 250, 185] },
  { min: 0.3, key: 'sedang', label: 'Banjir sedang', range: '30–70 cm', note: 'air masuk rumah, mobil kecil tidak bisa lewat', col: [38, 126, 228, 205] },
  { min: 0.7, key: 'tinggi', label: 'Banjir tinggi', range: '70–150 cm', note: 'setinggi dada, evakuasi dengan perahu', col: [18, 74, 184, 220] },
  { min: 1.5, key: 'sangat', label: 'Banjir sangat tinggi', range: '> 150 cm', note: 'melebihi tinggi orang dewasa, lantai 1 terendam', col: [84, 34, 156, 228] }
];
const wclassOf = d => { for (let k = WCLASS.length - 1; k >= 0; k--) if (d >= WCLASS[k].min) return k; return -1; };
const hhmm = t => String(Math.floor(((t % 24) + 24) % 24)).padStart(2, '0') + '.' + String(Math.floor((t % 1) * 60)).padStart(2, '0');
const clockTxt = t => `Hari ${Math.floor(t / 24) + 1} pukul ${hhmm(t)}`;
const dayPart = t => { const h = ((t % 24) + 24) % 24; return h < 5 ? 'dini hari' : h < 11 ? 'pagi' : h < 15 ? 'siang' : h < 18.5 ? 'sore' : 'malam'; };
const darkness = t => { const h = ((t % 24) + 24) % 24, s = Math.sin(Math.PI * (h - 6) / 12); return s > 0 ? Math.max(0, 1 - Math.pow(s, 0.45) * 1.15) : 1; };   // 0 siang, 1 malam
const DIURNAL = (() => { const w = []; for (let h = 0; h < 24; h++) w.push(0.12 + 2.3 * Math.exp(-((h - 15.5) ** 2) / (2 * 2.2 ** 2)) + 1.2 * Math.exp(-((h - 20.5) ** 2) / (2 * 1.6 ** 2)) + 0.25 * Math.exp(-((h - 3.5) ** 2) / (2 * 2 ** 2))); const s = w.reduce((a, b) => a + b, 0); return w.map(v => v / s); })();

// statistik satu jam dari kedalaman (Uint8) dan rawan longsor
function tlHourStats(q, off, slide, extra) {
  const cls = [0, 0, 0, 0, 0]; let popA = 0, popS = 0, maxD = 0, maxC = -1;
  for (let c = 0; c < NCELL; c++) {
    const v = q[off + c]; if (!v) continue; const d = v * DQ, k = wclassOf(d); if (k < 0) continue;
    cls[k]++; if (d >= 0.1) popA += pop[c]; if (d >= 0.5) popS += pop[c]; if (d > maxD) { maxD = d; maxC = c; }
  }
  let cut = 0, km = 0, cutSlide = 0;
  for (let k = 0; k < E; k++) { const c = ECELL[k], d = q[off + c] * DQ, s = slide && slide[c] === 2; if (d > 0.3 || s) { cut++; km += ELEN[k]; if (s) cutSlide++; } }
  const facWet = [0, 0, 0]; for (const f of FAC) if (q[off + f.c] * DQ > 0.3) facWet[f.t]++;
  const a = cls.map(n => n * CELL * CELL);
  return Object.assign({ cls: a, area: a.reduce((s, v) => s + v, 0), popA, popS, maxD, maxC, cut, km, cutSlide, facWet }, extra);
}

/* ---- skenario 1: hujan petir per jam ---- */
function simulateRainHourly(days, area) {
  const S = wxStatic(), AREA = CELL * CELL * 1e6, POSTD = 3, HN = (days + POSTD) * 24, rr = mulberry32(900 + days * 13 + area.col);
  const dayR = Array.from({ length: days }, (_, d) => RAIN_PATTERN[d % RAIN_PATTERN.length]), shift = dayR.map(() => Math.round((rr() - 0.5) * 3));
  const rainH = new Float32Array(HN); for (let t = 0; t < days * 24; t++) { const d = Math.floor(t / 24), h = t % 24; rainH[t] = dayR[d] * DIURNAL[(h - shift[d] + 24) % 24] * (0.75 + 0.5 * rr()); }
  const peakH = Math.max(...rainH);
  const stormsAt = t => area.cells.map((s, i) => ({ x: s.x + (t / 24) * 0.12 + Math.sin(t / 24 * 1.3 + i) * 0.35, y: s.y + Math.cos(t / 24 * 0.9 + i) * 0.3, r: s.r, i: s.i }));
  // bobot spasial badai per hari (posisi sel bergeser pelan)
  const wDay = Array.from({ length: days + POSTD }, (_, d) => { const st = stormsAt(d * 24 + 12), w = new Float32Array(NCELL); if (d >= days) return w; for (let c = 0; c < NCELL; c++) if (land[c]) w[c] = stormAt(((c % GX) + .5) * CELL, (((c / GX) | 0) + .5) * CELL, st); return w; });
  // DAS per segmen 1 km; kapasitas alur dirancang untuk debit puncak hujan 45 mm/hari, koefisien 0,6
  const NSEG = Math.ceil(GY / 10), seg = gy => Math.floor(gy / 10);
  const upA = RIVERS.map(() => new Float64Array(NSEG)); for (let c = 0; c < NCELL; c++) if (land[c]) upA[S.basin[c]][seg((c / GX) | 0)] += AREA;
  const cap = upA.map(a => { const o = new Float64Array(NSEG); let s = 0; for (let j = 0; j < NSEG; j++) { s += a[j]; o[j] = s * 0.045 * 0.6 / 24 * 1.5; } return o; });
  const UH = [0.08, 0.2, 0.22, 0.18, 0.13, 0.09, 0.06, 0.04];   // hidrograf satuan (per jam)
  const LAGH = 0.4, HIST = 24, hist = RIVERS.map(() => Array.from({ length: NSEG }, () => new Float64Array(HIST)));
  const soil = new Float32Array(NCELL), pond = new Float32Array(NCELL), riv = new Float32Array(NCELL), cum = new Float32Array(NCELL), slide = new Uint8Array(NCELL);
  const q = new Uint8Array(HN * NCELL), slides = [], stats = [], over = [], storms = [], seaL = null;
  for (let t = 0; t < HN; t++) {
    const d = Math.floor(t / 24), w = wDay[d], R = rainH[t], inflow = RIVERS.map(() => new Float64Array(NSEG));
    for (let c = 0; c < NCELL; c++) {
      if (!land[c]) continue;
      const gx = c % GX, gy = (c / GX) | 0, zn = zoneAt((gx + .5) * CELL, (gy + .5) * CELL);
      const r = R * w[c]; cum[c] += r;
      const sat = Math.min(1, soil[c] / SOIL_CAP), C0 = RUNOFF_C[zn] || 0.5, Ce = C0 + (1 - C0) * Math.pow(sat, 1.6), qq = r * Ce;
      soil[c] = Math.max(0, soil[c] + r - qq - 0.3);
      inflow[S.basin[c]][seg(gy)] += qq / 1000 * AREA;
      const ex = Math.max(0, qq - DRAIN_MM[zn] / 24 * 1.8);
      pond[c] = Math.min(1.6, pond[c] * (r > 0.5 ? 0.985 : 0.95) + ex / 1000 * (1.5 + 7 * S.low[c]));   // surut lebih cepat saat reda
      if (elev[c] > 25 && soil[c] > 0.7 * SOIL_CAP && cum[c] > 220) slide[c] = Math.max(slide[c], S.slope[c] >= S.slopeHi ? 2 : S.slope[c] >= S.slopeMed ? 1 : 0);
      else if (soil[c] < 0.5 * SOIL_CAP && slide[c]) slide[c] = 0;
    }
    // penelusuran debit: aliran dari segmen hulu tiba di hilir setelah 0,4 jam per km, disebar hidrograf satuan
    const stage = RIVERS.map((_, b) => {
      for (let j = 0; j < NSEG; j++) { const hb = hist[b][j]; hb.copyWithin(1, 0, HIST - 1); hb[0] = inflow[b][j]; }
      const st = new Float32Array(NSEG);
      for (let j = 0; j < NSEG; j++) {
        let Q = 0;
        for (let i = 0; i <= j; i++) { const lag = (j - i) * LAGH, l0 = Math.floor(lag), fr = lag - l0; for (let k = 0; k < UH.length; k++) { const a = k + l0; if (a < HIST) Q += hist[b][i][a] * UH[k] * (1 - fr); if (a + 1 < HIST) Q += hist[b][i][a + 1] * UH[k] * fr; } }
        st[j] = Q > cap[b][j] ? clamp(Q / cap[b][j] - 1, 0, 3.2) : 0;
      }
      return st;
    });
    over.push(stage.map(st => st.some(v => v > 0.3)));   // meluap berarti: muka air 30 cm di atas tanggul
    const off = t * NCELL;
    for (let c = 0; c < NCELL; c++) {
      if (!land[c]) continue;
      const h = stage[S.basin[c]][seg((c / GX) | 0)], target = h > 0 && S.rdist[c] < 1.3 ? Math.max(0, h - Math.max(0, S.rel[c] + 0.8)) : 0;
      riv[c] += (target - riv[c]) * (target > riv[c] ? 0.35 : 0.08);
      const dp = Math.max(pond[c], riv[c]); q[off + c] = dp < 0.005 ? 0 : Math.min(255, Math.round(dp / DQ));
    }
    if (t % 3 === 0) slides.push(slide.slice());
    const st = stormsAt(t).map(s => Object.assign(s, { i: s.i * (R > 0.05 ? 0.35 + 0.65 * R / peakH : 0) }));
    storms.push(st);
    let sat = 0, sc = 0; for (let c = 0; c < NCELL; c += 7) if (w[c] > 0.6 || (d >= days && wDay[days - 1][c] > 0.6)) { sat += Math.min(1, soil[c] / SOIL_CAP); sc++; }
    let slideHi = 0; for (let c = 0; c < NCELL; c++) if (slide[c] === 2) slideHi++;
    stats.push(tlHourStats(q, off, slide, { rain: R, sat: sc ? sat / sc : 0, slideHi: slideHi * CELL * CELL, over: over[t] }));
  }
  return { kind: 'hujan', label: area.label, area, days, hours: HN, rainH, peakH, dayR, q, slides, stats, storms, wDay, seaL };
}

/* ---- skenario 2: banjir rob (pasang surut + gelombang badai) per jam ---- */
function simulateRob(peak) {
  const HN = 7 * 24, A = 0.35, S0 = Math.max(0, peak - 0.2), q = new Uint8Array(HN * NCELL), dep = new Float32Array(NCELL), seaL = new Float32Array(HN), stats = [];
  const surge = t => t < 78 ? 0 : t < 117 ? S0 * smoothstep((t - 78) / 39) : t < 126 ? S0 : S0 * (1 - smoothstep((t - 126) / 34)) + 0.1 * smoothstep((t - 126) / 34) * (t < 160 ? 1 : 0);
  const coastD = new Float32Array(NCELL); for (let c = 0; c < NCELL; c++) coastD[c] = coastY(((c % GX) + .5) * CELL) - (((c / GX) | 0) + .5) * CELL;
  for (let t = 0; t < HN; t++) {
    const W = -0.15 + A * Math.cos(TAU * (t - 117) / 12.42) + surge(t);   // pasang tertinggi tepat Hari 5 pukul 21.00 seaL[t] = W;
    const { mask } = floodFor(Math.max(0, W)), off = t * NCELL;
    for (let c = 0; c < NCELL; c++) {
      if (!land[c]) continue;
      const target = mask[c] ? Math.max(0, W - elev[c]) : 0, rate = target > dep[c] ? 0.55 * Math.exp(-Math.max(0, coastD[c]) / 3) : 0.12;
      dep[c] += (target - dep[c]) * rate; q[off + c] = dep[c] < 0.005 ? 0 : Math.min(255, Math.round(dep[c] / DQ));
    }
    stats.push(tlHourStats(q, off, null, { sea: W }));
  }
  return { kind: 'rob', label: `Banjir rob +${f1(peak)} m`, peak, hours: HN, seaL, q, stats, storms: null, slides: null };
}

/* ---- kejadian penting untuk narasi dan penanda di linimasa ---- */
function tlEvents(sim) {
  const S = sim.stats, ev = [], cname = c => c >= 0 ? lokasiNama(((c % GX) + .5) * CELL, (((c / GX) | 0) + .5) * CELL) : '';
  const firstRain = sim.rainH ? sim.rainH.findIndex(v => v > 0.5) : -1;
  if (firstRain >= 0) ev.push({ t: firstRain, k: 'hujan', txt: 'Hujan pertama turun', sub: 'tanah masih menyerap' });
  WCLASS.forEach((wc, k) => {
    const t = S.findIndex(s => s.cls.slice(k).reduce((a, b) => a + b, 0) >= 0.05);
    if (t >= 0) ev.push({ t, k: wc.key, txt: `${wc.label} pertama (${wc.range})`, sub: `${cname(S[t].maxC)}; ${wc.note}` });
  });
  if (sim.kind === 'hujan') {
    ['Kali Barat', 'Kali Tengah', 'Kali Timur'].forEach((nm, i) => { const t = S.findIndex(s => s.over[i]); if (t >= 0) ev.push({ t, k: 'sungai', txt: `${nm} meluap`, sub: 'debit melebihi kapasitas alur' }); });
    const ts = S.findIndex(s => s.slideHi > 0.05); if (ts >= 0) ev.push({ t: ts, k: 'longsor', txt: 'Lereng mulai rawan longsor', sub: 'tanah jenuh setelah hujan kumulatif lebih dari 220 mm' });
  }
  const pk = S.reduce((b, s, i) => s.area > S[b].area ? i : b, 0);
  if (S[pk].area > 0.05) {
    ev.push({ t: pk, k: 'puncak', txt: 'Puncak genangan', sub: `${f1(S[pk].area)} km², kedalaman maks ${f1(S[pk].maxD)} m di ${cname(S[pk].maxC)}` });
    const ts = S.findIndex((s, i) => i > pk && s.area < S[pk].area * 0.2); if (ts > 0) ev.push({ t: ts, k: 'surut', txt: 'Air surut', sub: `tersisa ${f1(S[ts].area)} km²` });
  }
  return ev.sort((a, b) => a.t - b.t);
}

/* ---- pemutar waktu ---- */
const TL = { sim: null, t: 0, playing: false, speed: 10000, lastReal: 0, lastHour: -1, lastDraw: 0, events: [], hydroCache: new Map() };
const tlEl = $('#tl');
function tlLoad(sim, startAt = 0) {
  TL.sim = sim; TL.t = startAt; TL.lastHour = -1; TL.events = tlEvents(sim); TL.hydroCache.clear();
  tlEl.hidden = false; document.body.classList.add('tl-on');
  $('#tlRange').max = sim.hours - 1; $('#tlTitle').textContent = sim.label;
  $('#tlSvg').innerHTML = tlTrackSvg(sim);
  state.layers.hujan = true; if (sim.kind === 'hujan') state.layers.longsor = true; syncLayerChecks();
  tlRender(true); renderLegend();
}
function tlClose() {
  tlPlay(false); TL.sim = null; tlEl.hidden = true; document.body.classList.remove('tl-on');
  wx.storms = []; applyWxLook(); state.layers.hujan = false; state.layers.longsor = false; syncLayerChecks();
  const cut = map.getSource('pb-wx-cut'); if (cut) cut.setData(fc([]));
  fade('pb-wx-dim', 0); renderLegend(); if (state.sel) renderDetail(state.sel);
}
function tlPlay(on) {
  TL.playing = on && !!TL.sim; if (TL.playing && TL.t >= TL.sim.hours - 1.01) TL.t = 0;
  const b = $('#tlPlay'); b.innerHTML = TL.playing ? '<svg viewBox="0 0 12 12"><rect x="2.5" y="2" width="2.6" height="8" fill="currentColor"/><rect x="6.9" y="2" width="2.6" height="8" fill="currentColor"/></svg>' : '<svg viewBox="0 0 12 12"><path d="M3 1.8l7 4.2-7 4.2z" fill="currentColor"/></svg>';
  b.setAttribute('aria-label', TL.playing ? 'Jeda' : 'Putar'); TL.lastReal = performance.now();
}
function tlSeek(t) { TL.t = clamp(t, 0, TL.sim.hours - 1); tlRender(true); }
function tlSpeedTxt() { const s = TL.sim; if (!s) return ''; const secs = s.hours * 3600 / TL.speed; return secs < 120 ? `${f0(secs)} detik` : secs < 7200 ? `${f0(secs / 60)} menit` : secs < 172800 ? `${f1(secs / 3600)} jam` : `${f0(secs / 86400)} hari`; }
function tlLoop(now) {
  if (TL.sim && TL.playing) {
    const dt = Math.min(0.25, (now - TL.lastReal) / 1000); TL.lastReal = now;
    TL.t += dt * TL.speed / 3600;
    if (TL.t >= TL.sim.hours - 1) { TL.t = TL.sim.hours - 1; tlPlay(false); }
    if (now - TL.lastDraw > 66 || !TL.playing) tlRender(false);
  }
  requestAnimationFrame(tlLoop);
}
requestAnimationFrame(tlLoop);

// kedalaman satu sel pada waktu t (interpolasi antar jam)
function tlDepth(c, t = TL.t) { const s = TL.sim; if (!s || c < 0) return 0; const h = Math.floor(t), h1 = Math.min(h + 1, s.hours - 1), f = t - h; return (s.q[h * NCELL + c] * (1 - f) + s.q[h1 * NCELL + c] * f) * DQ; }
function tlRender(force) {
  const s = TL.sim; if (!s) return; TL.lastDraw = performance.now();
  const t = TL.t, h = Math.floor(t), h1 = Math.min(h + 1, s.hours - 1), f = t - h, N = NCELL, q = s.q, o0 = h * N, o1 = h1 * N;
  // air: warna bertingkat per kelas; tanah basah tipis saat hujan
  const g = wxWaterCv.getContext('2d'), im = g.createImageData(WXW, WXH), a = im.data;
  for (let c = 0; c < N; c++) {
    const v0 = q[o0 + c], v1 = q[o1 + c]; let col = null;
    if (v0 || v1) { const k = wclassOf((v0 * (1 - f) + v1 * f) * DQ); if (k >= 0) col = WCLASS[k].col; }
    if (!col) continue;
    const gx = c % GX, gy = (c / GX) | 0, o = ((GY - 1 - gy) * WXW + gx) * 4; a[o] = col[0]; a[o + 1] = col[1]; a[o + 2] = col[2]; a[o + 3] = col[3];
  }
  g.putImageData(im, 0, 0); pushCanvas('pb-wx-water');
  // badai untuk efek visual (posisi bergerak halus)
  if (s.storms) { const A0 = s.storms[h], A1 = s.storms[h1]; wx.storms = A0.map((p, i) => ({ x: lerp(p.x, A1[i].x, f), y: lerp(p.y, A1[i].y, f), r: p.r, i: lerp(p.i, A1[i].i, f) })); }
  else wx.storms = [];
  $('#tlRange').value = t; $('#tlClock').textContent = `Hari ${Math.floor(t / 24) + 1} · ${hhmm(t)}`; $('#tlPhase').textContent = dayPart(t);
  $('#tlEta').textContent = `${s.hours / 24} hari ≈ ${tlSpeedTxt()}`;
  if (h !== TL.lastHour || force) { TL.lastHour = h; tlHourChanged(h); }
  map.triggerRepaint();
}
function tlHourChanged(h) {
  const s = TL.sim, St = s.stats[h];
  // jalan putus, rawan longsor, bayangan awan
  const cut = map.getSource('pb-wx-cut'), rf = roadFeatures(), sl = s.slides ? s.slides[Math.min(s.slides.length - 1, Math.floor(h / 3))] : null;
  if (cut) { const fts = []; for (let k = 0; k < E; k++) { const c = ECELL[k]; if (s.q[h * NCELL + c] * DQ > 0.3 || (sl && sl[c] === 2)) fts.push(rf[k]); } cut.setData(fc(fts)); }
  { const gg = wxSlideCv.getContext('2d'), im = gg.createImageData(WXW, WXH), a = im.data;
    if (sl) for (let c = 0; c < NCELL; c++) { const v = sl[c]; if (!v) continue; const o = ((GY - 1 - ((c / GX) | 0)) * WXW + c % GX) * 4; a[o] = v === 2 ? 196 : 232; a[o + 1] = v === 2 ? 84 : 150; a[o + 2] = v === 2 ? 28 : 60; a[o + 3] = v === 2 ? 215 : 120; }
    gg.putImageData(im, 0, 0); pushCanvas('pb-wx-slide'); }
  { const gg = wxStormCv.getContext('2d'), w = wxStormCv.width, hh = wxStormCv.height, im = gg.createImageData(w, hh), a = im.data;
    if (wx.storms.length) for (let py = 0; py < hh; py++) for (let px = 0; px < w; px++) { const x = (px + .5) / w * W, y = H - (py + .5) / hh * H, v = stormAt(x, y, wx.storms), o = (py * w + px) * 4; a[o] = 38; a[o + 1] = 52; a[o + 2] = 72; a[o + 3] = 150 * smoothstep((v - 0.06) / 0.5); }
    gg.putImageData(im, 0, 0); pushCanvas('pb-wx-storm'); }
  // siang-malam dan suasana hujan
  applyWxLook();
  // status dan kelas kondisi
  const topK = St.cls.reduce((b, v, i) => v > 0.01 ? i : b, -1), ovr = St.over ? ['Kali Barat', 'Kali Tengah', 'Kali Timur'].filter((_, i) => St.over[i]) : [];
  const bits = [];
  if (s.kind === 'hujan') bits.push(St.rain > 0.3 ? `Hujan ${f1(St.rain)} mm/jam` : 'Tidak hujan');
  if (s.kind === 'rob') bits.push(`Muka air laut ${St.sea >= 0 ? '+' : ''}${f2(St.sea)} m`);
  if (ovr.length) bits.push(`${ovr.join(', ')} meluap`);
  bits.push(topK < 0 ? 'Belum ada genangan' : `Terparah: ${WCLASS[topK].label.toLowerCase()} (${WCLASS[topK].range})`);
  if (St.maxD > 0.02) bits.push(`maks ${f2(St.maxD)} m`);
  $('#tlStatus').innerHTML = bits.map((b, i) => `<span${i === bits.length - 2 || /meluap/.test(b) ? ' class="hot"' : ''}>${esc(b)}</span>`).join('');
  $('#tlClasses').innerHTML = WCLASS.map((wc, k) => `<span class="c${St.cls[k] > 0.005 ? '' : ' zero'}"><i style="background:rgba(${wc.col.slice(0, 3).join(',')},.95)"></i>${wc.label}<b>${f1(St.cls[k])} km²</b></span>`).join('')
    + `<span class="c tot"><b>${ringkas(St.popA)}</b> terdampak</span><span class="c tot"><b>${f0(St.cut)}</b> ruas putus</span>`;
  $$('#tlSvg .now').forEach(n => n.setAttribute('x', (h / (s.hours - 1)) * 1000));
  updateRowStats(); tlHydroMark(); requestDraw();
}

/* ---- latar penggeser: pita malam, hujan/air laut, luas genangan, penanda kejadian ---- */
function tlTrackSvg(s) {
  const N = s.hours, Wd = 1000, Hd = 46, x = t => t / (N - 1) * Wd; let g = '';
  for (let d = 0; d * 24 < N; d++) { g += `<rect class="night" x="${x(d * 24)}" y="0" width="${x(6)}" height="${Hd}"/><rect class="night" x="${x(d * 24 + 18.5)}" y="0" width="${x(5.5)}" height="${Hd}"/>`; if (d) g += `<line class="dsep" x1="${x(d * 24)}" x2="${x(d * 24)}" y1="0" y2="${Hd}"/>`; g += `<text class="dl" x="${x(d * 24 + 12)}" y="${Hd - 3}" text-anchor="middle">${d + 1}</text>`; }
  if (s.rainH) { const m = Math.max(...s.rainH, 1); for (let t = 0; t < N; t++) if (s.rainH[t] > 0.05) g += `<rect class="rb" x="${x(t)}" y="${0}" width="${Math.max(0.8, Wd / N)}" height="${s.rainH[t] / m * 18}"/>`; }
  if (s.seaL) { let p = ''; const lo = Math.min(...s.seaL), hi = Math.max(...s.seaL); for (let t = 0; t < N; t++) p += `${t ? 'L' : 'M'}${x(t)},${4 + (1 - (s.seaL[t] - lo) / (hi - lo || 1)) * 16}`; g += `<path class="sea" d="${p}"/>`; }
  { const m = Math.max(...s.stats.map(v => v.area), 0.1); let p = ''; s.stats.forEach((v, t) => { p += `${t ? 'L' : 'M'}${x(t)},${Hd - 10 - v.area / m * 22}`; }); g += `<path class="ar" d="${p}"/>`; }
  TL.events.forEach(e => { g += `<line class="ev ev-${e.k}" x1="${x(e.t)}" x2="${x(e.t)}" y1="0" y2="${Hd - 10}"><title>${esc(clockTxt(e.t) + ': ' + e.txt)}</title></line>`; });
  return g + `<rect class="now" x="0" y="0" width="3" height="${Hd}"/>`;
}

/* ---- grafik kedalaman terhadap waktu di Detail titik ---- */
function tlHydroHTML(sel) {
  const s = TL.sim; if (!s || !sel) return '';
  const c = cellOf(sel.x, sel.y); if (c < 0) return '';
  let ser = TL.hydroCache.get(c); if (!ser) { ser = new Float32Array(s.hours); for (let t = 0; t < s.hours; t++) ser[t] = s.q[t * NCELL + c] * DQ; TL.hydroCache.set(c, ser); }
  const mx = Math.max(0.3, ...ser), Wd = 300, Hd = 96, pb = 16, X = t => t / (s.hours - 1) * Wd, Y = d => Hd - pb - d / mx * (Hd - pb - 6);
  let bands = ''; WCLASS.forEach(wc => { if (wc.min < mx) bands += `<line class="lvl" x1="0" x2="${Wd}" y1="${Y(wc.min)}" y2="${Y(wc.min)}"/><text class="lvt" x="${Wd - 2}" y="${Y(wc.min) - 2}" text-anchor="end">${wc.range.split('–')[0].replace('> ', '')}</text>`; });
  let p = `M0,${Y(0)}`; for (let t = 0; t < s.hours; t++) p += `L${X(t)},${Y(ser[t])}`; p += `L${Wd},${Y(0)}Z`;
  const wet = Array.from(ser).findIndex(v => v >= 0.02), pk = ser.reduce((b, v, i) => v > ser[b] ? i : b, 0), dry = wet >= 0 ? Array.from(ser).findIndex((v, i) => i > pk && v < 0.02) : -1;
  const txt = wet < 0 ? 'Titik ini tidak tergenang selama simulasi.' : `Mulai tergenang ${clockTxt(wet)}. Puncak ${f2(ser[pk])} m (${WCLASS[wclassOf(ser[pk])].label.toLowerCase()}) ${clockTxt(pk)}.${dry > 0 ? ` Kering lagi ${clockTxt(dry)}.` : ' Masih tergenang di akhir simulasi.'}`;
  let days = ''; for (let d = 1; d * 24 < s.hours; d++) days += `<line class="dsep" x1="${X(d * 24)}" x2="${X(d * 24)}" y1="0" y2="${Hd - pb}"/><text x="${X(d * 24 - 12)}" y="${Hd - 4}" text-anchor="middle">${d}</text>`;
  return `<div class="hydro"><div class="lvl-head"><span>Kedalaman air · ${esc(s.label)}</span><b id="hydroNow"></b></div><svg viewBox="0 0 ${Wd} ${Hd}" role="img" aria-label="Kedalaman air terhadap waktu">${bands}${days}<path class="hy" d="${p}"/><rect id="hydroMark" class="now" x="0" y="0" width="2" height="${Hd - pb}"/></svg><p class="cap">${esc(txt)}</p></div>`;
}
function tlHydroMark() {
  const s = TL.sim, m = $('#hydroMark'); if (!s || !m || !state.sel) return;
  m.setAttribute('x', TL.t / (s.hours - 1) * 300); const d = tlDepth(cellOf(state.sel.x, state.sel.y)), k = wclassOf(d);
  $('#hydroNow').textContent = `${clockTxt(TL.t)}: ${d < 0.02 ? 'kering' : f2(d) + ' m · ' + WCLASS[k].label.toLowerCase()}`;
}

/* ---- jawaban: narasi menurut waktu ---- */
function tlStory(sim) {
  const ev = TL.events, at = k => ev.find(e => e.k === k), steps = ev.map(e => `<button type="button" class="item" data-t="${e.t}"><span class="n ev-${e.k}"></span><span><span class="t">${esc(clockTxt(e.t))} · ${esc(e.txt)}</span><br><span class="m">${esc(e.sub)}</span></span></button>`).join('');
  const box = el('div', 'tl-story list', steps || '<p class="note">Tidak ada genangan selama simulasi.</p>');
  box.addEventListener('click', e => { const b = e.target.closest('.item'); if (!b) return; tlPlay(false); tlSeek(+b.dataset.t); });
  const first = at('genangan'), low = at('rendah'), mid = at('sedang'), hi = at('tinggi'), pk = at('puncak');
  const quiet = first ? Math.floor(first.t / 24) : null;
  const parts = [];
  if (first) parts.push(`${quiet >= 1 ? `Selama ${quiet} hari pertama belum ada genangan berarti. ` : ''}Genangan pertama muncul ${clockTxt(first.t)} (${dayPart(first.t)})`);
  if (low) parts.push(`banjir rendah ${clockTxt(low.t)}`);
  if (mid) parts.push(`banjir sedang ${clockTxt(mid.t)}`);
  if (hi) parts.push(`banjir tinggi ${clockTxt(hi.t)}`);
  let txt = parts.length ? parts.join(', ') + '.' : 'Tidak ada genangan selama simulasi.';
  if (pk) { const S = sim.stats[pk.t]; txt += ` Puncaknya ${clockTxt(pk.t)} (${dayPart(pk.t)}): ${f1(S.area)} km² tergenang, terdalam ${f1(S.maxD)} m.`; }
  return { box, txt };
}
function tlChartHTML(sim) {
  const N = sim.hours, Wd = 300, Hd = 120, pb = 16, X = t => t / (N - 1) * Wd, mA = Math.max(...sim.stats.map(s => s.area), 0.1);
  let g = `<svg viewBox="0 0 ${Wd} ${Hd}" role="img" aria-label="Perkembangan genangan per jam">`;
  for (let d = 0; d * 24 < N; d++) g += `<rect class="night" x="${X(d * 24)}" y="0" width="${X(6)}" height="${Hd - pb}"/><rect class="night" x="${X(d * 24 + 18.5)}" y="0" width="${X(5.5)}" height="${Hd - pb}"/><text x="${X(d * 24 + 12)}" y="${Hd - 4}" text-anchor="middle">${d + 1}</text>`;
  if (sim.rainH) { const m = Math.max(...sim.rainH, 1); for (let t = 0; t < N; t++) if (sim.rainH[t] > 0.05) g += `<rect class="bar rain" x="${X(t)}" y="0" width="${Math.max(0.6, Wd / N)}" height="${sim.rainH[t] / m * 30}"/>`; }
  // luas per kelas, ditumpuk
  for (let k = WCLASS.length - 1; k >= 0; k--) { let p = `M0,${Hd - pb}`; sim.stats.forEach((s, t) => { const v = s.cls.slice(k).reduce((a, b) => a + b, 0); p += `L${X(t)},${Hd - pb - v / mA * (Hd - pb - 34)}`; }); p += `L${Wd},${Hd - pb}Z`; g += `<path d="${p}" fill="rgba(${WCLASS[k].col.slice(0, 3).join(',')},.85)"/>`; }
  return g + `</svg><p class="cap wx-key">${sim.rainH ? '<span class="k-bar"></span>Hujan per jam ' : ''}Luas per kelas air (maks ${f1(mA)} km²) · angka bawah = hari · pita gelap = malam</p>`;
}

/* ---- skenario hujan: dipanggil dari chat ---- */
async function runRainSim(text) {
  const t = text.toLowerCase(), m = t.match(/(\d+)\s*hari/), days = clamp(m ? +m[1] : 10, 2, 14), area = stormArea(t);
  const t0 = performance.now(), sim = simulateRainHourly(days, area), ms = performance.now() - t0;
  state.proposals = []; state.cands = []; state.layers.genangan = false; state.layers.dampak = false;
  const xs = area.cells.map(c => c.x), ys = area.cells.map(c => c.y);
  flyTo(fit([Math.min(...xs) - 3, Math.min(...ys) - 3, Math.max(...xs) + 3, Math.max(...ys) + 4.5], 0.9), 1100);
  tlLoad(sim, 0); await setWx(true); tlRender(true); tlPlay(true);
  const S = sim.stats, pki = S.reduce((b, s, i) => s.area > S[b].area ? i : b, 0), P = S[pki];
  const maxSlide = S.reduce((b, s) => s.slideHi > b.slideHi ? s : b, S[0]), last = S[S.length - 1];
  const story = tlStory(sim), totalRain = sim.dayR.reduce((a, b) => a + b, 0);
  const lead = `Hujan petir ${days} hari di ${area.label} (total ${f0(totalRain)} mm di pusat badai) tidak langsung menimbulkan banjir: hujan turun terutama sore dan malam, tanah menyerap dulu, lalu makin jenuh. ${story.txt}`;
  const extra = el('div', 'wx-res', `<div class="chart">${tlChartHTML(sim)}</div><p class="cap">Klik kejadian untuk melompat ke waktunya. Pemutar waktu di bawah peta bisa dipercepat x1 sampai x10000.</p>`);
  extra.appendChild(story.box);
  addBot({
    tools: [[`simulasi_hujan_per_jam(hari=${days}, wilayah=${area.label})`, `${f0(ms)} ms`], ['neraca_air + penelusuran_debit + longsor', `${f0(sim.hours)} jam`]],
    lead, say: lead + ' Simulasi sederhana pada data sintetis, bukan prakiraan.',
    tiles: [
      { k: 'Total hujan', v: `${f0(totalRain)} <small>mm</small>`, s: `${days} hari, maks ${f0(sim.peakH)} mm/jam` },
      { k: 'Genangan puncak', v: `${f1(P.area)} <small>km²</small>`, s: clockTxt(pki), cls: 'crit' },
      { k: 'Penduduk terdampak', v: ringkas(P.popA), s: `${ringkas(P.popS)} di air > 50 cm` },
      { k: 'Jalan putus', v: `${f0(P.cut)} <small>ruas</small>`, s: `${f1(P.km)} km saat puncak` },
      { k: 'Rawan longsor tinggi', v: `${f1(maxSlide.slideHi)} <small>km²</small>`, s: `${f0(last.cutSlide)} ruas masih tertutup di akhir` },
      { k: 'Fasilitas tergenang', v: f0(P.facWet[0] + P.facWet[1] + P.facWet[2]), s: `${P.facWet[0]} RS, ${P.facWet[1]} puskesmas, ${P.facWet[2]} sekolah` }
    ],
    extra,
    note: 'Simulasi sederhana per jam pada dunia sintetis: hujan dibagi menurut pola harian (puncak sore dan malam), limpasan menurut zonasi dan kejenuhan tanah, debit ditelusuri dari hulu ke hilir 0,4 jam per km, genangan surut sekitar 5% per jam saat hujan reda. Bukan prakiraan BMKG atau model hidrodinamika.',
    prov: {
      layers: ['dem_sintetis (sel 100 m)', 'zonasi_sintetis → koefisien limpasan dan drainase', 'sungai_sintetis (3 DAS, segmen 1 km)', 'jalan_sintetis', 'fasilitas_sintetis', 'penduduk_grid_sintetis'],
      assum: [`Hujan harian di pusat badai: ${sim.dayR.map(f0).join(', ')} mm, dibagi per jam dengan puncak sekitar pukul 15.30 dan 20.30.`, 'Kelas air: genangan 2–10 cm, banjir rendah 10–30 cm, sedang 30–70 cm, tinggi 70–150 cm, sangat tinggi lebih dari 150 cm.', 'Kapasitas alur dirancang untuk debit puncak hujan 45 mm/hari; luapan menggenangi sel dalam 1,3 km dari sungai yang lebih rendah dari muka luapan, naik 35% dan surut 8% dari selisihnya per jam.', 'Jalan putus bila air lebih dari 30 cm atau lereng rawan longsor tinggi.']
    }
  });
}

/* ---- alat 6: rencana mall di Tanjakan Gombel ----
   Memakai data nyata: relief SRTM 30 m (tile Terrarium AWS, tanpa API key) dan bangunan OpenStreetMap.
   Getaran paku bumi: PPV = PPVref × (7,62 m / jarak)^n (FTA 2018 / Caltrans 2020), jarak diukur ke tepi tapak.
   Kondisi geologi dan sosial berasal dari informasi yang diberikan pengguna; jalur sesar tidak digambar karena tidak ada petanya. */
const GB_SITE = { lon: 110.41902, lat: -7.04126 };
const DEM_URL = 'https://s3.amazonaws.com/elevation-tiles-prod/terrarium/{z}/{x}/{y}.png';
const PILE = {   // PPV acuan pada 7,62 m (25 ft), FTA Transit Noise and Vibration Impact Assessment 2018, tabel 7-4 (rentang atas)
  impact: { label: 'Tiang pancang (palu diesel/hidrolik)', ref: 38.6, rate: 'sekitar 30 sampai 50 pukulan per menit' },
  vibro: { label: 'Tiang getar (vibratory/sonic)', ref: 18.6, rate: 'getaran kontinu selama pemancangan' },
  bored: { label: 'Bored pile atau press-in (hidrolik)', ref: 2.3, rate: 'pengeboran, tanpa tumbukan' }
};
const VIB = [   // ambang PPV (mm/s): kerusakan bangunan (FTA tabel 7-5) dan respons manusia (Caltrans, sumber berulang)
  { mm: 5.1, key: 'retak', label: 'Risiko retak rumah bata/non-teknis', col: '#d7263d' },
  { mm: 2.5, key: 'kuat', label: 'Sangat terasa, mengganggu', col: '#f46036' },
  { mm: 1.0, key: 'jelas', label: 'Terasa jelas', col: '#f7b32b' },
  { mm: 0.25, key: 'samar', label: 'Hampir tidak terasa', col: '#9cc5a1' }
];
const gb = { active: false, method: 'impact', n: 1.1, layers: { relief: true, slope: true, vib: true, flow: true, mall: true }, dem: null, info: null, bld: [], pulse: 0 };
const GB_MALL = { L: 140, Wd: 95, floors: 6, h: 32 };   // asumsi tapak dan massa bangunan
const gbLocal = (lon, lat) => [(lon - GB_SITE.lon) * 111320 * Math.cos(GB_SITE.lat * Math.PI / 180), (lat - GB_SITE.lat) * 110574];
const gbLngLat = (mx, my) => [GB_SITE.lon + mx / (111320 * Math.cos(GB_SITE.lat * Math.PI / 180)), GB_SITE.lat + my / 110574];

// unduh tile DEM z14 di sekitar tapak dan dekode ke grid elevasi (meter)
async function gbLoadDem() {
  if (gb.dem) return gb.dem;
  const z = 14, n = 2 ** z, fx = (GB_SITE.lon + 180) / 360 * n, lr = GB_SITE.lat * Math.PI / 180, fy = (1 - Math.log(Math.tan(lr) + 1 / Math.cos(lr)) / Math.PI) / 2 * n;
  const tx0 = Math.floor(fx) - 1, ty0 = Math.floor(fy) - 1, N = 3, S = 256 * N, cv = mkCanvas(S, S), g = cv.getContext('2d', { willReadFrequently: true });
  await Promise.all([...Array(N * N)].map((_, i) => new Promise((res, rej) => {
    const im = new Image(); im.crossOrigin = 'anonymous';
    im.onload = () => { g.drawImage(im, (i % N) * 256, Math.floor(i / N) * 256); res(); }; im.onerror = rej;
    im.src = DEM_URL.replace('{z}', z).replace('{x}', tx0 + (i % N)).replace('{y}', ty0 + Math.floor(i / N));
  })));
  const px = g.getImageData(0, 0, S, S).data, el = new Float32Array(S * S);
  for (let i = 0; i < S * S; i++) el[i] = px[i * 4] * 256 + px[i * 4 + 1] + px[i * 4 + 2] / 256 - 32768;
  const lonOf = X => (tx0 * 256 + X) / (256 * n) * 360 - 180, latOf = Y => { const m = Math.PI * (1 - 2 * (ty0 * 256 + Y) / (256 * n)); return Math.atan(Math.sinh(m)) * 180 / Math.PI; };
  const res = 40075016.686 * Math.cos(lr) / (256 * n);
  return (gb.dem = { S, el, lonOf, latOf, res, sx: (fx - tx0) * 256, sy: (fy - ty0) * 256 });
}
const demAt = (D, X, Y) => D.el[clamp(Math.round(Y), 0, D.S - 1) * D.S + clamp(Math.round(X), 0, D.S - 1)];
const demSlope = (D, X, Y, k = 3) => { const dx = (demAt(D, X + k, Y) - demAt(D, X - k, Y)) / (2 * k * D.res), dy = (demAt(D, X, Y + k) - demAt(D, X, Y - k)) / (2 * k * D.res); return { pct: Math.hypot(dx, dy) * 100, gx: dx, gy: -dy }; };

function gbAnalyzeTerrain() {
  const D = gb.dem, sx = D.sx, sy = D.sy, R = Math.round(1500 / D.res), site = demSlope(D, sx, sy, 4);
  // arah tapak: sisi panjang sejajar kontur (tegak lurus arah turun)
  const down = Math.hypot(site.gx, site.gy) > 1e-4 ? [-site.gx, -site.gy].map(v => v / Math.hypot(site.gx, site.gy)) : [0, 1];
  const u = [-down[1], down[0]];
  // kelas kemiringan dalam radius 1,5 km
  const w = 2 * R + 1, cv = mkCanvas(w, w), g = cv.getContext('2d'), im = g.createImageData(w, w), a = im.data, hist = [0, 0, 0, 0, 0];
  const SC = [[8, null], [15, null], [25, [244, 162, 89, 110]], [40, [228, 87, 46, 150]], [1e9, [142, 27, 58, 185]]];   // hanya agak curam ke atas agar bangunan tetap terbaca
  let elMin = 1e9, elMax = -1e9;
  for (let y = 0; y < w; y++) for (let x = 0; x < w; x++) {
    const X = sx - R + x, Y = sy - R + y, p = demSlope(D, X, Y).pct, k = SC.findIndex(s => p < s[0]), o = (y * w + x) * 4, e = demAt(D, X, Y);
    if (Math.hypot(x - R, y - R) <= R) { hist[k]++; elMin = Math.min(elMin, e); elMax = Math.max(elMax, e); }
    if (SC[k][1]) { a[o] = SC[k][1][0]; a[o + 1] = SC[k][1][1]; a[o + 2] = SC[k][1][2]; a[o + 3] = SC[k][1][3]; }
  }
  g.putImageData(im, 0, 0);
  const corners = [[sx - R, sy - R], [sx + R + 1, sy - R], [sx + R + 1, sy + R + 1], [sx - R, sy + R + 1]].map(([X, Y]) => [D.lonOf(X), D.latOf(Y)]);
  // jalur limpasan: turun terjal dari tapak (8 arah), lompati cekungan kecil
  // cekungan kecil SRTM dilewati dengan mencari titik lebih rendah sampai radius 15 piksel (± 140 m)
  const path = [], seen = new Set(); let X = sx, Y = sy, walked = 0;
  for (let s = 0; s < 1500 && walked < 4000; s++) {
    path.push([D.lonOf(X), D.latOf(Y)]); seen.add(Y * D.S + X); const e0 = demAt(D, X, Y); let best = null;
    for (let r = 1; r <= 15 && !best; r++) { let be = e0 - 0.05; for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) { if (Math.max(Math.abs(dx), Math.abs(dy)) !== r || seen.has((Y + dy) * D.S + X + dx)) continue; const e = demAt(D, X + dx, Y + dy); if (e < be) { be = e; best = [X + dx, Y + dy]; } } }
    if (!best || best[0] < 3 || best[1] < 3 || best[0] > D.S - 4 || best[1] > D.S - 4) break;
    walked += Math.hypot(best[0] - X, best[1] - Y) * D.res; [X, Y] = best;
  }
  let flowLen = 0; for (let i = 1; i < path.length; i++) { const [a1, b1] = gbLocal(...path[i - 1]), [a2, b2] = gbLocal(...path[i]); flowLen += Math.hypot(a2 - a1, b2 - b1); }
  const end = path[path.length - 1], [ex, ey] = gbLocal(...end), dirs = ['timur', 'timur laut', 'utara', 'barat laut', 'barat', 'barat daya', 'selatan', 'tenggara'];
  // penampang lereng sepanjang arah turun, 1,2 km melewati tapak
  const prof = []; for (let d = -600; d <= 600; d += 15) { const X2 = sx + down[0] * d / D.res, Y2 = sy - down[1] * d / D.res; prof.push([d, demAt(D, X2, Y2)]); }
  const tot = hist.reduce((p, q) => p + q, 0);
  gb.info = { slopePct: site.pct, elev: demAt(D, sx, sy), elMin, elMax, u, down, slopeCv: cv, slopeCorners: corners, slopeShare: hist.map(h => h / tot),
    flow: path, flowLen, flowDrop: demAt(D, sx, sy) - demAt(D, X, Y), flowDir: dirs[((Math.round(Math.atan2(ey, ex) / (Math.PI / 4)) % 8) + 8) % 8], prof };
}

// geometri tapak dan zona getaran (persegi panjang membulat pada jarak r dari tepi tapak)
function gbRing(r, steps = 10) {
  const { u } = gb.info, v = [-u[1], u[0]], hl = GB_MALL.L / 2, hw = GB_MALL.Wd / 2, pts = [];
  const C = [[hl, hw, 0], [-hl, hw, 90], [-hl, -hw, 180], [hl, -hw, 270]];
  for (const [cu, cv2, a0] of C) for (let i = 0; i <= steps; i++) { const a = (a0 + 90 * i / steps) * Math.PI / 180, pu = cu + r * Math.cos(a), pv = cv2 + r * Math.sin(a); pts.push(gbLngLat(pu * u[0] + pv * v[0], pu * u[1] + pv * v[1])); }
  pts.push(pts[0]); return pts;
}
const gbDist = (mx, my) => { const { u } = gb.info, pu = mx * u[0] + my * u[1], pv = -mx * u[1] + my * u[0]; return Math.hypot(Math.max(0, Math.abs(pu) - GB_MALL.L / 2), Math.max(0, Math.abs(pv) - GB_MALL.Wd / 2)); };
const ppvAt = d => PILE[gb.method].ref * Math.pow(7.62 / Math.max(5, d), gb.n);
const ringR = mm => 7.62 * Math.pow(PILE[gb.method].ref / mm, 1 / gb.n);

// bangunan OSM di sekitar tapak: kelas getaran, warna, dan perkiraan penghuni
function gbBuildings() {
  if (!map.getSource('openmaptiles')) return;
  const fs = map.querySourceFeatures('openmaptiles', { sourceLayer: 'building' }), seen = new Set(), out = [], maxR = ringR(VIB[VIB.length - 1].mm) + 30;
  for (const f of fs) {
    const g = f.geometry, polys = g.type === 'Polygon' ? [g.coordinates] : g.type === 'MultiPolygon' ? g.coordinates : [];
    for (const poly of polys) {
      const ring = poly[0]; if (!ring || ring.length < 4) continue;
      let cx = 0, cy = 0, area = 0; const loc = ring.map(p => gbLocal(p[0], p[1]));
      for (let i = 0; i < loc.length - 1; i++) { const [x1, y1] = loc[i], [x2, y2] = loc[i + 1], c = x1 * y2 - x2 * y1; area += c; cx += (x1 + x2) * c; cy += (y1 + y2) * c; }
      if (Math.abs(area) < 1) continue; cx /= 3 * area; cy /= 3 * area; area = Math.abs(area) / 2;
      const key = Math.round(cx) + ',' + Math.round(cy); if (seen.has(key)) continue; seen.add(key);
      const d = loc.reduce((m, [x, y]) => Math.min(m, gbDist(x, y)), gbDist(cx, cy)); if (d > maxR) continue;
      if (Math.abs(cx) < GB_MALL.L / 2 + 5 && gbDist(cx, cy) === 0) continue;   // di dalam tapak (akan dibongkar)
      const sz = Math.sqrt(area), k = (sz + 0.8) / sz;   // sedikit diperbesar agar menutupi bangunan dasar tanpa berkedip
      const infl = loc.map(([x, y]) => gbLngLat(cx + (x - cx) * k, cy + (y - cy) * k));
      out.push({ d, area, h: +f.properties.render_height || 5, geom: infl });
    }
  }
  gb.bld = out; gbPaintBuildings();
}
function gbPaintBuildings() {
  const feats = [], cnt = VIB.map(() => ({ n: 0, pop: 0 }));
  for (const b of gb.bld) {
    const ppv = ppvAt(b.d), k = VIB.findIndex(v => ppv >= v.mm); if (k < 0) continue;
    cnt[k].n++; if (b.area < 300) cnt[k].pop += 4;   // rumah kecil: sekitar 4 penghuni
    feats.push({ type: 'Feature', properties: { col: VIB[k].col, h: b.h + 0.6 }, geometry: { type: 'Polygon', coordinates: [b.geom] } });
  }
  const s = map.getSource('pb-gb-bld'); if (s) s.setData(fc(feats));
  const rings = VIB.map(v => ({ type: 'Feature', properties: { col: v.col, lbl: `${v.label} (≥ ${f1(v.mm)} mm/s) · ${f0(ringR(v.mm))} m` }, geometry: { type: 'LineString', coordinates: gbRing(ringR(v.mm)) } }));
  const rs = map.getSource('pb-gb-ring'); if (rs) rs.setData(fc(rings));
  gb.cnt = cnt; return cnt;
}
function gbDrawStatic() {
  const I = gb.info; if (!I) return;
  const sl = map.getSource('pb-gb-slope'); if (sl) { sl.setCoordinates(I.slopeCorners); const ctx2 = gbSlopeCv.getContext('2d'); gbSlopeCv.width = I.slopeCv.width; gbSlopeCv.height = I.slopeCv.height; ctx2.drawImage(I.slopeCv, 0, 0); pushCanvas('pb-gb-slope'); }
  const fl = map.getSource('pb-gb-flow'); if (fl) fl.setData(fc([{ type: 'Feature', properties: {}, geometry: { type: 'LineString', coordinates: I.flow } }]));
  const ml = map.getSource('pb-gb-mall'); if (ml) ml.setData(fc([{ type: 'Feature', properties: { h: GB_MALL.h }, geometry: { type: 'Polygon', coordinates: [gbRing(0, 1)] } }]));
  gbPaintBuildings();
}
const gbSlopeCv = mkCanvas(4, 4);
function gbSync() {
  if (!overlaysReady) return; const on = gb.active, L = gb.layers;
  [['pb-gb-slope', on && L.slope], ['pb-gb-flow', on && L.flow], ['pb-gb-flow-lbl', on && L.flow], ['pb-gb-ring', on && L.vib], ['pb-gb-ring-lbl', on && L.vib], ['pb-gb-pulse', on && L.vib], ['pb-gb-bld', on && L.vib], ['pb-gb-mall', on && L.mall], ['pb-gb-mall-line', on && L.mall], ['pb-hillshade', on && L.relief]]
    .forEach(([id, v]) => { if (map.getLayer(id)) map.setLayoutProperty(id, 'visibility', v ? 'visible' : 'none'); });
  try { map.setTerrain(on && L.relief && map.getSource('pb-dem') ? { source: 'pb-dem', exaggeration: 1.5 } : null); } catch (err) { /* gaya belum siap */ }
  $('#gbCard').hidden = !on;
}
// gelombang getaran: cincin yang mengembang dari tapak saat zona getaran tampil
function gbPulseLoop(now) {
  if (gb.active && gb.layers.vib && gb.info && now - gb.pulse > 50) {
    gb.pulse = now; const per = gb.method === 'impact' ? 1.4 : gb.method === 'vibro' ? 0.9 : 2.4, k = (now / 1000 % per) / per, r = ringR(1.0) * k;
    const s = map.getSource('pb-gb-pulse'); if (s) s.setData(fc([{ type: 'Feature', properties: { o: 1 - k }, geometry: { type: 'LineString', coordinates: gbRing(r, 6) } }]));
  }
  requestAnimationFrame(gbPulseLoop);
}
requestAnimationFrame(gbPulseLoop);
function gbSetMethod(m) {
  gb.method = m; const cnt = gbPaintBuildings();
  $$('.gb-m button').forEach(b => b.setAttribute('aria-pressed', String(b.dataset.m === m)));
  $$('.gb-vib').forEach(t => { t.innerHTML = gbVibTable(cnt); });
  $('#gbMethod').value = m;
}
function gbVibTable(cnt) {
  return `<table class="kv gbv">${VIB.map((v, k) => `<tr><th><span class="sw" style="background:${v.col}"></span>${v.label}<small>≥ ${f1(v.mm)} mm/s, sampai ${f0(ringR(v.mm))} m dari tepi tapak</small></th><td>${f0(cnt[k].n)} bangunan<small>± ${f0(cnt[k].pop)} jiwa</small></td></tr>`).join('')}</table>`;
}
function gbProfileSvg() {
  const P = gb.info.prof, w = 300, h = 110, pl = 30, pb = 18, mn = Math.min(...P.map(p => p[1])), mx = Math.max(...P.map(p => p[1])), X = d => pl + (d + 600) / 1200 * (w - pl - 6), Y = e => h - pb - (e - mn) / (mx - mn || 1) * (h - pb - 10);
  let p = `M${X(P[0][0])},${h - pb}`; P.forEach(([d, e]) => { p += `L${X(d)},${Y(e)}`; }); p += `L${X(600)},${h - pb}Z`;
  const half = GB_MALL.Wd / 2;
  return `<svg viewBox="0 0 ${w} ${h}" role="img" aria-label="Penampang lereng melewati tapak"><path d="${p}" fill="rgba(196,150,90,.45)" stroke="#d9a35c" stroke-width="1.2"/>
  <rect x="${X(-half)}" y="${Y(gb.info.elev) - 26}" width="${X(half) - X(-half)}" height="26" fill="rgba(155,140,255,.55)" stroke="#9b8cff"/>
  <text x="${pl - 4}" y="${Y(mx) + 4}" text-anchor="end">${f0(mx)} m</text><text x="${pl - 4}" y="${Y(mn)}" text-anchor="end">${f0(mn)} m</text>
  <text x="${X(-600)}" y="${h - 4}">hulu (atas)</text><text x="${X(600)}" y="${h - 4}" text-anchor="end">hilir (bawah)</text><text x="${X(0)}" y="${Y(gb.info.elev) - 30}" text-anchor="middle" class="val">tapak mall</text></svg>`;
}

async function runGombel() {
  const t0 = performance.now();
  try { await gbLoadDem(); } catch (err) { simple('Data elevasi SRTM tidak bisa diunduh, jadi analisis lereng tidak bisa dijalankan. Periksa koneksi internet lalu coba lagi.'); return; }
  gbAnalyzeTerrain(); gb.active = true; tlPlay(false); state.proposals = []; state.cands = [];
  gbSync(); gbDrawStatic();
  const I = gb.info, bearing = Math.atan2(I.down[0], I.down[1]) * 180 / Math.PI;
  map.flyTo({ center: [GB_SITE.lon, GB_SITE.lat], zoom: 15.6, pitch: 62, bearing: bearing + 180, padding: camPadding(), duration: reduceMotion() ? 0 : 2200, essential: true });
  await new Promise(res => { let done = false; const fin = () => { if (!done) { done = true; res(); } }; map.once('idle', () => setTimeout(() => { map.once('idle', fin); map.triggerRepaint(); }, 2300)); setTimeout(fin, 9000); });
  gbBuildings(); const cnt = gb.cnt, ms = performance.now() - t0;
  const runoff = GB_MALL.L * GB_MALL.Wd * (0.9 - 0.3) * 0.1, trips = Math.round(GB_MALL.L * GB_MALL.Wd * GB_MALL.floors * 0.55 * 10.764 / 1000 * 3.4 / 50) * 50;
  const crack = cnt[0], strong = cnt[1], sh = I.slopeShare, steep = (sh[3] + sh[4]) * 100;
  const lead = `Tapak di Tanjakan Gombel berada di ketinggian sekitar ${f0(I.elev)} m dengan kemiringan lereng ${f0(I.slopePct)}% (SRTM 30 m); dalam radius 1,5 km, ${f0(steep)}% lahan tergolong curam (di atas 25%). Pemancangan tiang pancang dengan palu menimbulkan getaran yang berisiko meretakkan rumah bata non-teknis sampai sekitar ${f0(ringR(5.1))} m dari tepi tapak (${f0(crack.n)} bangunan OSM, ± ${f0(crack.pop)} jiwa) dan terasa sangat mengganggu sampai ${f0(ringR(2.5))} m (${f0(strong.n)} bangunan lagi). Di lereng lempung yang bergerak, getaran berulang juga dapat memicu deformasi tanah. Mengganti metode ke bored pile atau press-in membuat getaran di atas 5 mm/s praktis hanya terjadi di dalam tapak, dan getaran yang terasa jelas turun dari ${f0(ringR(1.0))} m menjadi sekitar ${f0(7.62 * Math.pow(PILE.bored.ref / 1.0, 1 / gb.n))} m.`;
  const extra = el('div', 'gb-res');
  extra.innerHTML = `
  <div class="gb-m" role="group" aria-label="Metode pondasi">${Object.entries(PILE).map(([k, p]) => `<button type="button" data-m="${k}" aria-pressed="${k === gb.method}">${p.label}</button>`).join('')}</div>
  <div class="gb-vib">${gbVibTable(cnt)}</div>
  <h3 class="tl-h">Penampang lereng melewati tapak</h3><div class="chart">${gbProfileSvg()}<p class="cap">Arah hulu ke hilir mengikuti arah turun lereng di tapak (SRTM 30 m, dibesarkan untuk keterbacaan). Kotak ungu: massa mall asumsi.</p></div>
  <details class="gb-sec" open><summary>Kondisi tanah dan risiko geologi</summary><ul>
    <li><b>Sesar aktif dan tanah rayapan.</b> Menurut informasi yang Anda berikan, Dinas ESDM Jawa Tengah menyoroti kawasan ini berada di jalur struktur geologi aktif dengan lempung yang labil dan bergerak perlahan (aspal retak/amblas, dinding rumah rusak). Peta ini <i>tidak</i> menggambar jalur sesar karena belum ada datanya; minta peta sesar ESDM sebagai lapisan.</li>
    <li><b>Lereng dan air bawah permukaan.</b> Di tapak kemiringannya ${f0(I.slopePct)}%; selisih elevasi dalam radius 1,5 km ${f0(I.elMax - I.elMin)} m. Pekerjaan cut and fill, beban massif, dan drainase yang kurang baik bisa mempercepat deformasi.</li>
    <li><b>Resapan dan Semarang bawah.</b> Menutup tapak ${f1(GB_MALL.L * GB_MALL.Wd / 10000)} ha dengan atap dan perkerasan menambah limpasan sekitar ${f0(runoff)} m³ pada satu kejadian hujan 100 mm. Jalur garis biru di peta: air dari tapak mengalir ke arah ${I.flowDir} sejauh ${f1(I.flowLen / 1000)} km dan turun ${f0(I.flowDrop)} m.</li>
    <li><b>Pengawasan.</b> Pengembang menyatakan fokus awal pada pematangan lahan dan perkuatan lereng; DLH dan DPRD didesak mengevaluasi aspek geologi-hidrologi.</li></ul></details>
  <details class="gb-sec" open><summary>Getaran paku bumi dan warga sekitar</summary><ul>
    <li>${PILE.impact.label}: ${PILE.impact.rate}. Getaran di rumah terdekat bisa melewati 5 mm/s, ambang umum kerusakan kosmetik (retak plester) pada rumah bata.</li>
    <li>Tanah lempung jenuh meredam getaran lebih lemah; perhitungan memakai eksponen ${f1(gb.n)} (konservatif) sehingga radius lebih besar daripada tanah keras.</li>
    <li>Getaran berulang pada lereng yang sudah merayap dapat memicu longsor kecil dan amblasan; keluhan warga Gombel Lama/Tinjomoyo (retak dinding, lantai amblas) sejalan dengan zona merah dan oranye di peta.</li>
    <li>Dampak lain masa konstruksi: debu, bising, dan lalu lintas alat berat di tanjakan.</li></ul></details>
  <details class="gb-sec"><summary>Dampak sosial dan ekonomi</summary><ul>
    <li><b>Risiko:</b> kerusakan rumah, sengketa kompensasi lahan dan transparansi izin, gentrifikasi (kenaikan harga lahan dan pajak), serta kemacetan. Perkiraan kasar bangkitan lalu lintas mall seluas ini sekitar ${f0(trips)} kendaraan pada jam puncak sore (orde besaran ITE kode 820; wajib dihitung ulang dalam Andalalin).</li>
    <li><b>Manfaat:</b> lapangan kerja, perputaran ekonomi dan MICE di Semarang selatan, peluang pembenahan akses jalan dan fasilitas bila standar keselamatan teruji.</li></ul></details>
  <details class="gb-sec" open><summary>Syarat yang disarankan sebelum izin</summary><ol>
    <li>Kajian geoteknik dan geologi rinci (pemboran, inklinometer, piezometer) dan peta sesar ESDM sebagai lapisan.</li>
    <li>Ganti tiang pancang dengan bored pile atau press-in; bila tetap memancang, batasi PPV 5 mm/s di rumah terdekat dengan pemantauan seismograf.</li>
    <li>Survei kondisi bangunan warga sebelum konstruksi (foto dan retak awal) sebagai dasar ganti rugi yang adil.</li>
    <li>Kolam retensi atau sumur resapan minimal ${f0(runoff)} m³ dan drainase lereng.</li>
    <li>Andalalin untuk tanjakan Gombel, jam kerja terbatas, dan kanal pengaduan warga.</li></ol></details>`;
  extra.querySelector('.gb-m').addEventListener('click', e => { const b = e.target.closest('button'); if (b) gbSetMethod(b.dataset.m); });
  addBot({
    tools: [['dem_srtm(30 m, tile terrarium z14)', `${f0(ms)} ms`], ['lereng + jalur_limpasan + penampang', '1,5 km'], [`getaran_paku_bumi(${PILE[gb.method].label}, n=${f1(gb.n)})`, `${f0(gb.bld.length)} bangunan OSM`]],
    lead, say: lead,
    tiles: [
      { k: 'Kemiringan di tapak', v: `${f0(I.slopePct)}<small>%</small>`, s: `elevasi ± ${f0(I.elev)} m dpl`, cls: I.slopePct > 25 ? 'crit' : '' },
      { k: 'Risiko retak rumah', v: `${f0(crack.n)} <small>bangunan</small>`, s: `sampai ${f0(ringR(5.1))} m dari tepi tapak`, cls: 'crit' },
      { k: 'Getaran sangat terasa', v: `${f0(strong.n)} <small>bangunan</small>`, s: `${f0(ringR(5.1))} sampai ${f0(ringR(2.5))} m` },
      { k: 'Tambahan limpasan', v: `${f0(runoff)} <small>m³</small>`, s: 'per hujan 100 mm' },
      { k: 'Lalu lintas jam puncak', v: `± ${f0(trips)}`, s: 'kendaraan/jam, orde besaran' },
      { k: 'Lereng curam (radius 1,5 km)', v: `${f0(steep)}<small>%</small>`, s: 'kemiringan di atas 25%' }
    ],
    extra,
    note: `Tapak dan massa mall adalah asumsi (${GB_MALL.L} × ${GB_MALL.Wd} m, ${GB_MALL.floors} lantai, tinggi ${GB_MALL.h} m), bukan data proyek. Lereng dan elevasi dari SRTM 30 m; bangunan dari OpenStreetMap (bisa belum lengkap). Getaran memakai rumus empiris FTA/Caltrans; angka nyata harus diukur di lapangan. Kondisi geologi dan sosial bersumber dari informasi yang Anda berikan.`,
    prov: {
      layers: ['SRTM 30 m (AWS Terrain Tiles, Terrarium z14)', 'Bangunan OpenStreetMap (OpenFreeMap)', 'Informasi kondisi tapak dari pengguna (ESDM Jateng, DLH/DPRD, laporan warga)'],
      crs: 'Jarak dihitung pada bidang lokal meter di sekitar tapak (-7,04126; 110,41902).',
      assum: [
        'PPV = PPVacuan × (7,62 m / jarak)^n; PPVacuan pada 7,62 m: tiang pancang 38,6 mm/s, tiang getar 18,6 mm/s, pengeboran 2,3 mm/s (FTA 2018, rentang atas); n = 1,1 untuk lempung jenuh.',
        'Ambang: 5,1 mm/s risiko retak bangunan bata non-teknis (FTA kelas III); 2,5 mm/s sangat terasa; 1,0 mm/s terasa jelas; 0,25 mm/s hampir tidak terasa (Caltrans, sumber berulang).',
        'Jarak diukur dari tepi tapak, karena tiang dipancang di seluruh tapak. Penghuni: 4 jiwa per bangunan di bawah 300 m².',
        'Tambahan limpasan: luas tapak × (0,9 − 0,3) × 100 mm.', 'Lalu lintas: luas lantai sewa 55% dari luas lantai total × 3,4 perjalanan per 1.000 ft² pada jam puncak sore (orde besaran).'
      ]
    }
  });
}
function gbClose() { gb.active = false; gbSync(); }

/* ---- perute pertanyaan ---- */
function parseLevel(t) { const m = t.match(/(\d+(?:[.,]\d+)?)\s*(?:m\b|meter)/); return m ? parseFloat(m[1].replace(',', '.')) : null; }
async function respond(text) {
  const t = ' ' + text.toLowerCase() + ' ';
  const typing = addTyping(); await sleep(520);
  typing.remove();
  if (/(unggah|upload|shapefile|impor|konversi|mysql)/.test(t)) {
    addBot({ lead: 'Unggah satu pintu menerima shapefile beserta atribut dan dokumen pendukung. Saya periksa kelengkapan berkas, sistem koordinat, tipe geometri, dan nama kolom, lalu menampilkan hasil konversi ke JSON dan skema PostGIS. Jendela unggah sudah saya buka.', autoSpeak: false });
    openUpload(); return;
  }
  if (/gombel/.test(t)) { await runGombel(); return; }
  if (/(hujan|petir|badai|cuaca|curah)/.test(t)) { await runRainSim(text); return; }
  if (/streets ?gl/.test(t)) { run3D(); return; }
  if (/(\b3d\b|3 dimensi|tiga dimensi)/.test(t)) { runMap3D(); return; }
  if (/(banjir|genang|rob |mitigasi|muka air|simulasi)/.test(t)) { const lv = parseLevel(t); await runFlood(lv != null ? lv : state.level); return; }
  if (/(jalan baru|buka jalan|membuka jalan|ruas baru|aksesibilitas|akses jalan|jembatan|konektivitas|trase)/.test(t)) { await runAccess(/sekolah/.test(t) ? [2] : /(rumah sakit|\brs\b)/.test(t) ? [0] : /puskesmas/.test(t) ? [1] : [0, 1]); return; }
  if (/(mall|\bmal\b|pusat belanja|ritel|retail|komersial|cocok)/.test(t)) {
    if (/(terbaik|di mana|dimana|rekomendasi|lokasi|cari|usul)/.test(t)) { await runMallRank(); return; }
    if (state.point) { await runMallPoint(state.point); return; }
    state.awaitMall = true; $('#pickBanner').hidden = false; mapEl.classList.add('picking');
    simple('Untuk menilai satu titik, klik lokasinya di peta. Begitu Anda klik, saya langsung menghitung skor mall untuk titik itu. Atau tanyakan "di mana lokasi terbaik untuk mall baru" agar saya memindai seluruh wilayah.');
    return;
  }
  simple('Saya belum mengenali pertanyaan itu. Di prototipe ini saya paham lima topik: simulasi banjir (misalnya "simulasi banjir pada +2 m"), simulasi hujan petir (misalnya "hujan petir 10 hari di kota timur"), usulan jalan baru, kesesuaian lokasi mall, dan tampilan bangunan 3D. Anda juga bisa membuka "Unggah data".');
}
async function ask(text) {
  text = (text || '').trim(); if (!text || state.busy) return;
  state.busy = true; addUser(text); stopSpeak();
  try { await respond(text); } catch (err) { console.error(err); simple('Terjadi kesalahan saat menghitung. Coba lagi, atau ubah pertanyaannya.'); }
  state.busy = false; renderChips();
}
function renderChips() {
  const items = [['Simulasi banjir pada +1,5 m', 'Simulasi banjir pada +1,5 m'], ['Di mana sebaiknya membuka jalan baru?', 'Di mana sebaiknya membuka jalan baru?'], ['Di mana lokasi terbaik untuk mall baru?', 'Di mana lokasi terbaik untuk mall baru?'], [state.point ? 'Nilai titik terpilih untuk mall' : 'Apakah titik ini cocok untuk mall baru?', 'Apakah titik ini cocok untuk mall baru?'], ['Tampilkan bangunan 3D', 'Tampilkan bangunan 3D di wilayah ini'], ['Simulasi hujan petir 10 hari', 'Simulasi hujan petir 10 hari berturut-turut di perbukitan tengah'], ['Bangun Mall di Tanjakan Gombel', 'Bangun mall di Tanjakan Gombel']];
  const box = $('#chips'); box.innerHTML = '';
  items.forEach(([label, q], i) => { const b = el('button', 'chip' + (i === 3 && state.point ? ' hot' : '')); b.type = 'button'; b.textContent = label; b.onclick = () => ask(q); box.appendChild(b); });
}
$('#askForm').addEventListener('submit', e => { e.preventDefault(); const q = $('#q'); const v = q.value; q.value = ''; ask(v); });
$('#voiceBtn').onclick = () => {
  state.voice = !state.voice; const b = $('#voiceBtn'); b.setAttribute('aria-pressed', String(state.voice)); b.textContent = 'Suara: ' + (state.voice ? 'nyala' : 'mati'); if (!state.voice) stopSpeak();
};
if (!('speechSynthesis' in window)) { state.voice = false; const b = $('#voiceBtn'); b.setAttribute('aria-pressed', 'false'); b.textContent = 'Suara tidak tersedia'; b.disabled = true; }
try { speechSynthesis.getVoices(); } catch (e) { /* diabaikan */ }

/* ================= 8. unggah satu pintu ================= */
const dlg = $('#upDlg');
function openUpload() { try { dlg.showModal(); } catch (e) { dlg.setAttribute('open', ''); } }
$('#uploadBtn').onclick = openUpload; $('#upClose').onclick = () => { try { dlg.close(); } catch (e) { dlg.removeAttribute('open'); } };
const SHP_TYPES = { 0: 'Null', 1: 'Titik', 3: 'Garis', 5: 'Poligon', 8: 'Multi-titik', 11: 'Titik Z', 13: 'Garis Z', 15: 'Poligon Z', 18: 'Multi-titik Z', 21: 'Titik M', 23: 'Garis M', 25: 'Poligon M', 28: 'Multi-titik M' };
const PG_TYPES = { 1: 'Point', 3: 'MultiLineString', 5: 'MultiPolygon', 8: 'MultiPoint', 11: 'Point', 13: 'MultiLineString', 15: 'MultiPolygon', 18: 'MultiPoint' };
function readShpHeader(buf) {
  if (buf.byteLength < 100) throw new Error('berkas .shp lebih pendek dari 100 byte');
  const dv = new DataView(buf); if (dv.getInt32(0, false) !== 9994) throw new Error('kode berkas bukan 9994, bukan shapefile');
  return { type: dv.getInt32(32, true), bbox: [dv.getFloat64(36, true), dv.getFloat64(44, true), dv.getFloat64(52, true), dv.getFloat64(60, true)], bytes: dv.getInt32(24, false) * 2 };
}
function readDbf(buf, maxRec = 3) {
  const dv = new DataView(buf), nrec = dv.getUint32(4, true), hlen = dv.getUint16(8, true), rlen = dv.getUint16(10, true), fields = [];
  for (let off = 32; off < hlen - 1 && dv.getUint8(off) !== 0x0D; off += 32) {
    let name = ''; for (let i = 0; i < 11; i++) { const c = dv.getUint8(off + i); if (!c) break; name += String.fromCharCode(c); }
    fields.push({ name, type: String.fromCharCode(dv.getUint8(off + 11)), len: dv.getUint8(off + 16), dec: dv.getUint8(off + 17) });
  }
  const rows = [], dec = new TextDecoder('utf-8');
  for (let r = 0; r < Math.min(nrec, maxRec); r++) {
    let p = hlen + r * rlen + 1; if (p + rlen > buf.byteLength + 1) break; const o = {};
    for (const f of fields) { const raw = dec.decode(new Uint8Array(buf, p, f.len)).replace(/\0/g, '').trim(); p += f.len; o[f.name] = (f.type === 'N' || f.type === 'F') ? (raw === '' ? null : Number(raw)) : raw; }
    rows.push(o);
  }
  return { nrec, fields, rows };
}
async function analyseSet(base, files) {
  const get = ext => files.find(f => f.name.toLowerCase() === (base + '.' + ext).toLowerCase());
  const rows = [], add = (lv, k, msg) => rows.push({ lv, k, msg });
  const shp = get('shp'), shx = get('shx'), dbf = get('dbf'), prj = get('prj'), cpg = get('cpg');
  add(shp ? 'ok' : 'err', 'Berkas .shp', shp ? `${f0(shp.size)} byte` : 'tidak ada; geometri tidak bisa dibaca');
  add(shx ? 'ok' : 'warn', 'Berkas .shx', shx ? 'ada' : 'tidak ada; indeks bisa dibangun ulang tetapi sebaiknya disertakan');
  add(dbf ? 'ok' : 'err', 'Berkas .dbf', dbf ? `${f0(dbf.size)} byte` : 'tidak ada; atribut hilang');
  add(prj ? 'ok' : 'err', 'Berkas .prj', prj ? 'ada' : 'tidak ada; sistem koordinat tidak diketahui, data tidak boleh masuk basis data');
  add(cpg ? 'ok' : 'warn', 'Berkas .cpg', cpg ? 'ada' : 'tidak ada; encoding atribut tidak dinyatakan, dianggap UTF-8');
  let head = null, dbfInfo = null, prjText = '', crsSrc = 'tidak diketahui', isDeg = null;
  if (shp) { try { head = readShpHeader(await shp.arrayBuffer()); } catch (e) { add('err', 'Header .shp', e.message); } }
  if (prj) { prjText = (await prj.text()).trim(); }
  if (head) {
    add(head.type in SHP_TYPES ? 'ok' : 'warn', 'Tipe geometri', SHP_TYPES[head.type] || 'kode ' + head.type);
    const [x0, y0, x1, y1] = head.bbox; isDeg = Math.abs(x0) <= 180 && Math.abs(x1) <= 180 && Math.abs(y0) <= 90 && Math.abs(y1) <= 90;
    const geo = /GEOGCS/i.test(prjText) && !/PROJCS/i.test(prjText), proj = /PROJCS/i.test(prjText), utm = prjText.match(/UTM[_ ]?zone[_ ]?(\d+)([NS])/i);
    if (utm) crsSrc = `UTM zona ${utm[1]}${utm[2].toUpperCase()}`; else if (proj) crsSrc = 'terproyeksi (bukan UTM)'; else if (geo) crsSrc = 'geografis (derajat)';
    add('ok', 'Kotak batas', `x ${f2(x0)} sampai ${f2(x1)}, y ${f2(y0)} sampai ${f2(y1)}`);
    if (prj && isDeg && proj) add('err', 'Konsistensi CRS', 'koordinat tampak derajat tetapi .prj menyatakan terproyeksi');
    else if (prj && !isDeg && geo) add('err', 'Konsistensi CRS', 'koordinat tampak meter tetapi .prj menyatakan derajat');
    else if (prj) add('ok', 'Konsistensi CRS', `kotak batas cocok dengan ${crsSrc}${utm ? '; ditransformasi ke EPSG:4326' : ''}`);
    if (isDeg && (x0 < 95 || x1 > 141 || y0 < -11 || y1 > 6)) add('warn', 'Wilayah', 'di luar Indonesia; periksa urutan x/y atau CRS');
    if (!isDeg && utm) { const z = +utm[1]; if (z < 46 || z > 54) add('warn', 'Zona UTM', `zona ${z} di luar zona Indonesia (46 sampai 54)`); }
  }
  if (dbf) {
    try {
      dbfInfo = readDbf(await dbf.arrayBuffer()); add('ok', 'Atribut', `${f0(dbfInfo.nrec)} rekaman, ${dbfInfo.fields.length} kolom`);
      const SYS = /^shape_(leng|area)$/i, sys = dbfInfo.fields.filter(f => SYS.test(f.name)).map(f => f.name);
      const cut = dbfInfo.fields.filter(f => f.name.length >= 10 && !SYS.test(f.name)).map(f => f.name);
      if (cut.length) add('warn', 'Nama kolom', `${cut.join(', ')} berisi 10 karakter, batas format .dbf; mungkin terpotong`);
      else add('ok', 'Nama kolom', 'tidak ada yang mencapai batas 10 karakter' + (sys.length ? ` (kolom bawaan ArcGIS ${sys.join(', ')} diabaikan; nilainya bisa dihitung ulang dari geometri)` : ''));
    } catch (e) { add('err', 'Atribut', 'header .dbf tidak terbaca: ' + e.message); }
  }
  const errs = rows.filter(r => r.lv === 'err').length, warns = rows.filter(r => r.lv === 'warn').length;
  const status = errs ? `Perlu perbaikan (${errs} galat)` : warns ? `Siap dikonversi (${warns} peringatan)` : 'Siap dikonversi';
  const rep = el('div', 'rep');
  rep.innerHTML = `<div class="rep-head"><b>${esc(base)}</b><span class="status-chip ${errs ? 'no' : warns ? 'cond' : 'ok'}">${status}</span></div>` +
    rows.map(r => `<div class="row ${r.lv}"><span class="tag">${r.lv === 'ok' ? 'lolos' : r.lv === 'warn' ? 'peringatan' : 'galat'}</span><span>${esc(r.k)}</span><span>${esc(r.msg)}</span></div>`).join('');
  if (!errs && head && dbfInfo) {
    const slug = base.toLowerCase().replace(/[^a-z0-9]+/g, '_').replace(/^_|_$/g, '') || 'layer', gt = PG_TYPES[head.type] || 'Geometry';
    const json = { layer: base, crs_sumber: crsSrc, crs_tujuan: 'EPSG:4326', tipe_geometri: SHP_TYPES[head.type], jumlah_fitur: dbfInfo.nrec, skema_atribut: Object.fromEntries(dbfInfo.fields.map(f => [f.name, f.type === 'N' || f.type === 'F' ? 'angka' : 'teks'])), contoh: dbfInfo.rows.map((p, i) => ({ id: i + 1, properties: p })) };
    rep.appendChild(el('h3', null, 'Pratinjau konversi: atribut menjadi JSON'));
    rep.appendChild(el('pre', null, esc(JSON.stringify(json, null, 2))));
    rep.appendChild(el('h3', null, 'Tujuan di PostGIS'));
    rep.appendChild(el('pre', null, esc(`CREATE TABLE layer_${slug} (
  id        bigserial PRIMARY KEY,
  geom      geometry(${gt}, 4326) NOT NULL,
  atribut   jsonb NOT NULL,
  diunggah  timestamptz DEFAULT now()
);
CREATE INDEX ON layer_${slug} USING gist (geom);`)));
  }
  return rep;
}
async function handleFiles(list) {
  const files = Array.from(list), out = $('#upOut'); out.innerHTML = '';
  if (!files.length) return;
  const bases = [...new Set(files.map(f => f.name.replace(/\.[^.]+$/, '')))];
  const skipped = files.filter(f => !/\.(shp|shx|dbf|prj|cpg)$/i.test(f.name));
  if (skipped.length) out.appendChild(el('p', 'note', `Dilewati: ${esc(skipped.map(f => f.name).join(', '))}. Prototipe hanya membaca .shp, .shx, .dbf, .prj, .cpg.`));
  for (const b of bases) { if (files.some(f => f.name.startsWith(b + '.') && /\.(shp|shx|dbf|prj|cpg)$/i.test(f.name))) out.appendChild(await analyseSet(b, files.filter(f => f.name.startsWith(b + '.')))); }
}
$('#fileIn').addEventListener('change', e => handleFiles(e.target.files));
const drop = $('#drop');
['dragenter', 'dragover'].forEach(ev => drop.addEventListener(ev, e => { e.preventDefault(); drop.classList.add('over'); }));
['dragleave', 'drop'].forEach(ev => drop.addEventListener(ev, e => { e.preventDefault(); drop.classList.remove('over'); }));
drop.addEventListener('drop', e => handleFiles(e.dataTransfer.files));
function buildSample() {
  const base = 'halte_contoh', pts = [[436210.5, 9227455.2], [437880.1, 9228012.8], [439402.7, 9226790.4]];
  const shp = new ArrayBuffer(100 + pts.length * 28), s = new DataView(shp);
  s.setInt32(0, 9994, false); s.setInt32(24, shp.byteLength / 2, false); s.setInt32(28, 1000, true); s.setInt32(32, 1, true);
  const xs = pts.map(p => p[0]), ys = pts.map(p => p[1]); [Math.min(...xs), Math.min(...ys), Math.max(...xs), Math.max(...ys)].forEach((v, i) => s.setFloat64(36 + i * 8, v, true));
  const shx = new ArrayBuffer(100 + pts.length * 8), x = new DataView(shx); new Uint8Array(shx).set(new Uint8Array(shp, 0, 100)); x.setInt32(24, shx.byteLength / 2, false);
  pts.forEach((p, i) => { const o = 100 + i * 28; s.setInt32(o, i + 1, false); s.setInt32(o + 4, 10, false); s.setInt32(o + 8, 1, true); s.setFloat64(o + 12, p[0], true); s.setFloat64(o + 20, p[1], true); x.setInt32(100 + i * 8, o / 2, false); x.setInt32(104 + i * 8, 10, false); });
  const F = [['NAMA', 'C', 30, 0], ['JENIS', 'C', 12, 0], ['KAPASITAS', 'N', 6, 0], ['THN_DATA', 'N', 4, 0], ['PENGELOLA_', 'C', 20, 0]], rl = 1 + F.reduce((a, f) => a + f[2], 0), hl = 33 + F.length * 32;
  const rows = [['Halte Simpang Lima', 'Bus', 40, 2024, 'Dishub'], ['Halte Pasar Johar', 'Bus', 30, 2023, 'Dishub'], ['Halte Kali Banteng', 'Bus', 25, 2022, 'Dishub']];
  const dbf = new ArrayBuffer(hl + rows.length * rl + 1), d = new DataView(dbf), u8 = new Uint8Array(dbf);
  d.setUint8(0, 3); d.setUint32(4, rows.length, true); d.setUint16(8, hl, true); d.setUint16(10, rl, true);
  F.forEach((f, i) => { const o = 32 + i * 32; for (let k = 0; k < f[0].length; k++) u8[o + k] = f[0].charCodeAt(k); u8[o + 11] = f[1].charCodeAt(0); u8[o + 16] = f[2]; u8[o + 17] = f[3]; });
  u8[32 + F.length * 32] = 0x0D;
  rows.forEach((r, i) => { let o = hl + i * rl; u8[o++] = 0x20; r.forEach((v, k) => { const str = String(v).padEnd(F[k][2], ' ').slice(0, F[k][2]); const right = F[k][1] === 'N' ? String(v).padStart(F[k][2], ' ') : str; for (let q = 0; q < F[k][2]; q++) u8[o + q] = right.charCodeAt(q); o += F[k][2]; }); });
  const prj = 'PROJCS["WGS_1984_UTM_Zone_49S",GEOGCS["GCS_WGS_1984",DATUM["D_WGS_1984",SPHEROID["WGS_1984",6378137.0,298.257223563]],PRIMEM["Greenwich",0.0],UNIT["Degree",0.0174532925199433]],PROJECTION["Transverse_Mercator"],PARAMETER["False_Easting",500000.0],PARAMETER["False_Northing",10000000.0],PARAMETER["Central_Meridian",111.0],PARAMETER["Scale_Factor",0.9996],PARAMETER["Latitude_Of_Origin",0.0],UNIT["Meter",1.0]]';
  return [new File([shp], base + '.shp'), new File([shx], base + '.shx'), new File([dbf], base + '.dbf'), new File([prj], base + '.prj')];
}
$('#sampleBtn').onclick = () => handleFiles(buildSample());

/* ---- kartu rencana Gombel ---- */
$('#gbClose').onclick = gbClose;
$$('#gbCard input[data-l]').forEach(i => i.addEventListener('change', () => { gb.layers[i.dataset.l] = i.checked; gbSync(); renderLegend(); }));
$('#gbMethod').addEventListener('change', e => { gbSetMethod(e.target.value); renderLegend(); });

/* ---- panel cuaca ---- */
$('#wxOn').addEventListener('change', e => setWx(e.target.checked));
$('#tlPlay').onclick = () => tlPlay(!TL.playing);
$('#tlClose').onclick = tlClose;
$('#tlRange').addEventListener('input', e => { tlPlay(false); tlSeek(+e.target.value); });
$$('#tlSpeed button').forEach(b => { b.onclick = () => { TL.speed = +b.dataset.s; $$('#tlSpeed button').forEach(x => x.setAttribute('aria-pressed', String(x === b))); TL.lastReal = performance.now(); if (TL.sim) tlRender(false); }; });
document.addEventListener('keydown', e => { if (!TL.sim || e.target.closest('input, textarea, [contenteditable]')) return; if (e.code === 'Space') { e.preventDefault(); tlPlay(!TL.playing); } });
$('#wxRun').onclick = () => ask('Simulasi hujan petir 10 hari berturut-turut di perbukitan tengah');
[['wxRain', 'rain'], ['wxCloud', 'clouds'], ['wxBolt', 'bolts']].forEach(([id, k]) => $('#' + id).addEventListener('change', e => { wx[k] = e.target.checked; map.triggerRepaint(); }));

/* ================= 9. mulai ================= */
$('#pTotal').textContent = f0(E);
document.body.classList.toggle('base-light', !state.dark);
{ const b = $('#themeBtn'); b.textContent = state.dark ? 'Gelap' : 'Terang'; b.setAttribute('aria-pressed', String(state.dark)); }
renderChips(); syncLevelUI(); syncRows(); renderDetail(null); setZoomClass(); setViewUI();
flyTo(fit([0, 0, W, H], 0.92), 0);
setBase('osm');
addBot({
  lead: `Tanyakan sesuatu tentang wilayah contoh ini: genangan banjir, usulan jalan baru, atau lokasi mall. Peta akan menampilkan hasilnya dan saya membacakan penjelasannya.`,
  note: `Seluruh data analisis di sini sintetis (${f0(E)} ruas jalan, ${FAC.length} fasilitas, ${ringkas(totalPop)} penduduk buatan) dan tidak selaras dengan jalan atau garis pantai OpenStreetMap. Prototipe ini memperlihatkan alurnya, bukan hasil analisis untuk wilayah nyata.`,
  autoSpeak: false, quiet: true
});
window.PetaBerbicara = { map, wx, TL, gb, runGombel, gbSetMethod, setWx, simulateRainHourly, simulateRob, tlLoad, tlSeek, tlPlay, setLayer, selectPoint, floodLevelGrid, floodFor, buildTerrain, floodCanvas, state, view, stats, E, NN, totalPop, landArea, floodStats, computeAccess, evalSite, ask, flyTo, draw, handleFiles, buildSample };
requestDraw();
})();
