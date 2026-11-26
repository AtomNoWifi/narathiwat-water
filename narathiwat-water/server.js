"use strict";
/*
 * เซิร์ฟเวอร์ระดับน้ำ นราธิวาส (ทุกสถานีในจังหวัด)
 *  - ดึงข้อมูลจาก ThaiWater ตามรอบเวลา (ค่าเริ่มต้นทุก 60 นาที) เก็บเฉพาะสถานีในจังหวัดนราธิวาส
 *  - เก็บประวัติลงไฟล์ในโฟลเดอร์ data/
 *  - ให้บริการหน้าเว็บ (public/) /api/data (ข้อมูลสถานี) และ /api/boundary (เส้นขอบเขตจังหวัด)
 * ใช้เฉพาะโมดูลที่มากับ Node.js (14 ขึ้นไป) ไม่ต้อง npm install
 */
const http = require("http");
const https = require("https");
const fs = require("fs");
const path = require("path");

const ROOT = __dirname;
const CONFIG_FILE = path.resolve(ROOT, process.env.CONFIG_FILE || "config.json");
const USER_CFG = JSON.parse(fs.readFileSync(CONFIG_FILE, "utf8"));
const CFG = Object.assign({
  port: 8080, pollMinutes: 60, keepDays: 90, dataDir: "data",
  upstream: "https://api-v3.thaiwater.net/api/v1/thaiwater30/public/waterlevel_load",
  alwaysInclude: [], names: {},
  boundaryUrl: "https://raw.githubusercontent.com/chingchai/OpenGISData-Thailand/master/provinces.geojson",
  capacityBins: [10, 30, 50, 70, 100],            // เกณฑ์ % ความจุลำน้ำ (เว็บ ThaiWater ใช้ 10/30/70/100 เราแบ่ง "ปกติ" เป็น 2 สีที่ 50)
  situationMap: { "1": 0, "2": 1, "3": 2, "4": 4, "5": 5 },   // ระดับสถานการณ์ -> ลำดับสี (ยังไม่ยืนยันกับเอกสาร ใช้เมื่อคำนวณ % ไม่ได้)
  fieldHints: {},                                 // ระบุ regex ชื่อฟิลด์เอง: bank, bed, diff, pct, sit
  bankTable: []                                   // ตารางระดับตลิ่ง (ม.รทก.) ที่กำหนดเอง: [{name, river, location, bank, code?}] ใช้แทนค่าตลิ่งจาก API
}, USER_CFG);
CFG.province = Object.assign({ name: "นราธิวาส", nameEn: "Narathiwat", code: "96", bbox: [5.55, 6.6, 101.15, 102.2] }, USER_CFG.province);
CFG.boundaryProps = Object.assign({ code: "pro_code", name: "pro_th", nameEn: "pro_en" }, USER_CFG.boundaryProps);

const PORT = Number(process.env.PORT || CFG.port);
const DATA_DIR = path.resolve(ROOT, process.env.DATA_DIR || CFG.dataDir);
const PUBLIC_DIR = path.join(ROOT, "public");
const READINGS_FILE = path.join(DATA_DIR, "readings.jsonl");
const STATIONS_FILE = path.join(DATA_DIR, "stations.json");
const BOUNDARY_FILE = path.join(DATA_DIR, "boundary.geojson");
const H = 3600000;
const UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120 Safari/537.36";

fs.mkdirSync(DATA_DIR, { recursive: true });
const log = (...a) => console.log(new Date().toISOString(), ...a);

/* ===== สถานะในหน่วยความจำ ===== */
const hist = new Map();                 // key -> [{t, v}] เรียงตามเวลา
const seen = new Set();                 // "key|t" กันบันทึกซ้ำ
let meta = {};                          // key -> {code, name, amphoe, lat, lng, bank, seen}
let boundary = null;                    // MultiPolygon coordinates (ลดจุดแล้ว)
let lastBoundaryTry = 0;
const status = { lastTry: 0, lastOk: 0, error: null, missing: [], total: 0, detect: {}, boundaryError: null };

/* ===== อ่านฟิลด์แบบยืดหยุ่น (ยังไม่เห็นโครงสร้างจริงของ API จึงค้นตามชื่อคีย์) ===== */
const isNum = v => v !== null && v !== "" && v !== undefined && typeof v !== "object" && isFinite(parseFloat(v));
const toNum = v => (isNum(v) ? parseFloat(v) : NaN);
function deepFind(o, test, depth = 0) {
  if (!o || typeof o !== "object" || depth > 5) return undefined;
  for (const k of Object.keys(o)) if (test(k, o[k])) return o[k];
  for (const k of Object.keys(o)) {
    const v = o[k];
    if (v && typeof v === "object") { const r = deepFind(v, test, depth + 1); if (r !== undefined) return r; }
  }
  return undefined;
}
function collectNums(o, re, out = [], depth = 0) {
  if (!o || typeof o !== "object" || depth > 5) return out;
  for (const k of Object.keys(o)) {
    const v = o[k];
    if (re.test(k) && isNum(v)) out.push(parseFloat(v));
    else if (v && typeof v === "object") collectNums(v, re, out, depth + 1);
  }
  return out;
}
function collectNumsIf(o, inc, exc, out = [], depth = 0) {
  if (!o || typeof o !== "object" || depth > 5) return out;
  for (const k of Object.keys(o)) {
    const v = o[k];
    if (inc.test(k) && !exc.test(k) && isNum(v)) out.push(parseFloat(v));
    else if (v && typeof v === "object") collectNumsIf(v, inc, exc, out, depth + 1);
  }
  return out;
}
function findRows(j) {
  let best = null;
  (function walk(x, d) {
    if (d > 5 || !x || typeof x !== "object") return;
    if (Array.isArray(x) && x.length && typeof x[0] === "object" && (!best || x.length > best.length)) best = x;
    Object.values(x).forEach(v => walk(v, d + 1));
  })(j, 0);
  return best || [];
}
function collectStrings(o, out = [], depth = 0) {
  if (depth > 5 || o === null || o === undefined) return out;
  if (typeof o === "string") { const t = o.trim(); if (t && t.length <= 64) out.push(t.toUpperCase()); }
  else if (typeof o === "object") Object.values(o).forEach(v => collectStrings(v, out, depth + 1));
  return out;
}
function matchCode(row, code) {   // ตรงทั้งรหัส: X.119 ไม่ตรงกับ X.119A
  const c = code.toUpperCase().replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const re = new RegExp("(^|[^A-Z0-9.])" + c + "($|[^A-Z0-9])");
  return row._text.some(t => re.test(t));
}
const names = v => (v && typeof v === "object" ? [v.th, v.en] : [v]).filter(x => typeof x === "string" && x.trim()).map(x => x.trim());
const hint = (name, def) => (CFG.fieldHints && CFG.fieldHints[name] ? new RegExp(CFG.fieldHints[name], "i") : def);
const NOT_BANK = /diff|below|under|remain|percent|pct|ratio|status|flag|situation|name|text|desc|date|time/i;
const NOT_BED = /bank|diff|percent|pct|ratio|status|flag|name|text|desc|date|time/i;
const FIELD = () => ({
  bank: hint("bank", /bank/i),
  bed: hint("bed", /ground|bed|zero|thalweg|bottom/i),
  diff: hint("diff", /(diff|below|under|freeboard|remain).*bank|bank.*(diff|below|under|remain)/i),
  pct: hint("pct", /(capacity|channel|stream|storage|bank|wl).*(percent|pct)|(percent|pct).*(capacity|channel|stream|storage|bank|wl)/i),
  sit: hint("sit", /situation_?level/i)
});
function normalize(r) {
  const F = FIELD();
  const pick = re => deepFind(r, (k, v) => re.test(k) && (typeof v === "string" || typeof v === "number") && String(v).trim() && String(v).length <= 40);
  const code = String(pick(/old.?code/i) ?? pick(/station.*code$/i) ?? pick(/^(tele_)?station_?id$/i) ?? pick(/^code$/i) ?? "").trim();
  const banks = collectNumsIf(r, F.bank, NOT_BANK);                    // ระดับตลิ่ง (ไม่รวมฟิลด์ผลต่าง/เปอร์เซ็นต์ที่ชื่อมีคำว่า bank)
  const firstNum = re => { const a = collectNumsIf(r, re, /^$/); return a.length ? a[0] : NaN; };
  const level = toNum(deepFind(r, (k, v) => /^waterlevel_msl$/i.test(k) && isNum(v)) ??
                      deepFind(r, (k, v) => /waterlevel/i.test(k) && !/bank|ground|max|min|situation/i.test(k) && isNum(v)));
  let bank = banks.length ? Math.min(...banks) : NaN;                  // ตลิ่งซ้าย/ขวา: ใช้ค่าต่ำสุด เพราะน้ำล้นจากฝั่งต่ำก่อน
  const diff = firstNum(F.diff);                                       // "ต่ำกว่าตลิ่ง (ม.)" ที่ ThaiWater คำนวณมาให้ (ถ้ามี)
  if (!isFinite(bank) && isFinite(diff) && isFinite(level)) bank = level + diff;
  return {
    code,
    name: names(deepFind(r, (k, v) => /station.*name|^name$/i.test(k) && v))[0] || "",
    amphoe: names(deepFind(r, (k, v) => /amphoe_name/i.test(k) && v))[0] || "",
    provNames: names(deepFind(r, (k, v) => /province_name/i.test(k) && v)),
    lat: toNum(deepFind(r, (k, v) => /^(.*_)?lat(itude)?$/i.test(k) && isNum(v))),
    lng: toNum(deepFind(r, (k, v) => /^(.*_)?(lon|lng|long|longitude)$/i.test(k) && isNum(v))),
    level, diff, bank,
    bed: (() => { const a = collectNumsIf(r, F.bed, NOT_BED); return a.length ? a[0] : NaN; })(),   // ระดับท้องน้ำ/ศูนย์เสา
    pct: firstNum(F.pct),                                                                              // % ความจุลำน้ำ (ถ้ามีมาให้)
    sit: firstNum(F.sit),                                                                              // ระดับสถานการณ์ 1-5 (ถ้ามี)
    _raw: r,
    time: deepFind(r, (k, v) => /(datetime|_time|time)$/i.test(k) && typeof v === "string") ?? "",
    _text: collectStrings(r)
  };
}
// เวลาที่ไม่ระบุเขตเวลา ถือเป็นเวลาไทย (UTC+7) ไม่ว่าเซิร์ฟเวอร์จะตั้งเขตเวลาใด
function parseTimeTH(s) {
  if (typeof s !== "string") return NaN;
  let x = s.trim().replace(" ", "T").replace(/T(\d):/, "T0$1:");
  if (!/(Z|[+-]\d\d:?\d\d)$/.test(x)) x += "+07:00";
  return Date.parse(x);
}
function autoKey(o) {   // รหัสสำรองเมื่อหาฟิลด์รหัสสถานีไม่เจอ
  let h = 0; const s = o.name + "|" + o.lat + "|" + o.lng;
  for (let i = 0; i < s.length; i++) h = (h * 31 + s.charCodeAt(i)) | 0;
  return "S" + (h >>> 0).toString(36);
}

/* ===== ขอบเขตจังหวัด ===== */
function polysFromGeoJSON(j) {
  const polys = [];
  const add = g => {
    if (!g) return;
    if (g.type === "Polygon") polys.push(g.coordinates);
    else if (g.type === "MultiPolygon") polys.push(...g.coordinates);
    else if (g.type === "GeometryCollection") (g.geometries || []).forEach(add);
  };
  if (j.type === "FeatureCollection") (j.features || []).forEach(f => add(f.geometry));
  else if (j.type === "Feature") add(j.geometry);
  else add(j);
  return polys;
}
function extractProvince(j) {
  const P = CFG.province, B = CFG.boundaryProps;
  const feats = j.type === "FeatureCollection" ? j.features || [] : j.type === "Feature" ? [j] : [];
  const picked = feats.filter(f => {
    const p = f.properties || {};
    return String(p[B.code] ?? "") === String(P.code) || String(p[B.name] ?? "").includes(P.name) ||
           String(p[B.nameEn] ?? "").toLowerCase().includes(P.nameEn.toLowerCase());
  });
  if (picked.length > 8) log("คำเตือน: พบ", picked.length, "พื้นที่ที่ตรงกับจังหวัด ไฟล์ขอบเขตอาจเป็นระดับอำเภอ/ตำบล เส้นขอบภายในอาจถูกวาดด้วย ควรใช้ไฟล์ระดับจังหวัด");
  return picked.flatMap(f => polysFromGeoJSON({ type: "Feature", geometry: f.geometry }));
}
function dp(points, tol) {   // Douglas-Peucker แบบไม่ใช้ recursion
  const n = points.length;
  if (n <= 4) return points;
  const keep = new Uint8Array(n); keep[0] = keep[n - 1] = 1;
  const stack = [[0, n - 1]], t2 = tol * tol;
  while (stack.length) {
    const [a, b] = stack.pop();
    const [x1, y1] = points[a], [x2, y2] = points[b];
    const dx = x2 - x1, dy = y2 - y1, len2 = dx * dx + dy * dy;
    let max = -1, idx = -1;
    for (let i = a + 1; i < b; i++) {
      const [x, y] = points[i];
      let d2;
      if (len2 === 0) d2 = (x - x1) ** 2 + (y - y1) ** 2;
      else {
        const t = Math.max(0, Math.min(1, ((x - x1) * dx + (y - y1) * dy) / len2));
        d2 = (x - (x1 + t * dx)) ** 2 + (y - (y1 + t * dy)) ** 2;
      }
      if (d2 > max) { max = d2; idx = i; }
    }
    if (max > t2) { keep[idx] = 1; stack.push([a, idx], [idx, b]); }
  }
  const out = points.filter((_, i) => keep[i]);
  return out.length >= 4 ? out : points;
}
const simplifyPolys = polys => polys.map(poly => poly.map(ring => dp(ring, 0.0006).map(([x, y]) => [Math.round(x * 1e5) / 1e5, Math.round(y * 1e5) / 1e5])));
function inRing(x, y, ring) {
  let c = false;
  for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
    const [xi, yi] = ring[i], [xj, yj] = ring[j];
    if ((yi > y) !== (yj > y) && x < ((xj - xi) * (y - yi)) / (yj - yi) + xi) c = !c;
  }
  return c;
}
const inBoundary = (x, y) => !!boundary && boundary.some(poly => inRing(x, y, poly[0]) && !poly.slice(1).some(h => inRing(x, y, h)));
const inBox = (lat, lng) => { const b = CFG.province.bbox; return lat >= b[0] && lat <= b[1] && lng >= b[2] && lng <= b[3]; };

async function ensureBoundary() {
  lastBoundaryTry = Date.now();
  try {
    if (fs.existsSync(BOUNDARY_FILE)) {   // ไฟล์ที่เคยโหลดไว้ หรือไฟล์ที่ผู้ดูแลวางเอง
      const polys = polysFromGeoJSON(JSON.parse(fs.readFileSync(BOUNDARY_FILE, "utf8")));
      if (polys.length) { boundary = polys; status.boundaryError = null; log("ใช้ขอบเขตจังหวัดจากไฟล์", BOUNDARY_FILE, "(" + polys.length + " พื้นที่)"); return; }
    }
    if (!CFG.boundaryUrl) throw new Error("ไม่ได้ตั้ง boundaryUrl และไม่มีไฟล์ data/boundary.geojson");
    log("กำลังโหลดขอบเขตจังหวัดจาก", CFG.boundaryUrl, "(ไฟล์อาจใหญ่ โหลดครั้งเดียว)");
    const polys = extractProvince(await getJSON(CFG.boundaryUrl, { timeout: 120000, maxBytes: 250e6, thaiwater: false }));
    if (!polys.length) throw new Error("ไม่พบพื้นที่ของจังหวัด " + CFG.province.name + " ในไฟล์ขอบเขต (ตรวจ boundaryProps ใน config.json)");
    const s = simplifyPolys(polys);
    const x0 = s[0][0][0][0];
    if (!(x0 > 90 && x0 < 112)) throw new Error("พิกัดในไฟล์ขอบเขตไม่ใช่ลองจิจูด/ละติจูด (WGS84)");
    boundary = s; status.boundaryError = null;
    fs.writeFileSync(BOUNDARY_FILE, JSON.stringify({ type: "Feature", properties: { name: CFG.province.name }, geometry: { type: "MultiPolygon", coordinates: s } }));
    log("บันทึกขอบเขตจังหวัดแล้ว:", s.reduce((n, p) => n + p.reduce((m, r) => m + r.length, 0), 0), "จุด");
  } catch (e) {
    status.boundaryError = e.message;
    log("โหลดขอบเขตจังหวัดไม่สำเร็จ:", e.message);
  }
}

/* ===== เก็บข้อมูลลงไฟล์ ===== */
function loadData() {
  const cutoff = Date.now() - CFG.keepDays * 24 * H;
  let lines = [];
  try { lines = fs.readFileSync(READINGS_FILE, "utf8").split("\n"); } catch (e) { /* ยังไม่มีไฟล์ */ }
  const keep = [];
  for (const ln of lines) {
    if (!ln.trim()) continue;
    try {
      const r = JSON.parse(ln);
      if (!(r.t >= cutoff)) continue;
      keep.push(ln);
      const k = r.code + "|" + r.t;
      if (!seen.has(k)) { seen.add(k); if (!hist.has(r.code)) hist.set(r.code, []); hist.get(r.code).push({ t: r.t, v: r.v }); }
    } catch (e) { /* ข้ามบรรทัดเสีย */ }
  }
  hist.forEach(a => a.sort((x, y) => x.t - y.t));
  fs.writeFileSync(READINGS_FILE, keep.length ? keep.join("\n") + "\n" : "");
  try { meta = JSON.parse(fs.readFileSync(STATIONS_FILE, "utf8")); } catch (e) { meta = {}; }
}

/* ===== ดึงข้อมูลจาก ThaiWater ===== */
function getJSON(url, { timeout = 20000, maxBytes = 30e6, thaiwater = true, redirects = 3 } = {}) {
  return new Promise((resolve, reject) => {
    const lib = url.startsWith("https:") ? https : http;
    const headers = { "User-Agent": UA, "Accept": "application/json" };
    if (thaiwater) headers.Referer = "https://www.thaiwater.net/";
    const req = lib.get(url, { timeout, headers }, res => {
      if ([301, 302, 303, 307, 308].includes(res.statusCode) && res.headers.location && redirects > 0) {
        res.resume();
        return resolve(getJSON(new URL(res.headers.location, url).href, { timeout, maxBytes, thaiwater, redirects: redirects - 1 }));
      }
      const chunks = []; let size = 0;
      res.on("data", c => { size += c.length; if (size > maxBytes) req.destroy(new Error("ข้อมูลใหญ่เกินกำหนด")); else chunks.push(c); });
      res.on("end", () => {
        const body = Buffer.concat(chunks).toString("utf8");
        if (res.statusCode !== 200) return reject(new Error("HTTP " + res.statusCode + " " + body.slice(0, 120)));
        try { resolve(JSON.parse(body)); } catch (e) { reject(new Error("ตอบกลับไม่ใช่ JSON: " + body.slice(0, 80))); }
      });
    });
    req.on("timeout", () => req.destroy(new Error("หมดเวลารอการตอบกลับ")));
    req.on("error", reject);
  });
}

function flatten(o, prefix = "", out = [], depth = 0) {
  if (depth > 5 || out.length > 120) return out;
  if (Array.isArray(o)) o.slice(0, 3).forEach((v, i) => flatten(v, prefix + "[" + i + "]", out, depth + 1));
  else if (o && typeof o === "object") Object.keys(o).forEach(k => flatten(o[k], prefix ? prefix + "." + k : k, out, depth + 1));
  else out.push(prefix + " = " + String(o).slice(0, 40));
  return out;
}
function logSample(s) {
  if (!s) return;
  log("ตัวอย่างฟิลด์ข้อมูลของสถานี " + s.key + " (ไว้ตรวจว่าระบบอ่านถูกฟิลด์หรือไม่):\n  " + flatten(s.raw).join("\n  "));
  log("ระบบอ่านได้:", JSON.stringify(s.parsed));
}
// จับคู่สถานีกับตารางระดับตลิ่ง (bankTable ใน config.json) ด้วยรหัส หรือชื่อ (ตัดคำว่า "สถานี" และช่องว่างก่อนเทียบ)
const normName = s => String(s || "").replace(/^\s*สถานี/, "").replace(/[\s()（）]/g, "").toLowerCase();
function findBankRow(key, o) {
  const T = CFG.bankTable || [];
  const ids = [key, o.code].filter(Boolean).map(x => String(x).toUpperCase());
  const byCode = T.find(r => r.code && ids.includes(String(r.code).toUpperCase()));
  if (byCode) return byCode;
  const names = [CFG.names[key], o.name].filter(Boolean).map(normName).filter(Boolean);
  const exact = T.find(r => names.includes(normName(r.name)));
  if (exact) return exact;
  return T.find(r => { const t = normName(r.name); return names.some(n => n.length >= 5 && t.length >= 5 && (n.includes(t) || t.includes(n))); }) || null;
}
function provinceOf(o) {   // คืนวิธีที่ใช้ตัดสินว่าอยู่ในจังหวัด หรือ null
  const P = CFG.province;
  if (o.provNames.length) {
    return o.provNames.some(n => n.includes(P.name) || n.toLowerCase().includes(P.nameEn.toLowerCase())) ? "byName" : null;
  }
  if (isFinite(o.lat) && isFinite(o.lng)) {
    if (boundary) return inBoundary(o.lng, o.lat) ? "byBoundary" : null;
    return inBox(o.lat, o.lng) ? "byBBox" : null;
  }
  return null;
}

async function poll() {
  status.lastTry = Date.now();
  try {
    const rows = findRows(await getJSON(CFG.upstream)).map(normalize);
    if (!rows.length) throw new Error("ไม่พบรายการสถานีในข้อมูลที่ได้ (รูปแบบข้อมูลอาจเปลี่ยน)");
    const chosen = new Map(), detect = { byName: 0, byBoundary: 0, byBBox: 0, pinned: 0 };
    for (const o of rows) {
      const pinned = CFG.alwaysInclude.find(c => matchCode(o, c));
      const how = pinned ? "pinned" : provinceOf(o);
      if (!how) continue;
      const key = pinned || o.code || autoKey(o);
      if (chosen.has(key)) continue;
      chosen.set(key, o); detect[how]++;
    }
    if (!chosen.size) throw new Error("ไม่พบสถานีของจังหวัด" + CFG.province.name + " ในข้อมูล " + rows.length + " แถว (ตรวจชื่อจังหวัด/พิกัดในข้อมูลดิบ)");

    const lines = [], touched = new Set(), now = Date.now(), matchedRows = new Set();
    for (const [key, o] of chosen) {
      const prev = meta[key] || {};
      const tb = findBankRow(key, o);
      if (tb) matchedRows.add(tb);
      meta[key] = {
        code: o.code || key, name: CFG.names[key] || (tb ? tb.name.replace(/^\s*สถานี\s*/, "") : o.name) || prev.name || key, amphoe: o.amphoe || prev.amphoe || "",
        river: tb ? tb.river || "" : prev.river || "", location: tb ? tb.location || "" : prev.location || "",
        lat: isFinite(o.lat) ? o.lat : prev.lat ?? null, lng: isFinite(o.lng) ? o.lng : prev.lng ?? null,
        bank: tb && isFinite(tb.bank) ? tb.bank : (isFinite(o.bank) ? o.bank : prev.bank ?? null),
        bankBy: tb && isFinite(tb.bank) ? "table" : (isFinite(o.bank) ? "api" : prev.bankBy || null), bed: isFinite(o.bed) ? o.bed : prev.bed ?? null,
        diff: isFinite(o.diff) ? o.diff : null, pct: isFinite(o.pct) ? o.pct : null, sit: isFinite(o.sit) ? o.sit : null, seen: now
      };
      if (!isFinite(o.level)) continue;
      let t = parseTimeTH(o.time);
      if (!isFinite(t)) t = now;
      const k = key + "|" + t;
      if (seen.has(k)) continue;
      seen.add(k);
      if (!hist.has(key)) hist.set(key, []);
      hist.get(key).push({ t, v: o.level }); touched.add(key);
      lines.push(JSON.stringify({ code: key, t, v: o.level, time: o.time, fetchedAt: now }));
    }
    touched.forEach(k => hist.get(k).sort((x, y) => x.t - y.t));
    if (lines.length) fs.appendFileSync(READINGS_FILE, lines.join("\n") + "\n");
    fs.writeFileSync(STATIONS_FILE, JSON.stringify(meta));
    const have = f => [...chosen.values()].filter(o => isFinite(o[f])).length;
    const T = CFG.bankTable || [];
    status.bankTable = { rows: T.length, matched: matchedRows.size, unmatched: T.filter(r => !matchedRows.has(r)).map(r => r.name) };
    if (T.length) log("ตารางระดับตลิ่ง: จับคู่กับสถานีได้", matchedRows.size, "จาก", T.length, "แถว" +
        (status.bankTable.unmatched.length ? " | ยังไม่พบ: " + status.bankTable.unmatched.join(", ") + " (ชื่อในข้อมูลอาจต่างออกไป หรือสถานีไม่ถูกจัดว่าอยู่ในจังหวัด)" : ""));
    status.fields = { level: have("level"), bank: have("bank"), bed: have("bed"), diff: have("diff"), pct: have("pct"), sit: have("sit") };
    status.samples = [...chosen.entries()].slice(0, 3).map(([k, o]) => ({ key: k, raw: o._raw,
      parsed: { level: o.level, bank: o.bank, bed: o.bed, diff: o.diff, pct: o.pct, sit: o.sit, time: o.time } }));
    if (!status.sampleLogged) { status.sampleLogged = true; logSample(status.samples[0]); }
    if (!status.fields.pct && !status.fields.sit && !status.fields.bed)
      log("คำเตือน: ไม่พบฟิลด์ % ความจุ / ท้องน้ำ / ระดับสถานการณ์ในข้อมูล สถานีจะเป็นสีเทา (ยกเว้นน้ำถึงตลิ่ง) ดูตัวอย่างฟิลด์ด้านบน แล้วระบุชื่อฟิลด์ใน fieldHints ของ config.json");
    status.lastOk = now; status.error = null; status.total = rows.length; status.detect = detect;
    status.missing = CFG.alwaysInclude.filter(c => !chosen.has(c));
    log("ดึงข้อมูลสำเร็จ: สถานีในจังหวัด", chosen.size, "| บันทึกค่าใหม่", lines.length, "รายการ | ตัดสินจังหวัดด้วย", JSON.stringify(detect) +
        (status.missing.length ? " | ไม่พบรหัส " + status.missing.join(",") : ""));
    return true;
  } catch (e) {
    status.error = e.message;
    log("ดึงข้อมูลไม่สำเร็จ:", e.message);
    return false;
  }
}

let fails = 0;
async function loop() {
  if (!boundary && Date.now() - lastBoundaryTry > 6 * H) await ensureBoundary();
  const ok = await poll();
  fails = ok ? 0 : fails + 1;
  const normal = CFG.pollMinutes * 60000;
  const next = ok ? normal : Math.min(normal, 5 * 60000 * 2 ** (fails - 1));   // ล้มเหลว: ลองใหม่ 5, 10, 20 นาที... แต่ไม่เกินรอบปกติ
  log("รอบถัดไปในอีก", Math.round(next / 1000), "วินาที");
  setTimeout(loop, next);
}

/* ===== เว็บเซิร์ฟเวอร์ ===== */
function snapshot(hours) {
  const since = Date.now() - hours * H, recent = Date.now() - 7 * 24 * H;
  const stations = Object.keys(meta).filter(k => meta[k].seen >= recent).map(k => {
    const a = hist.get(k) || [], m = meta[k];
    return { key: k, code: m.code, name: m.name, amphoe: m.amphoe, river: m.river || "", location: m.location || "", lat: m.lat, lng: m.lng, bank: m.bank, bankBy: m.bankBy || null, bed: m.bed ?? null,
             diff: m.diff ?? null, pct: m.pct ?? null, sit: m.sit ?? null,
             latest: a.length ? a[a.length - 1] : null, history: a.filter(p => p.t >= since) };
  }).sort((x, y) => x.name.localeCompare(y.name, "th"));
  return {
    serverTime: Date.now(), province: CFG.province.name, capacityBins: CFG.capacityBins, situationMap: CFG.situationMap,
    status: { lastOk: status.lastOk, lastTry: status.lastTry, error: status.error, missing: status.missing, pollMinutes: CFG.pollMinutes,
              total: status.total, detect: status.detect, fields: status.fields || null, bankTable: status.bankTable || null, hasBoundary: !!boundary, boundaryError: status.boundaryError },
    stations
  };
}
const MIME = { ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".css": "text/css; charset=utf-8",
  ".json": "application/json; charset=utf-8", ".png": "image/png", ".svg": "image/svg+xml", ".ico": "image/x-icon" };

http.createServer((req, res) => {
  if (req.method !== "GET" && req.method !== "HEAD") { res.writeHead(405); return res.end("method not allowed"); }
  const u = new URL(req.url, "http://localhost");

  if (u.pathname === "/api/data") {
    const hours = Math.min(720, Math.max(1, parseInt(u.searchParams.get("hours"), 10) || 48));
    res.writeHead(200, { "Content-Type": MIME[".json"], "Cache-Control": "public, max-age=60" });
    return res.end(JSON.stringify(snapshot(hours)));
  }
  if (u.pathname === "/api/boundary") {
    if (!boundary) { res.writeHead(404, { "Content-Type": MIME[".json"] }); return res.end(JSON.stringify({ error: status.boundaryError || "ยังไม่มีข้อมูลขอบเขต" })); }
    res.writeHead(200, { "Content-Type": MIME[".json"], "Cache-Control": "public, max-age=86400" });
    return res.end(JSON.stringify({ type: "Feature", properties: { name: CFG.province.name }, geometry: { type: "MultiPolygon", coordinates: boundary } }));
  }
  if (u.pathname === "/api/debug") {   // ตัวอย่างข้อมูลดิบ ใช้เฉพาะผู้ดูแล: ตั้ง DEBUG_TOKEN แล้วเรียก /api/debug?token=...
    const T = process.env.DEBUG_TOKEN || CFG.debugToken;
    if (!T || u.searchParams.get("token") !== T) { res.writeHead(404); return res.end("not found"); }
    res.writeHead(200, { "Content-Type": MIME[".json"], "Cache-Control": "no-store" });
    return res.end(JSON.stringify({ fields: status.fields, bankTable: status.bankTable, samples: status.samples }, null, 2));
  }
  if (u.pathname === "/healthz") { res.writeHead(200, { "Content-Type": "text/plain" }); return res.end("ok"); }

  let rel;
  try { rel = decodeURIComponent(u.pathname); } catch (e) { res.writeHead(400); return res.end("bad request"); }
  const file = path.normalize(path.join(PUBLIC_DIR, rel === "/" ? "index.html" : rel));
  if (file !== PUBLIC_DIR && !file.startsWith(PUBLIC_DIR + path.sep)) { res.writeHead(403); return res.end("forbidden"); }
  fs.readFile(file, (e, d) => {
    if (e) { res.writeHead(404, { "Content-Type": "text/plain; charset=utf-8" }); return res.end("ไม่พบหน้านี้"); }
    res.writeHead(200, { "Content-Type": MIME[path.extname(file)] || "application/octet-stream" });
    res.end(d);
  });
}).listen(PORT, () => log("เปิดเว็บที่ http://localhost:" + PORT));

loadData();
log("โหลดข้อมูลเดิม:", hist.size, "สถานี");
loop();