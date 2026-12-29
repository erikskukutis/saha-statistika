/* Šaha galdiņš un noteikumi analīzei. Lauciņi 0–63, a1 = 0. Figūras 1–6 (bandinieks … karalis), melnajām mīnuss. */
(root => {
const PC = " pnbrqk", FL = "abcdefgh", ST = [];
const name = s => FL[s & 7] + ((s >> 3) + 1), sqn = t => t.charCodeAt(0) - 97 + (t.charCodeAt(1) - 49) * 8;
const step = (s, df, dr) => { const f = (s & 7) + df, r = (s >> 3) + dr; return f < 0 || f > 7 || r < 0 || r > 7 ? -1 : r * 8 + f };
const DIR = [[0, 1], [0, -1], [1, 0], [-1, 0], [1, 1], [-1, -1], [1, -1], [-1, 1]]; // 0–3 tornis, 4–7 laidnis
const RAY = [], KN = [], KG = [], PA = [[], []]; // PA[0] balto bandinieka sitieni no lauciņa, PA[1] melno
for (let s = 0; s < 64; s++) {
  RAY[s] = DIR.map(([f, r]) => { const o = []; let x = s; while ((x = step(x, f, r)) >= 0) o.push(x); return o });
  KN[s] = [[1, 2], [2, 1], [2, -1], [1, -2], [-1, -2], [-2, -1], [-2, 1], [-1, 2]].map(([f, r]) => step(s, f, r)).filter(x => x >= 0).sort((a, b) => a - b);
  KG[s] = DIR.map(([f, r]) => step(s, f, r)).filter(x => x >= 0).sort((a, b) => a - b);
  PA[0][s] = [step(s, -1, 1), step(s, 1, 1)].filter(x => x >= 0); PA[1][s] = [step(s, -1, -1), step(s, 1, -1)].filter(x => x >= 0);
}
const asc = (a, b) => a - b;
class Board {
  constructor() { this.b = new Int8Array(64); [4, 2, 3, 5, 6, 3, 2, 4].forEach((p, f) => { this.b[f] = p; this.b[56 + f] = -p; this.b[8 + f] = 1; this.b[48 + f] = -1 }); this.t = 1; this.c = 15; this.ep = -1 } // c: 1 K, 2 Q, 4 k, 8 q
  copy() { const x = Object.create(Board.prototype); x.b = this.b.slice(); x.t = this.t; x.c = this.c; x.ep = this.ep; return x }
  type(s) { return Math.abs(this.b[s]) }
  color(s) { return Math.sign(this.b[s]) }
  king(c) { return this.b.indexOf(6 * c) }
  /* lauciņi, kuriem uzbrūk figūra uz s */
  attacks(s) { const p = this.b[s], t = Math.abs(p); if (!t) return []; if (t == 1) return PA[p > 0 ? 0 : 1][s]; if (t == 2) return KN[s]; if (t == 6) return KG[s];
    const o = []; for (let d = t == 3 ? 4 : 0; d < (t == 4 ? 4 : 8); d++) for (const x of RAY[s][d]) { o.push(x); if (this.b[x]) break } return o.sort(asc) }
  /* krāsas c figūras, kas uzbrūk lauciņam s */
  attackers(c, s) { const b = this.b, o = []; for (const x of PA[c > 0 ? 1 : 0][s]) if (b[x] == c) o.push(x); for (const x of KN[s]) if (b[x] == 2 * c) o.push(x); for (const x of KG[s]) if (b[x] == 6 * c) o.push(x);
    for (let d = 0; d < 8; d++) for (const x of RAY[s][d]) { const p = b[x] * c; if (b[x]) { if (p == 5 || p == (d < 4 ? 4 : 3)) o.push(x); break } } return o.sort(asc) }
  attacked(c, s) { const b = this.b; for (const x of PA[c > 0 ? 1 : 0][s]) if (b[x] == c) return true; for (const x of KN[s]) if (b[x] == 2 * c) return true; for (const x of KG[s]) if (b[x] == 6 * c) return true;
    for (let d = 0; d < 8; d++) for (const x of RAY[s][d]) if (b[x]) { const p = b[x] * c; if (p == 5 || p == (d < 4 ? 4 : 3)) return true; break } return false }
  check() { return this.attacked(-this.t, this.king(this.t)) }
  isEp(m) { return m.t == this.ep && this.type(m.f) == 1 && (m.f & 7) != (m.t & 7) && !this.b[m.t] }
  isCastle(m) { return this.type(m.f) == 6 && Math.abs((m.f & 7) - (m.t & 7)) == 2 }
  isCap(m) { return !!this.b[m.t] || this.isEp(m) }
  push(m) { const b = this.b, p = b[m.f], c = this.t; if (this.isEp(m)) b[m.t - 8 * c] = 0; if (this.isCastle(m)) { const k = m.t > m.f; b[m.f + (k ? 1 : -1)] = 4 * c; b[k ? m.f + 3 : m.f - 4] = 0 }
    b[m.t] = m.p ? m.p * c : p; b[m.f] = 0; this.ep = Math.abs(p) == 1 && Math.abs(m.t - m.f) == 16 ? (m.t + m.f) / 2 : -1;
    for (const s of [m.f, m.t]) this.c &= ~({ 0: 2, 4: 3, 7: 1, 56: 8, 60: 12, 63: 4 }[s] || 0); this.t = -c; return this }
  after(m) { return this.copy().push(m) }
  nul() { const x = this.copy(); x.t = -x.t; x.ep = -1; return x }
  /* vai pēc gājiena paša karalis nav šahā (gājienam jābūt pseidolegālam) */
  safe(m) { const x = this.after(m); return !x.attacked(-this.t, x.king(this.t)) }
  *pseudo(from) { const b = this.b, c = this.t; for (let s = 0; s < 64; s++) { if (b[s] * c <= 0 || (from != null && s != from)) continue; const t = Math.abs(b[s]);
      if (t == 1) { const last = x => x >> 3 == (c > 0 ? 7 : 0), out = x => last(x) ? [5, 4, 3, 2].map(p => ({ f: s, t: x, p })) : [{ f: s, t: x }]; for (const x of PA[c > 0 ? 0 : 1][s]) if (b[x] * c < 0 || (x == this.ep && !b[x])) yield* out(x); const u = s + 8 * c; if (!b[u]) { yield* out(u); if (s >> 3 == (c > 0 ? 1 : 6) && !b[u + 8 * c]) yield { f: s, t: u + 8 * c } } }
      else { for (const x of this.attacks(s)) if (b[x] * c <= 0) yield { f: s, t: x };
        if (t == 6 && (s == 4 || s == 60) && !this.attacked(-c, s)) { const k = c > 0 ? 1 : 4, q = c > 0 ? 2 : 8; if (this.c & k && !b[s + 1] && !b[s + 2] && !this.attacked(-c, s + 1)) yield { f: s, t: s + 2 }; if (this.c & q && !b[s - 1] && !b[s - 2] && !b[s - 3] && !this.attacked(-c, s - 1)) yield { f: s, t: s - 2 } } } } }
  *legal(from) { for (const m of this.pseudo(from)) if (this.safe(m)) yield m }
  count(max = 999) { let n = 0; for (const _ of this.legal()) if (++n >= max) break; return n }
  insufficient() { const L = []; for (let s = 0; s < 64; s++) { const t = this.type(s); if (t == 1 || t == 4 || t == 5) return false; if (t == 2 || t == 3) L.push([t, ((s & 7) + (s >> 3)) & 1]) } return L.length < 2 || L.every(x => x[0] == 3 && x[1] == L[0][1]) }
  over() { return !this.count(1) ? (this.check() ? "mate" : "stale") : this.insufficient() ? "draw" : null }
  san(m) { const t = this.type(m.f), x = this.after(m); let r; if (this.isCastle(m)) r = m.t > m.f ? "O-O" : "O-O-O"; else { r = ""; const cap = this.isCap(m); if (t == 1) r = (cap ? FL[m.f & 7] + "x" : "") + name(m.t) + (m.p ? "=" + PC[m.p].toUpperCase() : ""); else { r = PC[t].toUpperCase(); const o = this.attackers(this.t, m.t).filter(s => s != m.f && this.type(s) == t && this.safe({ f: s, t: m.t })); if (o.length) { const sf = o.some(s => (s & 7) == (m.f & 7)), sr = o.some(s => s >> 3 == m.f >> 3); if (sr || !sf) r += FL[m.f & 7]; if (sf) r += (m.f >> 3) + 1 } r += (cap ? "x" : "") + name(m.t) } }
    return r + (x.check() ? x.count(1) ? "+" : "#" : "") }
  parse(san) { const c = this.t, k = c > 0 ? 4 : 60, s = san.replace(/[+#!?]+$/, ""); if (s == "O-O" || s == "0-0") return { f: k, t: k + 2 }; if (s == "O-O-O" || s == "0-0-0") return { f: k, t: k - 2 };
    const g = /^([NBRQK])?([a-h])?([1-8])?x?([a-h][1-8])(?:=?([NBRQ]))?$/.exec(s); if (!g) throw Error("gājiens " + san); const t = g[1] ? PC.indexOf(g[1].toLowerCase()) : 1, to = sqn(g[4]);
    for (let f = 0; f < 64; f++) if (this.b[f] == t * c && (!g[2] || FL[f & 7] == g[2]) && (!g[3] || (f >> 3) + 1 == g[3])) for (const m of this.pseudo(f)) if (m.t == to && (m.p || 0) == (g[5] ? PC.indexOf(g[5].toLowerCase()) : 0) && !this.isCastle(m) && this.safe(m)) return m;
    throw Error("gājiens " + san) }
  uci(m) { return name(m.f) + name(m.t) + (m.p ? PC[m.p] : "") }
  fen() { const o = []; for (let r = 7; r >= 0; r--) { let l = "", e = 0; for (let f = 0; f < 8; f++) { const p = this.b[r * 8 + f]; if (!p) e++; else { if (e) l += e; e = 0; const x = PC[Math.abs(p)]; l += p > 0 ? x.toUpperCase() : x } } o.push(l + (e || "")) } return o.join("/") }
  /* en passant raksta tikai tad, ja tāds gājiens tiešām ir iespējams */
  epd() { let e = "-"; if (this.ep >= 0) for (const s of PA[this.t > 0 ? 1 : 0][this.ep]) if (this.b[s] == this.t && this.safe({ f: s, t: this.ep })) e = name(this.ep); return `${this.fen()} ${this.t > 0 ? "w" : "b"} ${[..."KQkq"].filter((_, i) => this.c & 1 << i).join("") || "-"} ${e}` }
}
const mv = u => ({ f: sqn(u), t: sqn(u.slice(2)), ...(u[4] ? { p: PC.indexOf(u[4]) } : {}) });
/* īss pozīcijas numurs atklātņu grāmatai */
const hash = s => { let a = 0xdeadbeef, b = 0x41c6ce57; for (let i = 0; i < s.length; i++) { const c = s.charCodeAt(i); a = Math.imul(a ^ c, 2654435761); b = Math.imul(b ^ c, 1597334677) } a = Math.imul(a ^ a >>> 16, 2246822507) ^ Math.imul(b ^ b >>> 13, 3266489909); b = Math.imul(b ^ b >>> 16, 2246822507) ^ Math.imul(a ^ a >>> 13, 3266489909); return ((b & 0x1ffff) * 4294967296 + (a >>> 0)).toString(36) };
root.Sahs = { Board, mv, hash, RAY, KG, name, sqn };
})(typeof self == "undefined" ? globalThis : self);
