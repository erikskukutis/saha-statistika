/* Vienas partijas statistika no gājieniem, pulksteņa un dzinēja vērtējumiem. Noteikumu avots aprakstīts README. */
(root => {
const { Board, mv, hash, RAY, KG } = root.Sahs, VAL = [0, 1, 3, 3, 5, 9, 100];
const HOWS = ["checkmated", "resigned", "timeout", "abandoned", "repetition", "stalemate", "insufficient", "agreed", "timevsinsufficient", "50move", "aborted"], DRAWS = ["agreed", "repetition", "stalemate", "insufficient", "50move", "timevsinsufficient"];
const wc = c => 2 / (1 + Math.exp(-.00368208 * c)) - 1, STRICT = 1.8, acc = l => 100 - STRICT * (100 - Math.min(100, Math.max(0, 103.1668 * Math.exp(-.04354 * l) - 3.1669)));
const val = (b, s) => VAL[b.type(s)], capval = (b, m) => b.isEp(m) ? 1 : val(b, m.t);
const between = (a, b) => { for (const r of RAY[a]) { const k = r.indexOf(b); if (k >= 0) return r.slice(0, k) } return [] }, dirOf = (a, b) => RAY[a].find(r => r.includes(b));
/* labākais materiāla ieguvums pusei, kurai ir gājiens, sitot uz s */
function see(b, s) { if (!b.b[s] || b.color(s) == b.t) return 0; for (const f of b.attackers(b.t, s).sort((x, y) => val(b, x) - val(b, y) || x - y)) { const m = { f, t: s }; if (b.type(f) == 1 && (s < 8 || s > 55)) m.p = 5; if (b.safe(m)) return Math.max(0, val(b, s) - see(b.after(m), s)) } return 0 }
/* taktikas veids: 0 mats, 1 neaizsargāta figūra, 2 dakša, 3 atklātais uzbrukums, 4 piesiešana, 5 aizsarga likvidēšana, 6 noķerta figūra, 7 cits */
/* got: cik vērts bija tas, ko kļūdas gājiens pats tikko paņēma tajā pašā lauciņā (vienāda maiņa nav atdota figūra) */
function motif(b, m, v, got = 0) { if (v >= 9995) return 0; const us = b.t, them = -us, cv = capval(b, m), b2 = b.after(m), to = m.t, back = see(b2, to); if (cv >= 3 && cv - back - got >= 2) return 1;
  const V = s => val(b2, s), loose = s => !b2.attacked(them, s), foe = s => b2.color(s) == them, slide = s => b2.type(s) > 2 && b2.type(s) < 6;
  for (let s = 0; s < 64; s++) if (b2.color(s) == us && s != to && slide(s) && b.b[s]) { const was = b.attacks(s); for (const t of b2.attacks(s)) if (foe(t) && !was.includes(t) && between(s, t).includes(m.f) && (V(t) > V(s) || (V(t) >= 3 && loose(t)))) return 3 }
  const mine = b2.type(to) != 6 ? V(to) : 0, hit = b2.attacks(to).filter(foe);
  if (back == 0 || cv > back) { if (hit.filter(t => (V(t) > mine && V(t) >= 3 && mine) || (V(t) >= 3 && loose(t))).length >= 2) return 2;
    if (slide(to)) for (const t of hit) { const r = dirOf(to, t), s = r.slice(r.indexOf(t) + 1).find(x => b2.b[x]); if (s != null && foe(s) && V(t) >= 3 && ((V(s) > V(t) && V(s) > mine) || (V(t) > mine && V(s) >= 3))) return 4 } }
  if (cv) for (const t of b.attacks(to)) if (foe(t) && b2.type(t) != 6 && V(t) >= 3 && b2.attacked(us, t) && !b2.attacked(them, t)) return 5;
  if (!b2.check()) for (const t of hit) if (V(t) >= 3 && V(t) < 100 && (V(t) > mine || loose(t))) { let ok = false; for (const x of b2.legal(t)) if (see(b2.after(x), x.t) - capval(b2, x) < 2) { ok = true; break } if (!ok) return 6 }
  return 7 }
function threatened(b) { for (let s = 0; s < 64; s++) { const t = b.type(s); if (b.color(s) != b.t || t == 1 || t == 6) continue; const a = b.attackers(-b.t, s); if (a.length && (!b.attacked(b.t, s) || Math.min(...a.map(x => val(b, x))) < VAL[t])) return true } return false }
const cnt = b => { const n = [0, 0, 0, 0, 0, 0, 0]; for (const p of b.b) n[Math.abs(p)]++; return n };
function egtype(b) { const [, , n, bi, r, q] = cnt(b); return !(n || bi || r || q) ? 0 : q && !(n || bi || r) ? 2 : r && !(n || bi || q) ? 1 : (n || bi) && !(r || q) ? 3 : 4 }
function postype(b) { let lock = 0, cen = 0; for (let s = 0; s < 64; s++) { const f = s & 7; if (b.b[s] == 1 && f > 1 && f < 6 && s + 8 < 64 && b.b[s + 8] == -1) lock++; if (b.type(s) == 1 && (f == 3 || f == 4)) cen++ } return lock >= 2 ? 2 : cen <= 2 ? 0 : 1 }
const space = (b, c) => { let n = 0; for (let s = 0; s < 64; s++) if (b.b[s] == c && (c > 0 ? s >> 3 : 7 - (s >> 3)) >= 4) n++; return n };
/* upuris: labākais, ko pretinieks var paņemt no us figūrām (bez bandiniekiem un karaļa) */
const offer = (b, us) => { let o = 0; for (let s = 0; s < 64; s++) { const t = b.type(s); if (b.color(s) == us && t != 1 && t != 6 && b.attacked(-us, s)) o = Math.max(o, see(b, s)) } return o };

/* cik grūta ir pozīcija: gaidāmais zudums, neskatoties uz izdarīto gājienu un laiku. Svari ir no vietne/laiks.json */
const LM = {"c":3.56,"f":{"bef":[[-150,-50,0,50,100,200,300,450],[0,0.21,-0.3,-0.68,-0.16,0.48,0.64,0.02,-1.6]],"n":[[10,20,30,40],[0,-0.09,-0.22,-0.04,0.46]],"caps":[[1,3,5,8],[0,0.69,1.36,1.92,1.65]],"npm":[[13,26,40,52],[0,0.41,0.49,0.76,-0.14]],"rec":[[1],[0,-2.48]],"bcap":[[1],[0,-1.23]],"own":[[1],[0,0.49]],"pl":[[2,5,10,20],[0,0.57,1.35,3.26,6.18]],"bp":[[2,3,4,5,6],[0,-0.15,-0.34,0.05,0.21,-0.46]]},"hi":4.85,"lo":4.04}, hardness = x => { let v = LM.c; for (const k in LM.f) { const [E, w] = LM.f[k]; v += w[E.filter(e => +x[k] >= e).length] } return v };

/* chess.com partija → īss ieraksts. me: lietotājvārds mazajiem burtiem */
function game(g, me) { if (g.rules != "chess" || g.time_class != "rapid" || !g.rated || !g.pgn || !g.url.includes("/game/live/")) return null; const w = g.white.username.toLowerCase() == me, a = w ? g.white : g.black, o = w ? g.black : g.white, tag = k => (g.pgn.match(RegExp(`\\[${k} "([^"]*)"\\]`)) || [])[1], body = g.pgn.split("\n\n").pop(), sans = [...body.matchAll(/\d+\.+ (\S+) \{/g)].map(x => x[1]);
  if (!sans.length) return null; const s = new Date(tag("UTCDate").replace(/\./g, "-") + "T" + tag("UTCTime") + "Z"), [base, inc] = g.time_control.split("+"), r = a.result == "win" ? 2 : DRAWS.includes(a.result) ? 1 : 0, how = r == 2 ? o.result : a.result;
  return { id: +g.url.split("/").pop(), t: Math.floor((+s - s.getTimezoneOffset() * 6e4) / 6e4), end: g.end_time, dur: Math.round((g.end_time - s / 1e3) / 60), w: +w, base: +base, inc: +(inc || 0), el: a.rating, op: o.rating, on: o.username, r, h: Math.max(0, HOWS.includes(how) ? HOWS.indexOf(how) : 1), s: sans, tr: g.tournament || "",
    c: [...body.matchAll(/%clk (\d+):(\d+):([\d.]+)/g)].map(x => x[1] * 3600 + x[2] * 60 + +x[3]) } }

/* izcilu gājienu dzinējs pārbauda vēlreiz un dziļāk: [pirms, pēc]; bez pārbaudes paliek pirmais vērtējums */
const deep = x => !x || ((wc(x[0]) - wc(x[1])) * 50 <= 3 && x[1] >= -50);
/* BOOK: { seen: Set(hash), nm: Map(hash → numurs) }. A: [[pirms, pēc, labākais], …] vai null. only: { pusgājiens: [otrs, pirmais, gājiens] } */
function feat(g, A, BOOK, only) { const F = {}, add = (k, v = 1) => { F[k] = (F[k] || 0) + +v }, us0 = g.w ? 1 : -1, S = g.s, ck = g.c, G = { bk: 0, eng: A ? 1 : 0, mx: null, o_mx: null, mn: null, v13: null, eg: null, pt: null, cm: 0, co: 0 }, mom = [], ucis = [], bests = {}, evs = [], cats = [], cand = [], bril = []; let b = new Board, inbook = true, wasbk = true, pl = 0, nm = null, capsq = -1, prev = null, pend = null;
  for (let i = 0; i < S.length; i++) { const m = b.parse(S[i]), us = b.t, mine = us == us0, k = mine ? "" : "o_", no = (i >> 1) + 1, u = b.uci(m), cap = b.isCap(m), pt = b.type(m.f), b2 = b.after(m), chk = b2.check(), mate = chk && !b2.count(1); ucis.push(u); if (mate && mine && pt == 2 && KG[b2.b.indexOf(-6 * us)].every(x => b2.color(x) == -us)) F.sm = 1; /* apslāpētais mats (leģenda) */ let cat = null, isbk = false; wasbk = inbook;
    if (inbook) { const h = hash(b2.epd()); if (BOOK.seen.has(h)) { isbk = true; add(k + "bk"); if (BOOK.nm.has(h)) nm = BOOK.nm.get(h) } else inbook = false }
    if (b.isCastle(m)) G[mine ? "cm" : "co"] = no;
    const t = i < ck.length ? Math.max(0, (i > 1 ? ck[i - 2] : g.base) - ck[i] + g.inc) : null, forced = (cap && m.t == capsq) || b.count(2) == 1, n = cnt(b), npm = 3 * n[2] + 3 * n[3] + 5 * n[4] + 9 * n[5], ph = no <= 12 ? 1 : npm <= 26 ? 3 : 2, tb = t == null || no <= 6 ? null : t < 3 ? 0 : t < 10 ? 1 : t < 20 ? 2 : t < 40 ? 3 : 4;
    if (no > 10 && t != null && !forced && ck[i] > 180) { add(k + "rt"); add(k + "rn", t < 10) } if (tb != null) add(`${k}c${tb}t`);
    if (A) { const [bef, aft, best] = A[i], loss = Math.max(0, wc(bef) - wc(aft)) * 50, live = bef >= -300 && bef <= 600, ac = acc(loss); evs.push(us > 0 ? aft : -aft);
      if (mine) { G.mx = G.mx == null ? bef : Math.max(G.mx, bef); G.mn = G.mn == null ? bef : Math.min(G.mn, bef); if (no == 13) G.v13 = bef } else G.o_mx = G.o_mx == null ? bef : Math.max(G.o_mx, bef);
      if (ph == 3 && G.eg == null) G.eg = mine ? bef : -bef; const bm = best ? mv(best) : null, sec = t == null ? null : Math.round(t);
      if (pend && cap && live && loss >= 15 && m.t != capsq) { const [j, pk, c0, row] = pend; if (c0 >= 3 && c0 <= 5) { cats[j] = 2; add(`${pk}x${c0}`, -1); add(pk + "x2"); if (!pk) mom.push([...row, 3]) } } pend = null;
      if (live && t != null && !wasbk) { const lg = [...b.legal()]; if (lg.length > 1) { const v = hardness({ bef, n: lg.length, caps: lg.filter(x => b.isCap(x)).length, npm, rec: bm && bm.t == capsq, bcap: bm && b.isCap(bm), own: threatened(b), pl, bp: bm ? b.type(bm.f) : 0 }), lim = 10 * (g.base + 40 * g.inc) / 600;
        if (v >= LM.hi) { if (ck[i] + t - g.inc > .15 * g.base) { add(`${k}h${ph}n`); add(`${k}h${ph}s`, t >= lim); add(k + "he", loss >= 10 && t < lim) } } else if (v < LM.lo) { add(`${k}z${ph}n`); add(`${k}z${ph}s`, t < lim) } } } pl = loss;
      if (bef >= 9999 && aft < 9999) add(k + "m1"); let chance = null; if (prev != null && bm) { chance = prev; add(`${k}tc${chance}`); add(`${k}tf${chance}`, loss < 5) } prev = null;
      if (live) { const bad = loss >= 15; add(k + "n"); add(k + "a", ac); add(k + "l", loss); add(`${k}p${ph}n`); add(`${k}p${ph}a`, ac); add(k + "i", loss >= 5 && loss < 10); add(k + "k", loss >= 10 && loss < 15); add(k + "b", bad); add(`${k}p${ph}b`, bad); add(`${k}p${ph}m`, loss >= 10); add(`${k}q${pt}n`); add(`${k}q${pt}a`, ac); add(`${k}q${pt}b`, bad);
        if (tb != null) { add(`${k}c${tb}n`); add(`${k}c${tb}a`, ac); add(`${k}c${tb}b`, bad) } if (ph == 3) { const e = egtype(b); add(`${k}e${e}n`); add(`${k}e${e}a`, ac) }
        if (ph == 2) { const ks = b.king(-us), kz = [...KG[ks], ks], th = []; if (pt > 1 && pt < 6 && !cap && !chk) th.push(0); if (pt != 6 && (chk || b2.attacks(m.t).filter(x => kz.includes(x)).length >= 2 || (cap && kz.includes(m.t)))) th.push(1); if (bef <= -100 || threatened(b)) th.push(2); if (pt == 1 && !cap) th.push(3); if (space(b, us) > space(b, -us)) th.push(4); for (const x of th) { add(`${k}s${x}n`); add(`${k}s${x}a`, ac) } }
        /* radars: pēc rupjas kļūdas pretinieka zirgs vai laidnis paņem dāmu vai torni */
        let rd = 0; if (mine && bad && i + 1 < A.length && A[i + 1][2]) { const x = mv(A[i + 1][2]), y = b2.type(x.t), w = b2.type(x.f); rd = +((y == 4 || y == 5) && (w == 2 || w == 3)) }
        let mt = null; if (loss >= 10 && i + 1 < A.length && A[i + 1][2]) { const ym = mv(A[i + 1][2]); mt = motif(b2, ym, A[i + 1][0], ym.t == m.t ? capval(b, m) : 0); add(`${k}ta${mt}`); prev = mt }
        if (loss >= 5 && bm) bests[i] = [b.san(bm), best]; cat = bad ? 9 : loss >= 10 ? 8 : loss >= 5 ? 7 : isbk ? 6 : loss < .5 || best == u ? 3 : loss < 2 ? 4 : 5; if (chance != null && loss >= 10) add(k + "x10");
        if (mine && loss >= 10 && bm) mom.push([i, b.fen(), +(us > 0), S[i], u, b.san(bm), best, bef, aft, mt, chance, ph, sec, bad ? 0 : 4, rd, [..."KQkq"].filter((_, j) => b.c & 1 << j).join("") || "-", b.ep >= 0 ? root.Sahs.name(b.ep) : "-"]) }
      if (loss <= 2 && bef >= -200 && bef <= 600 && aft >= -50 && !m.p && pt != 6 && !b.check() && !mate) { const off = offer(b2, us); if (off - capval(b, m) >= 2 && off > offer(b.nul(), us) && bril.push(i) && deep(only?.b?.[i])) { add(k + "br"); cat = 0; if (mine) mom.push([i, b.fen(), +(us > 0), S[i], u, S[i], u, bef, aft, null, null, ph, sec, 1]) } }
      const row = [i, b.fen(), +(us > 0), S[i], u, S[i], u, bef, aft, null, chance, ph, sec]; if (live && cat == 3 && chance != null && chance != 1 && best == u && !forced) cand.push([i, k, mine ? row : null]);
      if (cat != null) add(`${k}x${cat}`); pend = cat != null && !mate ? [i, k, cat, row] : null; cats.push(cat) }
    capsq = cap ? m.t : -1; b = b2; if (i == 29 || (i == S.length - 1 && i >= 20 && i < 29)) G.pt = postype(b) }
  const L = S.length, w = !!g.w, ok = L > 1 && ck.length >= L, last = ok ? ck[(L - 1) % 2 == (w ? 0 : 1) ? L - 1 : L - 2] : null, lo = ok ? ck[(L - 1) % 2 == (w ? 0 : 1) ? L - 2 : L - 1] : null;
  G.fe = evs.length ? Math.max(-9999, Math.min(9999, us0 * evs.at(-1))) : null; G.tl = last == null ? null : Math.round(100 * last / g.base); G.o_tl = lo == null ? null : Math.round(100 * lo / g.base);
  /* lielisks: vienīgā labā atbilde, otrs gājiens ir vismaz 10 pp sliktāks */
  for (const [i, k, row] of cand) { const x = only?.[i], q = cats[i]; if (!x || x[0] == null || x[2] != ucis[i] || (wc(x[1]) - wc(x[0])) * 50 < 10 || (q != 2 && q != 3)) continue; add(`${k}x${q}`, -1); add(k + "x1"); if (row) { if (q == 2) { const j = mom.findIndex(y => y[0] == i && y[13] == 3); if (j >= 0) mom.splice(j, 1) } mom.push([...row, 2]) } cats[i] = 1 }
  for (const k in F) F[k] = Math.round(F[k] * 10) / 10; const det = { m: ucis.join(" "), s: S.join(" "), c: ck.slice(0, L).map(Math.round) }; if (A) Object.assign(det, { e: evs, b: bests, e0: A[0][0], q: cats });
  return { F: { ...F, ...G, ...(F.bk ? { bk: F.bk } : {}) }, nm, mom: mom.sort((a, b) => a[0] - b[0]), det, cand: cand.map(c => c[0]), bril } }
root.Analize = { game, feat, HOWS, wc };
})(typeof self == "undefined" ? globalThis : self);
