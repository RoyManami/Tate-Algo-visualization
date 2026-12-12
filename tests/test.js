// Run with:  node tests/test.js
//   or (macOS, no node):  tests/run.sh   (uses the built-in JavaScriptCore shell)
// Self-checks for Tate's algorithm: known curves, coordinate-change invariance,
// rescaling (Step 11), quadratic twists, and the p >= 5 valuation table.
'use strict';
const A = typeof require === 'function' ? require('../js/arith.js') : globalThis.TateArith;
globalThis.TateArith = A;
const T = typeof require === 'function' ? require('../js/tate.js') : globalThis.Tate;
const F = typeof require === 'function' ? require('../js/fibers.js') : globalThis.TateFibers;
const log = (...x) => (typeof console !== 'undefined' && console.log ? log(...x) : print(...x));

let fails = 0, passes = 0;
function check(cond, msg) { if (cond) passes++; else { fails++; log('FAIL:', msg); } }
const run = (a, p) => T.tate(a.map(BigInt), BigInt(p));

// ---- known curves: [ainvs, p, kodaira, f, c] ----
const KNOWN = [
  [[0, -1, 1, -10, -20], 11, 'I5', 1, 5],     // 11a1 split I5
  [[0, 0, 1, -1, 0], 37, 'I1', 1, 1],          // 37a1
  [[0, 0, 1, 0, -7], 3, 'IV*', 3, 3],          // 27a1
  [[0, 0, 1, 0, 0], 3, 'II', 3, 1],            // 27a3  y^2+y=x^3
  [[0, 0, 0, -1, 0], 2, 'III', 5, 2],          // 32a2  y^2=x^3-x  (conductor 32)
  [[0, 0, 0, 1, 0], 2, null, 6, null],         // y^2=x^3+x  (conductor 64)
  [[0, 0, 0, 0, 1], 2, null, 2, null],         // y^2=x^3+1  (conductor 36)
  [[0, 0, 0, 0, 1], 3, null, 2, null],
  [[0, 0, 0, 0, -432], 3, null, 3, null],      // Fermat cubic, conductor 27
  [[0, 0, 0, 0, -432], 2, 'I0', 0, 1],
  [[0, 0, 0, 0, 5], 5, 'II', 2, 1],
  [[0, 0, 0, 5, 0], 5, 'III', 2, 2],
  [[0, 0, 0, 0, 25], 5, 'IV', 2, 3],
  [[0, 0, 0, 0, 50], 5, 'IV', 2, 1],
  [[0, 0, 0, -25, 0], 5, 'I0*', 2, 4],
  [[0, 0, 0, 0, 625], 5, 'IV*', 2, 3],
  [[0, 0, 0, 125, 0], 5, 'III*', 2, 2],
  [[0, 0, 0, 0, 3125], 5, 'II*', 2, 1],
  [[0, 0, 0, 625, 15625], 5, 'I0', 0, 1],      // non-minimal: y^2 = x^3+x+1 after Step 11
];
for (const [a, p, kod, f, c] of KNOWN) {
  const r = run(a, p);
  if (kod) check(r.kodairaPlain === kod, `${a} @${p}: type ${r.kodairaPlain} != ${kod}`);
  if (f != null) check(r.f === f, `${a} @${p}: f ${r.f} != ${f}`);
  if (c != null) check(r.c === c, `${a} @${p}: c ${r.c} != ${c}`);
}

// ---- random generators ----
let seed = 12345;
const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
const ri = (lo, hi) => BigInt(Math.floor(lo + rnd() * (hi - lo + 1)));
const disc = (a) => T.invariants(a).disc;
const sig = (r) => [r.kodairaPlain, r.f, r.c, r.vD].join('|');

// random curves with prescribed p-divisibility to hit additive types
function randomCurve(p) {
  const P = BigInt(p);
  for (; ;) {
    const k = Math.floor(rnd() * 7);   // force a_i divisible by P^(e_i * k / 6)-ish
    const a = [1, 2, 3, 4, 6].map((i) => ri(-30, 30) * P ** BigInt(Math.max(0, Math.floor(i * k / 6) - (rnd() < 0.3 ? 1 : 0))));
    if (disc(a) !== 0n) return a;
  }
}

const PRIMES = [2, 3, 5, 7, 11, 13];
const typeCounts = {};
for (let iter = 0; iter < 4000; iter++) {
  const p = PRIMES[iter % PRIMES.length], P = BigInt(p);
  const a = randomCurve(p);
  let r;
  try { r = T.tate(a, P); } catch (e) { check(false, `${a} @${p}: threw ${e.message}`); continue; }
  typeCounts[p + ':' + r.kodairaPlain.replace(/\d+/, 'n')] = 1 + (typeCounts[p + ':' + r.kodairaPlain.replace(/\d+/, 'n')] || 0);

  // 0. every picture referenced by the trace exists, final multiplicities sum consistently
  const fb = F.build(r);
  for (const e of r.trace) check(!!fb.stages[e.pic], `missing picture ${e.pic} for ${r.kodairaPlain}`);
  const fin = fb.stages.final.comps;
  check(fin.length === r.m, `component count ${fin.length} != m=${r.m} for ${r.kodairaPlain}`);
  for (const o of fb.orbits) for (const id of o) check(fin.some((c) => c.id === id), `orbit id ${id} missing`);

  // 1. invariance under integral change of coordinates
  const [rr, s, t] = [ri(-50, 50), ri(-50, 50), ri(-50, 50)];
  const a2 = T.transform(a, rr, s, t);
  const r2 = T.tate(a2, P);
  check(sig(r) === sig(r2), `invariance ${a} @${p} [${rr},${s},${t}]: ${sig(r)} vs ${sig(r2)}`);

  // 2. scaling by p (non-minimal model) gives the same answer
  const a3 = [1, 2, 3, 4, 6].map((i, k) => a[k] * P ** BigInt(i));
  const r3 = T.tate(a3, P);
  check(sig(r) === sig(r3) && r3.rounds === r.rounds + 1, `scaling ${a} @${p}: ${sig(r)} vs ${sig(r3)}`);

  // 3. Ogg's formula and the minimal discriminant
  check(r.f === r.vD + 1 - r.m, `Ogg ${a} @${p}`);
  const vmin = A.val(T.invariants(r.minimalModel).disc, P);
  check(vmin === r.vD && vmin === A.val(disc(a), P) - 12 * r.rounds, `vD ${a} @${p}`);

  // 4. p >= 5: compare with the valuation table (Table 4.1 / Papadopoulos)
  if (p >= 5) {
    const I = T.invariants(r.minimalModel);
    const vD = r.vD, vc4 = I.c4 === 0n ? Infinity : A.val(I.c4, P);
    let expect;
    if (vD === 0) expect = 'I0';
    else if (vc4 === 0) expect = 'I' + vD;
    else if (3 * vc4 < vD) expect = 'I' + (vD - 6) + '*';
    else expect = { 2: 'II', 3: 'III', 4: 'IV', 6: 'I0*', 8: 'IV*', 9: 'III*', 10: 'II*' }[vD] || '?';
    check(r.kodairaPlain === expect, `table ${a} @${p}: ${r.kodairaPlain} vs ${expect} (vD=${vD}, vc4=${vc4})`);
    // tamagawa for I0*: brute force roots of x^3 + a2 x^2 + a4 x + a6 scaled
    if (r.family === 'I0s') {
      const [b1, b2, b3, b4, b6] = r.minimalModel;
      // y^2 = x^3 + (b2/4)... use c4, c6:  roots of X^3 - 27c4 X - 54c6 scaled by p^2
      const C4 = I.c4 / P ** 2n, C6 = I.c6 / P ** 3n;
      let cnt = 0; for (let x = 0n; x < P; x++) if (A.mod(x ** 3n - 27n * C4 * x - 54n * C6, P) === 0n) cnt++;
      check(r.c === 1 + cnt, `I0* tamagawa ${a} @${p}: ${r.c} vs ${1 + cnt}`);
    }
  }

  // 5. quadratic twist by p (p >= 5): types swap
  if (p >= 5) {
    // twist: short model y^2 = x^3 - 27c4 x - 54c6  ->  y^2 = x^3 - 27c4 p^2 x - 54 c6 p^3
    const I = T.invariants(a);
    const tw = [0n, 0n, 0n, -27n * I.c4 * P * P, -54n * I.c6 * P ** 3n];
    const rt = T.tate(tw, P);
    const SW = { I0: 'I0*', 'I0*': 'I0', II: 'IV*', 'IV*': 'II', III: 'III*', 'III*': 'III', IV: 'II*', 'II*': 'IV' };
    let e = SW[r.kodairaPlain];
    if (!e) e = r.kodairaPlain.endsWith('*') ? r.kodairaPlain.slice(0, -1) : r.kodairaPlain + '*';
    check(rt.kodairaPlain === e, `twist ${a} @${p}: ${r.kodairaPlain} -> ${rt.kodairaPlain}, expected ${e}`);
  }
}

// ---- large prime: root counting via T^p mod P ----
for (let i = 0; i < 200; i++) {
  const p = 1000003n;
  const b = ri(0, 1e6), c = ri(0, 1e6), d = ri(0, 1e6);
  const fast = A.cubicRootCount(b, c, d, p);
  // compare with a product construction: (T-u)(T-v)(T-w)
  const u = ri(0, 1e6), v = ri(0, 1e6), w = ri(0, 1e6);
  const B = A.mod(-(u + v + w), p), C = A.mod(u * v + v * w + u * w, p), D = A.mod(-u * v * w, p);
  const distinct = new Set([u, v, w].map(String)).size;
  check(A.cubicRootCount(B, C, D, p) === distinct, `cubic roots split case ${u},${v},${w}`);
  check(fast >= 0 && fast <= 3 && fast !== 2, `cubic root count ${fast}`); // squarefree generic: 0,1,3
}

log('type coverage:', JSON.stringify(typeCounts));
// isqrt on large numbers
for (const k of [5, 40, 140, 400]) {
  const r = 7n ** BigInt(k) + 12345n, n = r * r + 17n;
  check(A.isqrt(n) === r && A.isqrt(r * r) === r, 'isqrt ' + k);
}

// ---- typed equations (eqparse.js) ----
{
  const E = typeof require === 'function' ? require('../js/eqparse.js') : globalThis.TateEq;
  const S = (q) => (q.d === 1n ? String(q.n) : q.n + '/' + q.d);
  const OK = [
    ['y^2 + y = x^3 - x^2 - 10x - 20', '0,-1,1,-10,-20'],
    ['y² + y = x³ − x² − 10x − 20', '0,-1,1,-10,-20'],
    ['y^2+xy+y=x^3-x^2', '1,-1,1,0,0'],
    ['y^2 = x(x-1)(x+1)', '0,0,0,-1,0'],
    ['y^2 = x^3 + 1/4 x - 3/2', '0,0,0,1/4,-3/2'],
    ['y^2 = x^3 + (1/4)x + 5^3', '0,0,0,1/4,125'],
    ['2y^2 = 2x^3 + 6', '0,0,0,0,3'],
    ['y^2 + y - x^3 + x = 0', '0,0,1,-1,0'],
    ['x^3 + 17 = y^2', '0,0,0,0,17'],
    ['Y**2 + X*Y = X**3 + 1', '1,0,0,0,1'],
    ['y^2 = (x - 1)^3 + 2', '0,-3,0,3,1'],
    ['y^2 + xy = x^3 + 30517578125', '1,0,0,0,30517578125'],
    ['(y + x/2)^2 = x^3 + x^2/4 + 1', '1,0,0,0,1'],
  ];
  for (const [s, want] of OK) {
    let got; try { got = E.parseWeierstrass(s).map(S).join(','); } catch (e) { got = 'ERR ' + e.message; }
    check(got === want, `parse "${s}" -> ${got}, want ${want}`);
  }
  const BAD = ['y^2 = x^2 + 1', 'x^3 = 1', 'y^2 = 2x^3 + 1', 'y^3 = x^3', 'y^2 = x^3 + x^2y', 'y^2 + x^3 + 1', 'y^2 = x^3 +', 'y^2 = x^3 / x', 'y^2 = x^3 + 1 = 2', 'y^2 = x^3 + z', 'y^2 = (x^3 + 1'];
  for (const s of BAD) { let threw = false; try { E.parseWeierstrass(s); } catch (e) { threw = true; } check(threw, `parse "${s}" should fail`); }
}

log(`${passes} passed, ${fails} failed`);
if (typeof process !== 'undefined') process.exit(fails ? 1 : 0);
