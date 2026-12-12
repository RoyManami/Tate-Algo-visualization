/* arith.js — exact BigInt arithmetic used by Tate's algorithm.
 * Integers, rationals, p-adic valuations, arithmetic in F_p,
 * root counting for quadratics/cubics over F_p, primality and factoring.
 * Classic script: exposes globalThis.TateArith (also CommonJS for tests).
 */
(function (root) {
  'use strict';

  const ZERO = 0n, ONE = 1n, TWO = 2n;

  const abs = (a) => (a < ZERO ? -a : a);
  function gcd(a, b) { a = abs(a); b = abs(b); while (b) { [a, b] = [b, a % b]; } return a; }
  function lcm(a, b) { return (a === ZERO || b === ZERO) ? ZERO : abs(a / gcd(a, b) * b); }
  function mod(a, m) { const r = a % m; return r < ZERO ? r + m : r; }

  function egcd(a, b) {
    let [r0, r1, s0, s1] = [a, b, ONE, ZERO];
    while (r1) { const q = r0 / r1; [r0, r1] = [r1, r0 - q * r1]; [s0, s1] = [s1, s0 - q * s1]; }
    return [r0, s0];
  }
  function invmod(a, m) {
    const [g, s] = egcd(mod(a, m), m);
    if (g !== ONE) throw new Error('not invertible mod ' + m);
    return mod(s, m);
  }
  function powmod(b, e, m) {
    let r = ONE; b = mod(b, m);
    while (e > ZERO) { if (e & ONE) r = r * b % m; b = b * b % m; e >>= ONE; }
    return r;
  }

  /** p-adic valuation of a BigInt (Infinity for 0). */
  function val(a, p) {
    if (a === ZERO) return Infinity;
    a = abs(a); let v = 0;
    while (a % p === ZERO) { a /= p; v++; }
    return v;
  }
  const pow = (b, e) => b ** BigInt(e);

  /* ---------- rationals ---------- */
  function rat(n, d = ONE) {
    if (d === ZERO) throw new Error('zero denominator');
    if (d < ZERO) { n = -n; d = -d; }
    const g = gcd(n, d) || ONE;
    return { n: n / g, d: d / g };
  }
  /** Parse "12", "-3/4", "1e3"-free integers or fractions. */
  function parseRational(str) {
    const s = String(str).trim().replace(/\s+/g, '').replace(/−/g, '-');
    if (s === '') return rat(ZERO);
    const m = s.match(/^([+-]?\d+)(?:\/(\d+))?$/);
    if (!m) throw new Error('Cannot read "' + str + '" as an integer or fraction a/b');
    return rat(BigInt(m[1]), m[2] ? BigInt(m[2]) : ONE);
  }
  const ratToString = (q) => (q.d === ONE ? q.n.toString() : q.n + '/' + q.d);

  /* ---------- primality & factoring ---------- */
  const SMALL_PRIMES = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n, 41n];
  function isProbablePrime(n) {
    if (n < TWO) return false;
    for (const q of SMALL_PRIMES) { if (n === q) return true; if (n % q === ZERO) return false; }
    let d = n - ONE, s = 0;
    while (!(d & ONE)) { d >>= ONE; s++; }
    outer: for (const a of SMALL_PRIMES) {   // deterministic for n < 3.3e24
      let x = powmod(a, d, n);
      if (x === ONE || x === n - ONE) continue;
      for (let i = 1; i < s; i++) { x = x * x % n; if (x === n - ONE) continue outer; }
      return false;
    }
    return true;
  }

  /** Brent's variant of Pollard rho; gives up after `budget` evaluations or at `deadline` (ms). */
  function pollardBrent(n, budget, deadline) {
    if (!(n & ONE)) return TWO;
    let evals = 0;
    const now = () => (typeof Date !== 'undefined' ? Date.now() : 0);
    for (let c = ONE; c < 8n; c++) {
      let y = 2n, g = ONE, r = ONE, q = ONE, x = ZERO, ys = ZERO;
      const m = 64n;
      const f = (v) => (v * v + c) % n;
      while (g === ONE) {
        x = y;
        for (let i = ZERO; i < r; i++) y = f(y);
        evals += Number(r);
        let k = ZERO;
        while (k < r && g === ONE) {
          ys = y;
          const lim = (m < r - k) ? m : r - k;
          for (let i = ZERO; i < lim; i++) { y = f(y); q = q * abs(x - y) % n; }
          evals += Number(lim);
          g = gcd(q, n); k += m;
          if (evals > budget || (deadline && now() > deadline)) return null;
        }
        r *= TWO;
      }
      if (g === n) { do { ys = f(ys); g = gcd(abs(x - ys), n); } while (g === ONE); }
      if (g !== n) return g;
    }
    return null;
  }

  /** Factor |n|. Returns {factors: Map<BigInt prime, exponent>, unfactored: BigInt (1 if complete)} */
  function factor(n, opts = {}) {
    n = abs(n);
    const deadline = (typeof Date !== 'undefined' ? Date.now() : 0) + (opts.ms || 600);
    const factors = new Map(); let unfactored = ONE;
    const add = (p, e = 1) => factors.set(p, (factors.get(p) || 0) + e);
    if (n === ZERO) return { factors, unfactored: ZERO };
    for (let p = 2n; p < 2000n && p * p <= n; p += (p === 2n ? 1n : 2n)) {
      while (n % p === ZERO) { add(p); n /= p; }
    }
    const stack = n > ONE ? [n] : [];
    while (stack.length) {
      const m = stack.pop();
      if (m === ONE) continue;
      if (isProbablePrime(m)) { add(m); continue; }
      // perfect power check (squares are common in discriminants)
      const sq = isqrt(m);
      if (sq * sq === m) { stack.push(sq, sq); continue; }
      const d = pollardBrent(m, opts.budget || 200000, deadline);
      if (!d || d === m) { unfactored *= m; continue; }
      stack.push(d, m / d);
    }
    return { factors: new Map([...factors.entries()].sort((a, b) => (a[0] < b[0] ? -1 : 1))), unfactored };
  }
  /** floor(sqrt(n)) by Newton's method in BigInt (exact for any size). */
  function isqrt(n) {
    if (n < TWO) return n;
    let x = ONE << BigInt(Math.ceil(n.toString(2).length / 2));   // x ≥ sqrt(n)
    for (; ;) { const y = (x + n / x) >> ONE; if (y >= x) return x; x = y; }
  }

  /* ---------- polynomials over F_p ---------- */
  const evalMod = (coeffs, x, p) => coeffs.reduce((acc, c) => mod(acc * x + c, p), ZERO); // coeffs high→low

  /** Roots in F_p of a*T^2 + b*T + c (a ≠ 0 mod p).  Returns {count, distinct, roots?} */
  function quadRoots(a, b, c, p) {
    a = mod(a, p); b = mod(b, p); c = mod(c, p);
    if (a === ZERO) throw new Error('quadratic with vanishing leading coefficient');
    if (p === TWO || p === 3n) {
      const roots = [];
      for (let x = ZERO; x < p; x++) if (evalMod([a, b, c], x, p) === ZERO) roots.push(x);
      const disc = mod(b * b - 4n * a * c, p);
      return { count: roots.length, roots, distinct: p === TWO ? b !== ZERO : disc !== ZERO };
    }
    const disc = mod(b * b - 4n * a * c, p);
    if (disc === ZERO) {
      const r = mod(-b * invmod(2n * a, p), p);
      return { count: 1, roots: [r], distinct: false };
    }
    const leg = powmod(disc, (p - ONE) / TWO, p);
    return { count: leg === ONE ? 2 : 0, distinct: true };
  }

  // monic polynomial arithmetic mod (P, p); polys as arrays low→high
  function polyMulMod(A, B, P, p) {
    const deg = P.length - 1;
    const r = new Array(A.length + B.length - 1).fill(ZERO);
    for (let i = 0; i < A.length; i++) if (A[i]) for (let j = 0; j < B.length; j++) r[i + j] = (r[i + j] + A[i] * B[j]) % p;
    for (let k = r.length - 1; k >= deg; k--) {
      const c = r[k]; if (!c) continue;
      for (let j = 0; j <= deg; j++) r[k - deg + j] = mod(r[k - deg + j] - c * P[j], p);
    }
    return r.slice(0, deg).concat(new Array(Math.max(0, deg - r.length)).fill(ZERO)).slice(0, deg);
  }
  function polyTrim(A) { const a = A.slice(); while (a.length && a[a.length - 1] === ZERO) a.pop(); return a; }
  function polyGcdDeg(A, B, p) {
    A = polyTrim(A.map((c) => mod(c, p))); B = polyTrim(B.map((c) => mod(c, p)));
    while (B.length) {
      // A mod B
      const inv = invmod(B[B.length - 1], p);
      while (A.length >= B.length) {
        const c = A[A.length - 1] * inv % p, s = A.length - B.length;
        for (let j = 0; j < B.length; j++) A[s + j] = mod(A[s + j] - c * B[j], p);
        A = polyTrim(A);
        if (!A.length) break;
      }
      [A, B] = [B, A];
    }
    return A.length - 1;
  }

  /** Number of distinct roots in F_p of monic T^3 + b T^2 + c T + d. */
  function cubicRootCount(b, c, d, p) {
    b = mod(b, p); c = mod(c, p); d = mod(d, p);
    if (p < 2000n) {
      let n = 0;
      for (let x = ZERO; x < p; x++) if (evalMod([ONE, b, c, d], x, p) === ZERO) n++;
      return n;
    }
    const P = [d, c, b, ONE];               // low→high
    // compute T^p mod P
    let result = [ONE, ZERO, ZERO], base = [ZERO, ONE, ZERO], e = p;
    while (e > ZERO) { if (e & ONE) result = polyMulMod(result, base, P, p); base = polyMulMod(base, base, P, p); e >>= ONE; }
    const TpMinusT = result.slice(); TpMinusT[1] = mod(TpMinusT[1] - ONE, p);
    const g = polyGcdDeg(P, TpMinusT, p);
    return g < 0 ? 3 : g;   // gcd = P itself when T^p - T ≡ 0 mod P
  }

  /** Find a root r in F_p of the monic cubic that is a multiple root (double or triple). */
  function cubicMultipleRoot(b, c, d, p, triple) {
    b = mod(b, p); c = mod(c, p); d = mod(d, p);
    if (p <= 3n) {
      for (let x = ZERO; x < p; x++) {
        const P = evalMod([ONE, b, c, d], x, p), dP = evalMod([3n, 2n * b, c], x, p);
        if (P === ZERO && dP === ZERO) return x;
      }
      throw new Error('no multiple root found');
    }
    if (triple) return mod(-b * invmod(3n, p), p);
    // double root r = (bc - 9d) / (2(3c - b^2))
    return mod((b * c - 9n * d) * invmod(2n * (3n * c - b * b), p), p);
  }

  const api = {
    ZERO, ONE, TWO, abs, gcd, lcm, mod, invmod, powmod, val, pow, isqrt,
    rat, parseRational, ratToString, isProbablePrime, factor,
    quadRoots, cubicRootCount, cubicMultipleRoot, evalMod,
  };
  root.TateArith = api;
  if (typeof module === 'object' && module.exports) module.exports = api;
})(typeof window !== 'undefined' ? window : globalThis);
