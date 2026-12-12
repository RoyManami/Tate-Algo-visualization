/* eqparse.js — read a Weierstrass equation typed in x and y.
 * Accepts things like  "y^2 + xy + y = x^3 - x^2 - 10x - 20",  "y² = x³ + 1/4 x",
 * "y^2 = x(x-1)(x+5)",  "y^2 + y - x^3 + x = 0".  Both sides are expanded as polynomials in x, y
 * with exact rational coefficients, moved to one side and matched against
 *     y² + a1·xy + a3·y − x³ − a2·x² − a4·x − a6 = 0   (up to an overall constant).
 * Exposes TateEq.parseWeierstrass(str) -> [a1, a2, a3, a4, a6] as {n, d} rationals (BigInt).
 */
(function (root) {
  'use strict';
  const A = root.TateArith;
  const ZERO = 0n, ONE = 1n;

  /* ---- rationals ---- */
  const rat = (n, d = ONE) => A.rat(n, d);
  const qadd = (a, b) => rat(a.n * b.d + b.n * a.d, a.d * b.d);
  const qmul = (a, b) => rat(a.n * b.n, a.d * b.d);
  const qneg = (a) => ({ n: -a.n, d: a.d });

  /* ---- polynomials: Map "i,j" (x^i y^j) -> rational ---- */
  const key = (i, j) => i + ',' + j;
  const constP = (q) => new Map(q.n === ZERO ? [] : [[key(0, 0), q]]);
  function addP(P, Q, sign = 1) {
    const R = new Map(P);
    for (const [k, c] of Q) {
      const v = qadd(R.get(k) || rat(ZERO), sign < 0 ? qneg(c) : c);
      if (v.n === ZERO) R.delete(k); else R.set(k, v);
    }
    return R;
  }
  function mulP(P, Q) {
    let R = new Map();
    for (const [k1, c1] of P) for (const [k2, c2] of Q) {
      const [i1, j1] = k1.split(',').map(Number), [i2, j2] = k2.split(',').map(Number);
      R = addP(R, new Map([[key(i1 + i2, j1 + j2), qmul(c1, c2)]]));
    }
    return R;
  }
  function powP(P, e) { let R = constP(rat(ONE)); for (let k = 0; k < e; k++) R = mulP(R, P); return R; }
  const isConst = (P) => [...P.keys()].every((k) => k === '0,0');
  const constOf = (P) => P.get('0,0') || rat(ZERO);

  /* ---- tokenizer ---- */
  const SUP = { '⁰': '0', '¹': '1', '²': '2', '³': '3', '⁴': '4', '⁵': '5', '⁶': '6', '⁷': '7', '⁸': '8', '⁹': '9' };
  function tokenize(str) {
    const s = String(str).replace(/[−–—]/g, '-').replace(/[·×⋅]/g, '*').replace(/\*\*/g, '^');
    const out = [];
    for (let i = 0; i < s.length;) {
      const ch = s[i];
      if (/\s/.test(ch)) { i++; continue; }
      if (/\d/.test(ch)) { let j = i; while (j < s.length && /\d/.test(s[j])) j++; out.push({ t: 'num', v: BigInt(s.slice(i, j)) }); i = j; continue; }
      if (SUP[ch]) { let v = ''; while (i < s.length && SUP[s[i]]) v += SUP[s[i++]]; out.push({ t: 'sup', v: parseInt(v, 10) }); continue; }
      if (ch === 'x' || ch === 'X' || ch === 'y' || ch === 'Y') { out.push({ t: 'var', v: ch.toLowerCase() }); i++; continue; }
      if ('+-*/^()='.includes(ch)) { out.push({ t: ch }); i++; continue; }
      throw new Error(`Unexpected character "${ch}". Use x, y, numbers, + − * / ^ and parentheses.`);
    }
    return out;
  }

  /* ---- recursive-descent parser ---- */
  function parseSide(toks) {
    let pos = 0;
    const peek = () => toks[pos], next = () => toks[pos++];
    const startsAtom = (tk) => tk && (tk.t === 'num' || tk.t === 'var' || tk.t === '(');
    function expr() {
      let P = term();
      while (peek() && (peek().t === '+' || peek().t === '-')) { const op = next().t; P = addP(P, term(), op === '-' ? -1 : 1); }
      return P;
    }
    function term() {
      let P = unary();
      for (;;) {
        const tk = peek();
        if (tk && tk.t === '*') { next(); P = mulP(P, unary()); }
        else if (tk && tk.t === '/') {
          next(); const Q = unary();
          if (!isConst(Q)) throw new Error('You can only divide by a number.');
          const c = constOf(Q); if (c.n === ZERO) throw new Error('Division by zero.');
          P = mulP(P, constP(rat(c.d, c.n)));
        } else if (startsAtom(tk)) P = mulP(P, power());   // implicit multiplication: 2x, x(x-1), xy
        else return P;
      }
    }
    function unary() {
      const tk = peek();
      if (tk && tk.t === '-') { next(); return addP(new Map(), unary(), -1); }
      if (tk && tk.t === '+') { next(); return unary(); }
      return power();
    }
    function power() {
      let P = atom();
      for (;;) {
        const tk = peek();
        let e = null;
        if (tk && tk.t === 'sup') { next(); e = tk.v; }
        else if (tk && tk.t === '^') {
          next(); const n = next();
          if (!n || n.t !== 'num') throw new Error('An exponent must be a whole number, e.g. x^3.');
          e = Number(n.v);
        } else return P;
        if (e > 12) throw new Error('Exponent too large (at most 12).');
        P = powP(P, e);
      }
    }
    function atom() {
      const tk = next();
      if (!tk) throw new Error('The equation ends too early.');
      if (tk.t === 'num') return constP(rat(tk.v));
      if (tk.t === 'var') return new Map([[tk.v === 'x' ? key(1, 0) : key(0, 1), rat(ONE)]]);
      if (tk.t === '(') {
        const P = expr();
        if (!peek() || peek().t !== ')') throw new Error('Missing ")".');
        next(); return P;
      }
      throw new Error(`Unexpected "${tk.t === 'sup' ? 'exponent' : tk.t}".`);
    }
    const P = expr();
    if (pos < toks.length) throw new Error(`Could not read the equation near "${toks[pos].t === 'num' ? toks[pos].v : toks[pos].t === 'var' ? toks[pos].v : toks[pos].t}".`);
    return P;
  }

  function parseWeierstrass(str) {
    const toks = tokenize(str);
    if (!toks.length) throw new Error('Type an equation, e.g. y^2 + xy = x^3 - x + 1.');
    const eqs = toks.filter((t) => t.t === '=').length;
    if (eqs !== 1) throw new Error('Write the equation with exactly one "=" sign.');
    const k = toks.findIndex((t) => t.t === '=');
    if (k === 0 || k === toks.length - 1) throw new Error('Both sides of "=" must be non-empty.');
    const L = addP(parseSide(toks.slice(0, k)), parseSide(toks.slice(k + 1)), -1);   // L = 0
    const c = (i, j) => L.get(key(i, j)) || rat(ZERO);
    const lead = c(0, 2);
    if (lead.n === ZERO) throw new Error('A Weierstrass equation needs a y² term.');
    if (c(3, 0).n === ZERO) throw new Error('A Weierstrass equation needs an x³ term.');
    if (qadd(c(3, 0), lead).n !== ZERO) throw new Error('The y² and x³ terms must have the same coefficient on opposite sides, as in y² + … = x³ + ….');
    const allowed = new Set(['0,2', '1,1', '0,1', '3,0', '2,0', '1,0', '0,0']);
    for (const kk of L.keys()) if (!allowed.has(kk)) {
      const [i, j] = kk.split(',').map(Number);
      const mon = (i ? 'x' + (i > 1 ? '^' + i : '') : '') + (j ? 'y' + (j > 1 ? '^' + j : '') : '');
      throw new Error(`The term ${mon} is not allowed: the form is y² + a1xy + a3y = x³ + a2x² + a4x + a6.`);
    }
    const inv = rat(lead.d, lead.n);   // normalise y² coefficient to 1
    const norm = (q) => qmul(q, inv);
    return [norm(c(1, 1)), qneg(norm(c(2, 0))), norm(c(0, 1)), qneg(norm(c(1, 0))), qneg(norm(c(0, 0)))];
  }

  const api = { parseWeierstrass };
  root.TateEq = api;
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
})(typeof window !== 'undefined' ? window : globalThis);
