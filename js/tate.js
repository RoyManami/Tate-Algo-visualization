/* tate.js — Tate's algorithm (Silverman, Advanced Topics, IV §9, Algorithm 9.4)
 * with a step-by-step trace.  Input: Weierstrass coefficients over Q, a prime p.
 * Output: Kodaira type, m, f_p, c_p, minimal model, and a trace whose entries
 * reference blow-up "stages" (pictures) built by fibers.js.
 */
(function (root) {
  'use strict';
  const A = root.TateArith || (typeof require === 'function' ? require('./arith.js') : null);
  const { ZERO, ONE, TWO, mod, invmod, val, pow, quadRoots, cubicRootCount, cubicMultipleRoot } = A;

  /* ---------- Weierstrass invariants & coordinate changes ---------- */
  function invariants([a1, a2, a3, a4, a6]) {
    const b2 = a1 * a1 + 4n * a2;
    const b4 = a1 * a3 + 2n * a4;
    const b6 = a3 * a3 + 4n * a6;
    const b8 = a1 * a1 * a6 + 4n * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4;
    const c4 = b2 * b2 - 24n * b4;
    const c6 = -b2 * b2 * b2 + 36n * b2 * b4 - 216n * b6;
    const disc = -b2 * b2 * b8 - 8n * b4 * b4 * b4 - 27n * b6 * b6 + 9n * b2 * b4 * b6;
    return { b2, b4, b6, b8, c4, c6, disc };
  }

  /** x = u^2 x' + r,  y = u^3 y' + s u^2 x' + t.  (u must divide exactly.) */
  function transform([a1, a2, a3, a4, a6], r, s, t, u = ONE) {
    const n1 = a1 + 2n * s;
    const n2 = a2 - s * a1 + 3n * r - s * s;
    const n3 = a3 + r * a1 + 2n * t;
    const n4 = a4 - s * a3 + 2n * r * a2 - (t + r * s) * a1 + 3n * r * r - 2n * s * t;
    const n6 = a6 + r * a4 + r * r * a2 + r * r * r - t * a3 - t * t - r * t * a1;
    const out = [[n1, 1], [n2, 2], [n3, 3], [n4, 4], [n6, 6]].map(([c, i]) => {
      const ui = u ** BigInt(i);
      if (c % ui !== ZERO) throw new Error('non-integral coordinate change');
      return c / ui;
    });
    return out;
  }

  /** compose [r1,s1,t1,u1] then [r2,s2,t2,u2] (u's are BigInt multipliers) */
  function compose(c1, c2) {
    const { r: r1, s: s1, t: t1, u: u1 } = c1, { r: r2, s: s2, t: t2, u: u2 } = c2;
    return { u: u1 * u2, r: r1 + u1 * u1 * r2, s: s1 + u1 * s2, t: t1 + u1 * u1 * s1 * r2 + u1 * u1 * u1 * t2 };
  }

  /** Make rational coefficients integral by x -> x/d^2, y -> y/d^3 (a_i -> d^i a_i). */
  function integralModel(rats) {
    let d = ONE;
    // smallest-ish d: for each a_i = n/m need m | d^i. Use per-prime exponents.
    const dens = rats.map((q) => q.d);
    const weights = [1, 2, 3, 4, 6];
    const primeExp = new Map();
    dens.forEach((m, idx) => {
      if (m === ONE) return;
      const { factors } = A.factor(m);
      for (const [q, e] of factors) {
        const need = Math.ceil(e / weights[idx]);
        primeExp.set(q, Math.max(primeExp.get(q) || 0, need));
      }
    });
    for (const [q, e] of primeExp) d *= q ** BigInt(e);
    const ints = rats.map((q, i) => q.n * (d ** BigInt(weights[i])) / q.d);
    return { ints, d };
  }

  /* ---------- formatting helpers (HTML) ---------- */
  const SUP = { '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹', '-': '⁻' };
  const sup = (n) => String(n).split('').map((c) => SUP[c] || c).join('');
  const vstr = (v) => (v === Infinity ? '∞' : String(v));
  function polyStr(coeffs, x) { // coeffs high→low, BigInt, already reduced
    const deg = coeffs.length - 1; const parts = [];
    coeffs.forEach((c, i) => {
      const e = deg - i; if (c === ZERO) return;
      const mon = e === 0 ? '' : (e === 1 ? x : x + sup(e));
      const cs = (c === ONE && e > 0) ? '' : c.toString();
      parts.push(cs + mon);
    });
    return parts.length ? parts.join(' + ') : '0';
  }
  const modelStr = (a) => '[' + a.map(String).join(', ') + ']';
  function eqnStr([a1, a2, a3, a4, a6]) {
    const term = (c, mon, first) => {
      if (c === ZERO) return '';
      const neg = c < ZERO, m = neg ? -c : c;
      const body = (m === ONE && mon) ? mon : m.toString() + mon;
      return (first ? (neg ? '−' : '') : (neg ? ' − ' : ' + ')) + body;
    };
    const lhs = 'y²' + term(a1, 'xy', false) + term(a3, 'y', false);
    let rhs = 'x³' + term(a2, 'x²', false) + term(a4, 'x', false) + term(a6, '', false);
    return lhs + ' = ' + rhs;
  }

  /** human-readable substitution text, omitting zero terms */
  function substText(r, s, t) {
    const parts = [];
    if (r !== ZERO) parts.push(`x ↦ x ${r < ZERO ? '− ' + (-r) : '+ ' + r}`);
    if (s !== ZERO || t !== ZERO) {
      let y = 'y ↦ y';
      if (s !== ZERO) y += ` ${s < ZERO ? '−' : '+'} ${s < ZERO ? -s : s === ONE ? '' : s}x`;
      if (t !== ZERO) y += ` ${t < ZERO ? '− ' + (-t) : '+ ' + t}`;
      parts.push(y);
    }
    return parts.join(', ');
  }

  /* ---------- Tate's algorithm ---------- */
  const KODAIRA_INFO = {
    I0: { neron: 'a', m: () => 1 }, In: { neron: 'b', m: (n) => n }, II: { neron: 'c₁', m: () => 1 },
    III: { neron: 'c₂', m: () => 2 }, IV: { neron: 'c₃', m: () => 3 }, I0s: { neron: 'c₄', m: () => 5 },
    Ins: { neron: 'c₅', m: (n) => 5 + n }, IVs: { neron: 'c₆', m: () => 7 }, IIIs: { neron: 'c₇', m: () => 8 },
    IIs: { neron: 'c₈', m: () => 9 },
  };
  function kodairaLabel(fam, n) {
    switch (fam) {
      case 'I0': return 'I₀'; case 'In': return 'I' + subs(n); case 'II': return 'II'; case 'III': return 'III';
      case 'IV': return 'IV'; case 'I0s': return 'I₀*'; case 'Ins': return 'I' + subs(n) + '*';
      case 'IVs': return 'IV*'; case 'IIIs': return 'III*'; case 'IIs': return 'II*';
    }
  }
  function subs(n) { const S = '₀₁₂₃₄₅₆₇₈₉'; return String(n).split('').map((c) => S[+c]).join(''); }
  function plainLabel(fam, n) {
    return { I0: 'I0', In: 'I' + n, II: 'II', III: 'III', IV: 'IV', I0s: 'I0*', Ins: 'I' + n + '*', IVs: 'IV*', IIIs: 'III*', IIs: 'II*' }[fam];
  }

  function componentGroup(fam, n) {
    switch (fam) {
      case 'I0': case 'II': case 'IIs': return '0';
      case 'In': return n === 1 ? '0' : 'ℤ/' + n + 'ℤ';
      case 'III': case 'IIIs': return 'ℤ/2ℤ';
      case 'IV': case 'IVs': return 'ℤ/3ℤ';
      case 'I0s': return '(ℤ/2ℤ)²';
      case 'Ins': return n % 2 === 0 ? '(ℤ/2ℤ)²' : 'ℤ/4ℤ';
    }
  }
  function componentGroupK(fam, n, c) {
    if (c === 1) return '0';
    if (fam === 'Ins' && c === 4) return n % 2 === 0 ? '(ℤ/2ℤ)²' : 'ℤ/4ℤ';
    if (fam === 'I0s' && c === 4) return '(ℤ/2ℤ)²';
    return 'ℤ/' + c + 'ℤ';
  }

  /**
   * Run Tate's algorithm.
   * @param {Array} ainvsRat  five rationals {n,d} (or BigInts)
   * @param {BigInt} p prime
   */
  function tate(ainvsRat, p) {
    const rats = ainvsRat.map((q) => (typeof q === 'bigint' ? { n: q, d: ONE } : q));
    const trace = [];
    let pic = 'W0';
    const push = (e) => { e.id = trace.length; if (e.pic) pic = e.pic; else e.pic = pic; trace.push(e); return e; };
    const v = (x) => val(x, p);
    const P = 'p';        // display name of the uniformizer π = p
    const pS = p.toString();
    if (!A.isProbablePrime(p)) throw new Error(p + ' is not prime');
    const inv2 = p === TWO ? null : invmod(2n, p);

    // ---- Step 0: integral model ----
    const { ints, d } = integralModel(rats);
    let a = ints;
    if (A.isProbablePrime(p) === false) throw new Error(pS + ' is not prime');
    const discCheck = invariants(a).disc;
    if (discCheck === ZERO) throw new Error('The discriminant is 0: this Weierstrass equation is singular, so it does not define an elliptic curve.');
    const anyDen = rats.some((q) => q.d !== ONE);
    push({
      step: '0', title: anyDen ? 'Make the equation integral' : 'Start: integral Weierstrass equation',
      text: anyDen
        ? `The coefficients have denominators, so substitute x = x′/${d}², y = y′/${d}³ (aᵢ ↦ ${d}ⁱ·aᵢ). This gives an equation with coefficients in ℤ ⊂ ℤ<sub>${pS}</sub>.`
        : `All coefficients aᵢ are integers, hence in R = ℤ<sub>${pS}</sub>, with uniformizer π = ${pS}. The special fiber of the Weierstrass model W is the reduction of the equation mod ${pS}.`,
      model: a.slice(), pic: 'W0',
    });

    let total = { r: ZERO, s: ZERO, t: ZERO, u: ONE }; // from integral model to current
    const change = (r, s, t, u = ONE) => {
      a = transform(a, r, s, t, u);
      total = compose(total, { r, s, t, u });
      return { r, s, t, u };
    };

    let rounds = 0;
    for (; ;) {
      const I = invariants(a);
      const vD = v(I.disc);
      const res = (fam, n, extra) => finish(fam, n, vD, extra);

      // ---- Step 1 ----
      if (vD === 0) {
        push({ step: '1', title: 'Step 1: is the reduction smooth?', tests: [['v(Δ)', 0]],
          text: `${pS} ∤ Δ, so the reduction Ẽ is an elliptic curve over <span class="Fp">F</span><sub>${pS}</sub>: good reduction. W is already smooth over R, so it is the minimal proper regular model.`,
          verdict: 'Type I₀', model: a.slice(), pic: 'final' });
        return res('I0', 0, { c: 1, f: 0 });
      }
      push({ step: '1', title: 'Step 1: is the reduction smooth?', tests: [['v(Δ)', vD]],
        text: `${pS} | Δ, so the reduced cubic Ẽ has a singular point. Continue.`, model: a.slice() });

      // ---- Step 2: move singular point to (0,0) ----
      const [x0, y0] = singularPoint(a, I, p);
      const ch2 = change(x0, ZERO, y0);
      const I2 = invariants(a);
      assert(v(a[2]) >= 1 && v(a[3]) >= 1 && v(a[4]) >= 1, 'singular point not moved to origin');
      const vb2 = v(I2.b2);
      push({ step: '2', title: 'Step 2: move the singular point to (0,0)',
        text: `The singular point of Ẽ is (${x0}, ${y0}) mod ${pS}. ` + (x0 === ZERO && y0 === ZERO ? `It is already at the origin, so ${P} | a₃, a₄, a₆. ` : `Substituting ${substText(x0, ZERO, y0)} moves it to (0, 0), so that ${P} | a₃, a₄, a₆. `) +
          `The tangent cone at (0,0) is y² + a₁xy − a₂x², with discriminant b₂.`,
        tests: [['v(a₃)', v(a[2])], ['v(a₄)', v(a[3])], ['v(a₆)', v(a[4])], ['v(b₂)', vb2]],
        change: ch2, model: a.slice() });
      if (vb2 === 0) {
        const qr = quadRoots(ONE, a[0], -a[1], p);
        const split = qr.count > 0;
        const n = vD;
        const c = split ? n : (n % 2 === 1 ? 1 : 2);
        push({ step: '2', title: 'Step 2: node ⇒ multiplicative reduction',
          text: `${pS} ∤ b₂, so the tangent cone has two distinct lines: Ẽ has a node, so the reduction is multiplicative, of type I<sub>n</sub> with n = v(Δ) = ${n}. ` +
            `The tangent directions are the roots of T² + a₁T − a₂ ≡ ${polyStr([ONE, mod(a[0], p), mod(-a[1], p)], 'T')} (mod ${pS}). ` +
            (split ? `They lie in <span class="Fp">F</span><sub>${pS}</sub>: <b>split</b> multiplicative reduction, c = n = ${n}.`
              : `They are conjugate over <span class="Fp">F</span><sub>${pS}²</sub>: <b>non-split</b> multiplicative reduction, c = ${c} (n ${n % 2 ? 'odd' : 'even'}).`) +
            (n === 1 ? ' Since v(Δ) = 1, W is already regular (Lemma 9.5a).' : ` W has an A<sub>${n - 1}</sub> surface singularity at the node, resolved by blow-ups (Silverman, Exercise 4.37).`),
          verdict: 'Type ' + kodairaLabel('In', n), model: a.slice(), pic: n === 1 ? 'final' : undefined });
        const nb = Math.ceil((n - 1) / 2);
        for (let k = 1; k <= nb; k++) {
          const last = k === nb;
          const left = n - 1 - 2 * k;
          push({ step: 'B', title: `Blow-up ${k} of ${nb}: blow up the singular point`,
            text: (k === 1 ? 'Blow up the node of the special fiber. ' : 'Blow up the remaining singular point. ') +
              (n - 1 - 2 * (k - 1) === 1
                ? 'An A₁ singularity is resolved by one blow-up whose exceptional curve is a single smooth rational curve meeting its two neighbours: the polygon closes up.'
                : `The exceptional divisor of an A<sub>${n - 1 - 2 * (k - 1)}</sub> point is two rational curves, inserted into the cycle` +
                (left > 0 ? `; they meet at a new A<sub>${left}</sub> singularity.` : ', meeting transversally at a regular point.')) +
              (last ? ` The model is now regular: the special fiber is an ${n}-gon of smooth rational curves.` : ''),
            pic: last ? 'final' : 'In-' + k });
        }
        return res('In', n, { c, f: 1, split });
      }

      // additive from here
      push({ step: '2', title: 'Step 2: cusp ⇒ additive reduction',
        text: `${pS} | b₂: the tangent cone is a double line, so Ẽ has a cusp and Ẽ<sub>ns</sub>(k) ≅ k⁺. The reduction is additive.`,
        model: a.slice() });

      // ---- Step 3 ----
      const va6 = v(a[4]);
      if (va6 < 2) {
        push({ step: '3', title: 'Step 3: test p² | a₆', tests: [['v(a₆)', va6]],
          text: `${pS}² ∤ a₆, so the maximal ideal (π, x, y) at the cusp is generated by x and y: W is regular (Lemma 9.5b). The special fiber is the cuspidal cubic itself.`,
          verdict: 'Type II', pic: 'final', model: a.slice() });
        return res('II', 0, { c: 1, f: vD });
      }
      push({ step: '3', title: 'Step 3: test p² | a₆', tests: [['v(a₆)', va6]],
        text: `${pS}² | a₆, so W is singular at the cusp (π, x, y). Silverman's proof now blows up this point: the special fiber of the blow-up is the strict transform of Ẽ together with a (possibly degenerate) conic.`,
        model: a.slice() });

      // ---- Step 4 ----
      const vb8 = v(I2.b8);
      if (vb8 < 3) {
        push({ step: '4', title: 'Step 4: test p³ | b₈', tests: [['v(b₈)', vb8]],
          text: `${pS}³ ∤ b₈ (equivalently ${pS}² ∤ a₄): the exceptional conic is non-singular. It meets the strict transform of Ẽ at a single point with multiplicity 2 (tangentially).`,
          verdict: 'Type III', pic: 'final', model: a.slice() });
        return res('III', 0, { c: 2, f: vD - 1 });
      }
      push({ step: '4', title: 'Step 4: test p³ | b₈', tests: [['v(b₈)', vb8]],
        text: `${pS}³ | b₈, so ${pS}² | a₄ and the exceptional conic degenerates into lines given by Y² + a₃,₁YZ − a₆,₂Z² = 0.`, model: a.slice() });

      // ---- Step 5 ----
      const vb6 = v(I2.b6);
      if (vb6 < 3) {
        const a31 = a[2] / p, a62 = a[4] / (p * p);
        const qr = quadRoots(ONE, a31, -a62, p);
        const c = qr.count > 0 ? 3 : 1;
        push({ step: '5', title: 'Step 5: test p³ | b₆', tests: [['v(b₆)', vb6]],
          text: `${pS}³ ∤ b₆: the quadratic Y² + a₃,₁Y − a₆,₂ ≡ ${polyStr([ONE, mod(a31, p), mod(-a62, p)], 'Y')} has distinct roots, so the conic is two distinct lines. Together with the strict transform of Ẽ we get three lines through one point. ` +
            (c === 3 ? `The roots lie in <span class="Fp">F</span><sub>${pS}</sub>, so all three components are defined over <span class="Fp">F</span><sub>${pS}</sub>: c = 3.` : `The roots are conjugate over <span class="Fp">F</span><sub>${pS}²</sub>, so the two new lines are swapped by Frobenius: c = 1.`),
          verdict: 'Type IV', pic: 'final', model: a.slice() });
        return res('IV', 0, { c, f: vD - 2, ivSplit: c === 3 });
      }
      push({ step: '5', title: 'Step 5: test p³ | b₆', tests: [['v(b₆)', vb6]],
        text: `${pS}³ | b₆: Y² + a₃,₁Y − a₆,₂ has a double root, so the conic is a double line. The blow-up's special fiber is the line Z = 0 (strict transform of Ẽ) plus the line Y = 0 counted twice; the model is singular all along the double line.`,
        model: a.slice(), pic: 'S1' });

      // ---- Step 6 ----
      let s6, t6;
      if (p === TWO) { s6 = mod(a[1], TWO); t6 = TWO * mod(a[4] / 4n, TWO); }
      else { s6 = mod(-a[0] * inv2, p); t6 = p * mod(-(a[2] / p) * inv2, p); }
      const ch6 = change(ZERO, s6, t6);
      assert(v(a[0]) >= 1 && v(a[1]) >= 1 && v(a[2]) >= 2 && v(a[3]) >= 2 && v(a[4]) >= 3, 'Step 6 normalisation failed');
      const b = a[1] / p, c6c = a[3] / (p * p), d6 = a[4] / (p * p * p);
      const bm = mod(b, p), cm = mod(c6c, p), dm = mod(d6, p);
      const discP = mod(bm * bm * cm * cm - 4n * cm ** 3n - 4n * bm ** 3n * dm - 27n * dm * dm + 18n * bm * cm * dm, p);
      const xP = mod(3n * cm - bm * bm, p);
      const Pstr = polyStr([ONE, bm, cm, dm], 'T');
      push({ step: '6', title: 'Step 6: normalise and blow up the double line',
        text: (s6 === ZERO && t6 === ZERO ? `Already ${P} | a₁, a₂;  ${P}² | a₃, a₄;  ${P}³ | a₆. ` : `Substitute ${substText(ZERO, s6, t6)}, so that ${P} | a₁, a₂;  ${P}² | a₃, a₄;  ${P}³ | a₆. `) +
          `Blowing up the double line (x = π x₁, y = π y₁) produces a new chart whose special fiber is cut out by ` +
          `P(T) = T³ + a₂,₁T² + a₄,₂T + a₆,₃ ≡ ${Pstr} (mod ${pS}).  Each root of P gives a component crossing the double line.`,
        change: ch6, model: a.slice(), tests: [['disc P mod p', discP === ZERO ? 0 : '≠0']] });

      if (discP !== ZERO) {
        const nr = cubicRootCount(bm, cm, dm, p);
        push({ step: '6', title: 'Step 6: P(T) has distinct roots',
          text: `P(T) has three distinct roots over <span class="Fp bar">F</span><sub>${pS}</sub>, so the blow-up consists of the double line with four simple lines crossing it: the identity component Z = 0 and one line per root. ` +
            `P has ${nr} root${nr === 1 ? '' : 's'} in <span class="Fp">F</span><sub>${pS}</sub>, so c = 1 + ${nr} = ${1 + nr}.`,
          verdict: 'Type I₀*', pic: 'final', model: a.slice() });
        return res('I0s', 0, { c: 1 + nr, f: vD - 4, rootsP: nr });
      }

      if (xP !== ZERO) {
        // ---- Step 7: double root ----
        const r0 = cubicMultipleRoot(bm, cm, dm, p, false);
        const ch7 = change(r0 * p, ZERO, ZERO);
        push({ step: '7', title: 'Step 7: P(T) has a simple and a double root',
          text: (r0 === ZERO ? `The double root is already T = 0. Now` : `Translate ${substText(r0 * p, ZERO, ZERO)} so the double root is T = 0. Now`) + ` ${P}² ∤ a₂, ${P}³ | a₄, ${P}⁴ | a₆. ` +
            `The simple root gives a simple line, the double root a new double line X₁ = 0, along which the model is still singular: a fiber of type I<sub>n</sub>* is emerging.`,
          change: ch7, model: a.slice(), pic: 'Ins-1' });
        let ix = 3, iy = 3, mx = p * p, my = p * p, cfin = 0, blow = 1;
        for (let guard = 0; guard < 100000; guard++) {
          let xa2 = a[1] / p, xa3 = a[2] / my, xa4 = a[3] / (p * mx), xa6 = a[4] / (mx * my);
          let q = quadRoots(ONE, xa3, -xa6, p);
          const qs1 = polyStr([ONE, mod(xa3, p), mod(-xa6, p)], 'Y');
          const lab1 = `Y² + a₃,${subs(iy - 1)}Y − a₆,${subs(ix + iy - 2)}`;
          if (q.distinct) {
            cfin = q.count > 0 ? 4 : 2;
            push({ step: '7', title: `Step 7 (subprocedure): ${lab1} has distinct roots`,
              text: `${lab1} ≡ ${qs1} (mod ${pS}) has distinct roots: the last double line is crossed by two simple lines. ` +
                (cfin === 4 ? `Both roots lie in <span class="Fp">F</span><sub>${pS}</sub>: c = 4.` : `The roots are conjugate, so Frobenius swaps the two far simple components: c = 2.`),
              verdict: 'Type ' + kodairaLabel('Ins', ix + iy - 5), pic: 'final', model: a.slice() });
            break;
          }
          const t = my * (p === TWO ? mod(xa6, TWO) : mod(-xa3 * inv2, p));
          change(ZERO, ZERO, t); my *= p; iy++; blow++;
          push({ step: '7', title: `Step 7 (subprocedure): ${lab1} has a double root`,
            text: `${lab1} ≡ ${qs1} (mod ${pS}) has a double root: ${t === ZERO ? 'it is already at 0;' : 'translate ' + substText(ZERO, ZERO, t) + ' to move it to 0 and'} blow up the new double line. Another double component appears in the chain.`,
            model: a.slice(), change: { r: ZERO, s: ZERO, t, u: ONE }, pic: 'Ins-' + blow });
          xa2 = a[1] / p; xa3 = a[2] / my; xa4 = a[3] / (p * mx); xa6 = a[4] / (mx * my);
          q = quadRoots(xa2, xa4, xa6, p);
          const qs2 = polyStr([mod(xa2, p), mod(xa4, p), mod(xa6, p)], 'X');
          const lab2 = `a₂,₁X² + a₄,${subs(ix)}X + a₆,${subs(ix + iy - 2)}`;
          if (q.distinct) {
            cfin = q.count > 0 ? 4 : 2;
            push({ step: '7', title: `Step 7 (subprocedure): ${lab2} has distinct roots`,
              text: `${lab2} ≡ ${qs2} (mod ${pS}) has distinct roots: the chain ends with two simple lines. ` +
                (cfin === 4 ? `Both roots lie in <span class="Fp">F</span><sub>${pS}</sub>: c = 4.` : `The roots are conjugate, so Frobenius swaps the two far simple components: c = 2.`),
              verdict: 'Type ' + kodairaLabel('Ins', ix + iy - 5), pic: 'final', model: a.slice() });
            break;
          }
          const r = mx * (p === TWO ? mod(xa6 * xa2, TWO) : mod(-xa4 * invmod(2n * xa2, p), p));
          change(r, ZERO, ZERO); mx *= p; ix++; blow++;
          push({ step: '7', title: `Step 7 (subprocedure): ${lab2} has a double root`,
            text: `${lab2} ≡ ${qs2} (mod ${pS}) has a double root: ${r === ZERO ? 'it is already at 0;' : 'translate ' + substText(r, ZERO, ZERO) + ' and'} blow up the new double line. The chain of double components grows by one.`,
            model: a.slice(), change: { r, s: ZERO, t: ZERO, u: ONE }, pic: 'Ins-' + blow });
        }
        const n = ix + iy - 5;
        return res('Ins', n, { c: cfin, f: vD - 4 - n });
      }

      // ---- Step 8: triple root ----
      const r8 = cubicMultipleRoot(bm, cm, dm, p, true);
      const ch8 = change(r8 * p, ZERO, ZERO);
      const x3 = a[2] / (p * p), x6 = a[4] / (p ** 4n);
      const q8 = quadRoots(ONE, x3, -x6, p);
      const qs8 = polyStr([ONE, mod(x3, p), mod(-x6, p)], 'Y');
      push({ step: '8', title: 'Step 8: P(T) has a triple root',
        text: (r8 === ZERO ? `The triple root is already T = 0: now` : `Translate ${substText(r8 * p, ZERO, ZERO)} so the triple root is T = 0: now`) + ` ${P}² | a₂, ${P}³ | a₄, ${P}⁴ | a₆, and the new chart's special fiber is the triple line X₁³ = 0. ` +
          `The model is singular at the points of that line where Y² + a₃,₂Y − a₆,₄ ≡ ${qs8} vanishes.`,
        change: ch8, model: a.slice(), pic: 'T3' });
      if (q8.distinct) {
        const c = q8.count > 0 ? 3 : 1;
        push({ step: '8', title: 'Step 8: Y² + a₃,₂Y − a₆,₄ has distinct roots',
          text: `Two distinct singular points on the triple line. Blowing up each one produces a component of multiplicity 2 and one of multiplicity 1. ` +
            (c === 3 ? `The roots lie in <span class="Fp">F</span><sub>${pS}</sub>: c = 3.` : `The roots are conjugate, so Frobenius swaps the two new arms: c = 1.`),
          verdict: 'Type IV*', pic: 'final', model: a.slice() });
        return res('IVs', 0, { c, f: vD - 6, ivSplit: c === 3 });
      }
      // ---- Step 9 ----
      const t9 = p * p * (p === TWO ? mod(x6, TWO) : mod(-x3 * inv2, p));
      const ch9 = change(ZERO, ZERO, t9);
      const va4 = v(a[3]);
      push({ step: '9', title: 'Step 9: double root — blow up the point',
        text: `Y² + a₃,₂Y − a₆,₄ ≡ ${qs8} has a double root. ${t9 === ZERO ? 'It is already at Y = 0, so' : 'Translate ' + substText(ZERO, ZERO, t9) + ' so that'} ${P}³ | a₃, ${P}⁵ | a₆, and blow up the single singular point on the triple line. ` +
          `A component of multiplicity 2 appears; the model is still singular where it meets the triple line, and blowing up there gives a component of multiplicity 4.`,
        change: ch9, model: a.slice(), tests: [['v(a₄)', va4]], pic: 'Q2' });
      if (va4 < 4) {
        push({ step: '9', title: 'Step 9: p⁴ ∤ a₄',
          text: `${pS}⁴ ∤ a₄, so after the second blow-up the model is regular where the multiplicity-4 component meets the multiplicity-2 one: a chain 1–2–3–4 with a 2 attached. ` +
            `Resolving the remaining singular point produces the second arm 3–2–1.`,
          verdict: 'Type III*', pic: 'Q4', model: a.slice() });
        push({ step: 'B', title: 'Remaining blow-ups',
          text: 'Blowing up the last singular point (Silverman leaves this to the reader) completes the extended Ẽ₇ configuration.', pic: 'final' });
        return res('IIIs', 0, { c: 2, f: vD - 7 });
      }
      // ---- Step 10 ----
      const va6b = v(a[4]);
      if (va6b < 6) {
        push({ step: '10', title: 'Step 10: p⁴ | a₄, test p⁶ | a₆', tests: [['v(a₄)', va4], ['v(a₆)', va6b]],
          text: `${pS}⁴ | a₄, so after the second blow-up the model is still singular where the multiplicity-4 component meets the multiplicity-2 one. ${pS}⁶ ∤ a₆, so the equation is minimal.`,
          pic: 'Q4', model: a.slice() });
        push({ step: 'B', title: 'Blow-up: a component of multiplicity 5',
          text: `Blowing up that point produces a component of multiplicity 5. Because ${pS}⁶ ∤ a₆ the new chart is regular where it meets the earlier curves, and a multiplicity-5 component occurs only in type II*.`,
          verdict: 'Type II*', pic: 'Q5' });
        return res('IIs', 0, { c: 1, f: vD - 8 });
      }
      // ---- Step 11 ----
      change(ZERO, ZERO, ZERO, p);
      rounds++;
      push({ step: '11', title: 'Step 11: the equation was not minimal',
        text: `${pS}ⁱ | aᵢ for all i (v(a₆) ≥ 6). Substitute (x, y) = (${pS}²x′, ${pS}³y′), dividing aᵢ by ${pS}ⁱ and Δ by ${pS}¹². Restart at Step 1 with the smaller equation.`,
        model: a.slice(), change: { r: ZERO, s: ZERO, t: ZERO, u: p }, tests: [['v(a₄)', va4], ['v(a₆)', va6b]], pic: 'W0' });
    }

    function finish(fam, n, vD, extra) {
      const I = invariants(a);
      // pictures drawn before the last Step 11 belong to a non-minimal equation
      let last11 = -1; trace.forEach((e, i) => { if (e.step === '11') last11 = i; });
      for (let i = 0; i < last11; i++) trace[i].pic = 'Wnm';
      const m = KODAIRA_INFO[fam].m(n);
      const out = {
        p, family: fam, n, kodaira: kodairaLabel(fam, n), kodairaPlain: plainLabel(fam, n),
        neron: fam === 'In' ? 'b' + subs(n) : (fam === 'Ins' ? 'c₅,' + subs(n) : KODAIRA_INFO[fam].neron),
        m, vD, f: extra.f, c: extra.c, split: extra.split, rootsP: extra.rootsP, ivSplit: extra.ivSplit,
        reduction: fam === 'I0' ? 'good' : (fam === 'In' ? (extra.split ? 'split multiplicative' : 'non-split multiplicative') : 'additive'),
        minimalModel: a.slice(), integralModel: ints, scale: d, change: total, rounds,
        invariants: I,
        componentGroup: componentGroup(fam, n), componentGroupK: componentGroupK(fam, n, extra.c),
        nsGroup: fam === 'I0' ? 'Ẽ(<span class="Fp">F</span><sub>p</sub>)' : (fam === 'In' ? (extra.split ? '<span class="Fp">F</span><sub>p</sub><sup>*</sup>' : 'ker(N : <span class="Fp">F</span><sub>p²</sub><sup>*</sup> → <span class="Fp">F</span><sub>p</sub><sup>*</sup>)') : '<span class="Fp">F</span><sub>p</sub><sup>+</sup>'),
        trace,
      };
      // j-invariant valuation
      const vc4 = I.c4 === ZERO ? Infinity : v(I.c4);
      out.vj = I.c4 === ZERO ? Infinity : 3 * vc4 - vD;
      out.vc4 = vc4; out.vc6 = I.c6 === ZERO ? Infinity : v(I.c6);
      assert(out.f === out.vD + 1 - m || p === TWO || p === 3n || fam === 'I0', 'Ogg formula mismatch');
      push({ step: 'R', title: 'Result: ' + out.kodaira, kind: 'result',
        text: `Minimal proper regular model reached. Kodaira type ${out.kodaira} (Néron ${out.neron}), ${m} component${m > 1 ? 's' : ''} over <span class="Fp bar">F</span><sub>${pS}</sub>, ` +
          `conductor exponent f = ${out.f}, Tamagawa number c = ${out.c}. Ogg's formula: f = v(Δ<sub>min</sub>) + 1 − m = ${vD} + 1 − ${m} = ${vD + 1 - m}.`,
        pic: 'final', model: a.slice() });
      return out;
    }
  }

  function assert(c, msg) { if (!c) throw new Error('Internal check failed: ' + msg); }

  /** singular point of the reduced curve, as BigInt residues */
  function singularPoint(a, I, p) {
    const [a1, a2, a3, a4, a6] = a;
    if (p <= 3n) {
      for (let x = ZERO; x < p; x++) for (let y = ZERO; y < p; y++) {
        const F = y * y + a1 * x * y + a3 * y - x ** 3n - a2 * x * x - a4 * x - a6;
        const Fx = a1 * y - 3n * x * x - 2n * a2 * x - a4;
        const Fy = 2n * y + a1 * x + a3;
        if (mod(F, p) === ZERO && mod(Fx, p) === ZERO && mod(Fy, p) === ZERO) return [x, y];
      }
      throw new Error('singular point not found');
    }
    let x0;
    if (mod(I.c4, p) === ZERO) x0 = mod(-I.b2 * invmod(12n, p), p);
    else x0 = mod(-(I.c6 + I.b2 * I.c4) * invmod(12n * I.c4, p), p);
    const y0 = mod(-(a1 * x0 + a3) * invmod(2n, p), p);
    return [x0, y0];
  }

  const api = { tate, invariants, transform, compose, integralModel, eqnStr, modelStr, polyStr, kodairaLabel, subs, sup, vstr };
  root.Tate = api;
  if (typeof module === 'object' && module.exports) module.exports = api;
})(typeof window !== 'undefined' ? window : globalThis);
