/* fibers.js — schematic geometry of special fibers and their blow-up stages.
 * For a Tate result, build(result) returns { stages: {name: Stage}, orbits: [[id...]] }.
 * Stage = { comps: [Comp], marks: [{pos:[x,y]}], glow: [id], note }
 * Comp  = { id, mult, name, pts: [[x,y],...], shape3d: 'spindle'|'torus'|'pinched', loop?: [i0,i1] }
 * Coordinates are abstract (≈ unit scale); the renderer fits them to the view.
 */
(function (root) {
  'use strict';

  const lin = (x0, y0, x1, y1) => [[x0, y0], [x1, y1]];
  const add = (a, b) => [a[0] + b[0], a[1] + b[1]];
  const mul = (a, k) => [a[0] * k, a[1] * k];

  /* ---------- basic curves ---------- */
  function smoothCubic() {             // y^2 = x^3 - x + 1, one real branch
    const xr = -1.324718, pts = [], N = 90;
    for (let i = N; i >= 0; i--) { const s = i / N, x = xr + (1.75 - xr) * s * s; pts.push([x, Math.sqrt(Math.max(0, x * x * x - x + 1))]); }
    for (let i = 1; i <= N; i++) { const s = i / N, x = xr + (1.75 - xr) * s * s; pts.push([x, -Math.sqrt(Math.max(0, x * x * x - x + 1))]); }
    return pts.map(([x, y]) => [x * 0.9, y * 0.9]);
  }
  function nodalCubic() {              // y^2 = x^2(x+1) rotated: node at origin, loop hanging below
    const pts = []; const N = 160, T = 1.42; let i0 = 0, i1 = 0;
    for (let i = 0; i <= N; i++) {
      const t = -T + 2 * T * i / N;
      if (i0 === 0 && t >= -1) i0 = i;
      if (t <= 1) i1 = i;
      pts.push([1.25 * t * (t * t - 1), 1.25 * (t * t - 1)]);
    }
    return { pts, loop: [i0, i1] };
  }
  function cuspCubic() {               // y^2 = x^3 rotated: cusp at origin pointing up
    const pts = []; const N = 120, T = 1.25;
    for (let i = 0; i <= N; i++) { const t = -T + 2 * T * i / N; pts.push([1.3 * t * t * t, -1.3 * t * t]); }
    return pts;
  }
  function parabola(k) { const pts = []; for (let i = 0; i <= 60; i++) { const x = -1.7 + 3.4 * i / 60; pts.push([x, k * x * x]); } return pts; }

  /* ---------- tree-of-lines layout (for the * types) ----------
   * node: {id, mult, name, side?, children:[...] }.  The last child is the "main" child that
   * continues a staircase; other children go to the opposite side (unless all are leaves).
   */
  function layoutTree(rootNode, lenTable) {
    const out = new Map();
    const LEAF = 1.8;
    const lenOf = (n) => (lenTable && lenTable.get(n.id)) || n.len || (n.children && n.children.length ? 2.7 + 0.95 * (n.children.length - 1) : LEAF);
    function place(node, start, dir, depth) {
      const L = lenOf(node);
      const end = add(start, mul(dir, L));
      out.set(node.id, { node, start, end, dir, L, depth, pts: [start, end] });
      const kids = node.children || [];
      if (!kids.length) return;
      const allLeaves = kids.every((k) => !(k.children && k.children.length));
      const horiz = Math.abs(dir[0]) > 0.5;
      // staircase: horizontal parent -> main child goes up; vertical parent -> main child goes right
      const mainPerp = horiz ? [0, 1] : [1, 0];
      kids.forEach((k, i) => {
        const isMain = i === kids.length - 1;
        let param;
        if (kids.length === 1) param = 0.8;
        else if (isMain) param = 0.84;
        else param = 0.16 + (0.62 - 0.16) * (kids.length === 2 ? 0.5 : i / (kids.length - 2));
        if ((allLeaves && kids.length > 2) || node.spread) param = 0.14 + 0.72 * i / (kids.length - 1);
        let side = isMain || allLeaves ? 1 : -1;
        if (k.side) side = k.side;
        const cdir = mul(mainPerp, side);
        const cross = add(start, mul(dir, L * param));
        const isLeaf = !(k.children && k.children.length);
        const back = isLeaf ? 0.55 : 0.45;
        place(k, add(cross, mul(cdir, -back)), cdir, depth + 1);
        out.get(k.id).cross = cross;
      });
    }
    place(rootNode, [0, 0], [1, 0], 0);
    return out;
  }
  function treeComps(layout) {
    return [...layout.values()].map(({ node, pts }) => ({ id: node.id, mult: node.mult, name: node.name, pts: pts.map((p) => p.slice()) }));
  }
  function lengthsOf(layout) { const m = new Map(); for (const [id, v] of layout) m.set(id, v.L); return m; }

  const N = (id, mult, name, children, extra) => Object.assign({ id, mult, name, children: children || [] }, extra || {});

  /* ---------- names ---------- */
  const NAMES = {
    C0: 'Θ₀ — identity component (strict transform of the Weierstrass cubic)',
    D: 'double line Y = 0 (from the first blow-up)',
  };

  /* ---------- per-type stages ---------- */
  function build(res) {
    const fam = res.family, n = res.n;
    const stages = {};
    const orbits = [];

    // Weierstrass special fibre of the non-minimal equation (reduces to the cusp y^2 = x^3)
    stages.Wnm = { comps: [{ id: 'C0', mult: 1, name: 'reduction of the non-minimal equation: y² = x³', pts: cuspCubic() }], marks: [{ pos: [0, 0] }], note: 'non-minimal Weierstrass model' };

    if (fam === 'I0') {
      stages.W0 = stages.final = { comps: [{ id: 'C0', mult: 1, name: 'Ẽ — smooth cubic (genus 1)', pts: smoothCubic(), shape3d: 'torus' }], marks: [] };
      return { stages, orbits };
    }

    if (fam === 'In') {
      const nc = nodalCubic();
      const nodal = { id: 'C0', mult: 1, name: n === 1 ? 'Θ₀ — nodal cubic' : NAMES.C0, pts: nc.pts, loop: nc.loop, shape3d: 'pinched' };
      stages.W0 = { comps: [nodal], marks: n >= 2 ? [{ pos: [0, 0], label: 'A' + sub(n - 1) }] : [] };
      if (n === 1) { stages.final = stages.W0; return { stages, orbits }; }
      const nb = Math.ceil((n - 1) / 2);
      for (let k = 1; k <= nb; k++) {
        const ids = ['C0'];
        for (let j = 1; j <= k; j++) ids.push('E' + j + 'a');
        const last = k === nb && n % 2 === 0;
        if (last) ids.pop();
        if (last) ids.push('E' + k);
        for (let j = (last ? k - 1 : k); j >= 1; j--) ids.push('E' + j + 'b');
        const remaining = n - 1 - 2 * k;
        const st = polygon(ids, remaining > 0 ? remaining : 0);
        stages[k === nb ? 'final' : 'In-' + k] = st;
      }
      if (!res.split) {
        for (let j = 1; j <= nb; j++) if (!(j === nb && n % 2 === 0)) orbits.push(['E' + j + 'a', 'E' + j + 'b']);
      }
      return { stages, orbits };
    }

    const cusp = { id: 'C0', mult: 1, name: fam === 'II' ? 'Θ₀ — cuspidal cubic' : NAMES.C0, pts: cuspCubic() };
    stages.W0 = { comps: [cusp], marks: fam === 'II' ? [] : [{ pos: [0, 0] }] };

    if (fam === 'II') { stages.final = stages.W0; return { stages, orbits }; }
    if (fam === 'III') {
      stages.final = { comps: [{ id: 'C0', mult: 1, name: NAMES.C0, pts: parabola(-0.55) }, { id: 'E', mult: 1, name: 'exceptional conic', pts: parabola(0.55) }], marks: [], center: [0, 0] };
      return { stages, orbits };
    }
    if (fam === 'IV') {
      const L = 1.8, ray = (deg) => { const r = deg * Math.PI / 180; return lin(-L * Math.cos(r), -L * Math.sin(r), L * Math.cos(r), L * Math.sin(r)); };
      stages.final = { comps: [{ id: 'C0', mult: 1, name: NAMES.C0, pts: ray(0) }, { id: 'E1', mult: 1, name: 'exceptional line 1', pts: ray(60) }, { id: 'E2', mult: 1, name: 'exceptional line 2', pts: ray(120) }], marks: [], center: [0, 0] };
      if (!res.ivSplit) orbits.push(['E1', 'E2']);
      return { stages, orbits };
    }

    /* ----- star types: trees of rational curves ----- */
    const C0 = (extra) => N('C0', 1, NAMES.C0, [], Object.assign({ side: -1 }, extra));
    let finalTree;
    if (fam === 'I0s') {
      finalTree = N('D', 2, NAMES.D, [C0({ side: 1 }), N('L1', 1, 'line x₁ = root 1 of P'), N('L2', 1, 'line x₁ = root 2 of P'), N('L3', 1, 'line x₁ = root 3 of P')]);
      const r = res.rootsP;
      if (r === 1) orbits.push(['L2', 'L3']); else if (r === 0) orbits.push(['L1', 'L2', 'L3']);
    } else if (fam === 'Ins') {
      finalTree = chainStar(n, true);
      if (res.c === 2) orbits.push(['F1', 'F2']);
    } else if (fam === 'IVs') {
      // root at the triple line T, three arms (2,1) like Figure 4.4
      finalTree = N('T', 3, 'triple line X₁ = 0', [
        N('D', 2, NAMES.D, [C0()], { side: 1 }),
        N('F2', 2, 'mult-2 curve from blowing up singular point 1', [N('F1', 1, 'mult-1 curve (point 1)', [], { side: -1 })], { side: 1 }),
        N('G2', 2, 'mult-2 curve from blowing up singular point 2', [N('G1', 1, 'mult-1 curve (point 2)')])], { len: 6, spread: true });
      if (!res.ivSplit) { orbits.push(['F2', 'G2']); orbits.push(['F1', 'G1']); }
    } else if (fam === 'IIIs') {
      finalTree = N('D', 2, NAMES.D, [C0(), N('T', 3, 'triple line X₁ = 0', [N('Q4', 4, 'multiplicity-4 component', [
        N('V2', 2, 'multiplicity-2 component', [], { side: -1 }),
        N('R3', 3, 'second arm: multiplicity 3', [N('R2', 2, 'second arm: multiplicity 2', [N('R1', 1, 'second arm: multiplicity 1')])])])])]);
    } else if (fam === 'IIs') {
      finalTree = N('D', 2, NAMES.D, [C0(), N('T', 3, 'triple line X₁ = 0', [N('Q4', 4, 'multiplicity-4 component', [N('P5', 5, 'multiplicity-5 component', [
        N('S6', 6, 'multiplicity-6 component', [N('V3', 3, 'multiplicity-3 component', [], { side: -1 }),
          N('W4', 4, 'multiplicity-4 component', [N('Z2', 2, 'multiplicity-2 component')])])])])])]);
    }
    const finalLayout = layoutTree(finalTree);
    const LEN = lengthsOf(finalLayout);
    stages.final = { comps: treeComps(finalLayout), marks: [] };
    const crossOf = (id) => finalLayout.get(id).cross;

    // Stage S1: after blowing up the cusp: C0 and the double line D (singular along D)
    stages.S1 = stageFrom(N('D', 2, NAMES.D, [C0()]), LEN, { glow: ['D'], center: [0, 0] });

    if (fam === 'I0s') return { stages, orbits };

    if (fam === 'Ins') {
      for (let k = 1; k <= n; k++) {
        const t = chainStar(k, false);
        stages['Ins-' + k] = stageFrom(t, LEN, { glow: ['E' + k] });
      }
      return { stages, orbits };
    }

    // T3: triple line, with 1 or 2 singular points
    const T3 = N('D', 2, NAMES.D, [C0(), N('T', 3, 'triple line X₁ = 0')]);
    if (fam === 'IVs') {
      stages.T3 = stageFrom(N('T', 3, 'triple line X₁ = 0', [N('D', 2, NAMES.D, [C0()], { side: 1 }), N('_a', 0, '', []), N('_b', 0, '', [])], { spread: true }), LEN,
        { marks: [crossOf('F2'), crossOf('G2')], hide: ['_a', '_b'] });
      return { stages, orbits };
    }
    const tail = fam === 'IIIs' ? 'V2' : 'Z2';
    const tailNode = (extra) => N(tail, 2, 'multiplicity-2 component', [], extra);
    stages.T3 = stageFrom(T3, LEN, { marks: [crossOf('Q4')] });
    stages.Q2 = stageFrom(N('D', 2, NAMES.D, [C0(), N('T', 3, 'triple line X₁ = 0', [tailNode()])]), LEN, { marksAtCross: [tail] });
    if (fam === 'IIIs') {
      stages.Q4 = stageFrom(N('D', 2, NAMES.D, [C0(), N('T', 3, 'triple line X₁ = 0', [N('Q4', 4, 'multiplicity-4 component', [tailNode({ side: -1 }), N('_ph', 0, '', [])])])]), LEN, { marks: [crossOf('R3')], hide: ['_ph'] });
    } else {
      stages.Q4 = stageFrom(N('D', 2, NAMES.D, [C0(), N('T', 3, 'triple line X₁ = 0', [N('Q4', 4, 'multiplicity-4 component', [tailNode()])])]), LEN, { marksAtCross: [tail] });
      stages.Q5 = stageFrom(N('D', 2, NAMES.D, [C0(), N('T', 3, 'triple line X₁ = 0', [N('Q4', 4, 'multiplicity-4 component', [N('P5', 5, 'multiplicity-5 component', [tailNode()])])])]), LEN, { marksAtCross: [tail] });
    }
    return { stages, orbits };
  }

  function chainStar(k, closed) {
    // D = E0 root, children C0, L (simple root of P), and chain E1..Ek; if closed, Ek gets F1,F2
    let last = closed ? N('E' + k, 2, 'double component E' + sub(k), [N('F1', 1, 'far simple component 1'), N('F2', 1, 'far simple component 2')])
      : N('E' + k, 2, 'double line E' + sub(k) + ' (still singular)');
    for (let j = k - 1; j >= 1; j--) last = N('E' + j, 2, 'double component E' + sub(j), [last]);
    return N('D', 2, NAMES.D, [N('C0', 1, NAMES.C0, [], { side: -1 }), N('L', 1, 'line from the simple root of P', [], { side: -1 }), last]);
  }

  function stageFrom(tree, LEN, opts) {
    const lay = layoutTree(tree, LEN);
    const hide = new Set(opts.hide || []);
    const comps = treeComps(lay).filter((c) => !hide.has(c.id));
    const marks = (opts.marks || []).map((p) => ({ pos: p }));
    for (const id of opts.marksAtCross || []) marks.push({ pos: lay.get(id).cross });
    return { comps, marks, glow: opts.glow || [], center: opts.center };
  }

  function polygon(ids, singular) {
    const k = ids.length, R = 1.55, comps = [];
    if (k === 2) {
      // lens: two arcs meeting at (±R, 0)
      const arc = (sgn) => { const pts = []; for (let i = 0; i <= 50; i++) { const t = -1.18 + 2.36 * i / 50; pts.push([R * t, sgn * 0.9 * (1 - t * t)]); } return pts; };
      comps.push({ id: ids[0], mult: 1, pts: arc(-1) }, { id: ids[1], mult: 1, pts: arc(1) });
      return { comps, marks: [] };
    }
    const vert = (j) => { const ang = -Math.PI / 2 - Math.PI / k + 2 * Math.PI * j / k; return [R * Math.cos(ang), R * Math.sin(ang)]; };
    for (let j = 0; j < k; j++) {
      const a = vert(j), b = vert(j + 1), e = 0.2;
      comps.push({ id: ids[j], mult: 1, pts: [[a[0] + (a[0] - b[0]) * e, a[1] + (a[1] - b[1]) * e], [b[0] + (b[0] - a[0]) * e, b[1] + (b[1] - a[1]) * e]] });
    }
    // the singular point sits between the two newest exceptional curves
    const marks = singular > 0 ? [{ pos: vertexBetween(ids, vert), label: 'A' + sub(singular) }] : [];
    return { comps, marks };
  }
  function vertexBetween(ids, vert) {
    // vertex shared by the last 'a' side and the first 'b' side
    let ia = -1; ids.forEach((id, i) => { if (/a$/.test(id)) ia = i; });
    return vert(ia + 1);
  }

  function sub(n) { const S = '₀₁₂₃₄₅₆₇₈₉'; return String(n).split('').map((c) => S[+c]).join(''); }

  /** names for components that lack one */
  function decorate(stage) {
    for (const c of stage.comps) {
      if (!c.name) {
        if (c.id === 'C0') c.name = NAMES.C0;
        else if (/^E\d+[ab]?$/.test(c.id)) c.name = 'exceptional curve ' + c.id.replace(/\d+/, (d) => sub(d));
        else c.name = c.id;
      }
    }
    return stage;
  }

  const api = {
    build(res) { const b = build(res); for (const k in b.stages) decorate(b.stages[k]); return b; },
  };
  root.TateFibers = api;
  if (typeof module === 'object' && module.exports) module.exports = api;
})(typeof window !== 'undefined' ? window : globalThis);
