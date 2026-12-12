/* morph.js — animated transitions between blow-up stages (shared by the 2D and 3D views).
 * Components are matched by id: persisting ones interpolate their (arc-length resampled)
 * polylines, new ones grow out of the blown-up locus, vanished ones shrink away.
 */
(function (root) {
  'use strict';
  const M = 96;

  function resample(pts, m = M) {
    const n = pts.length;
    if (n === 1) return Array.from({ length: m }, () => pts[0].slice());
    const cum = [0];
    for (let i = 1; i < n; i++) cum.push(cum[i - 1] + Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]));
    const L = cum[n - 1] || 1, out = [];
    let j = 0;
    for (let k = 0; k < m; k++) {
      const s = L * k / (m - 1);
      while (j < n - 2 && cum[j + 1] < s) j++;
      const seg = cum[j + 1] - cum[j] || 1, u = Math.min(1, Math.max(0, (s - cum[j]) / seg));
      out.push([pts[j][0] + u * (pts[j + 1][0] - pts[j][0]), pts[j][1] + u * (pts[j + 1][1] - pts[j][1])]);
    }
    return out;
  }
  const lerp = (a, b, t) => a + (b - a) * t;
  const lerpPts = (A, B, t) => A.map((p, i) => [lerp(p[0], B[i][0], t), lerp(p[1], B[i][1], t)]);
  const ease = (t) => (t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2);

  function bboxOf(comps, marks) {
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (const c of comps) for (const [x, y] of c.pts) { x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); }
    for (const m of marks || []) { const [x, y] = m.pos; x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); }
    if (!isFinite(x0)) return [-1, -1, 1, 1];
    return [x0, y0, x1, y1];
  }
  function closestOnPolyline(pts, q) {
    let best = null, bd = Infinity;
    for (const p of pts) { const d = (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2; if (d < bd) { bd = d; best = p; } }
    return [best, bd];
  }

  class Morph {
    constructor() { this.from = null; this.to = null; this.t0 = 0; this.dur = 950; this.stageKey = null; }

    /** stage: from fibers.js; style(id) -> {color:[r,g,b], dashed, identity} */
    set(stage, style, animate = true, key = null) {
      const now = performance.now();
      const prev = this.to ? this.sample(now) : null;
      const target = {
        comps: stage.comps.map((c) => {
          const st = style(c.id, c);
          return {
            id: c.id, mult: c.mult, name: c.name, shape3d: c.shape3d || 'spindle',
            pts: resample(c.pts, c.pts.length === 2 ? 10 : M), loopPts: c.loop ? resample(c.pts.slice(c.loop[0], c.loop[1] + 1)) : null,
            color: st.color, dashed: !!st.dashed, glow: (stage.glow || []).includes(c.id), alpha: 1,
          };
        }),
        marks: (stage.marks || []).map((m) => ({ pos: m.pos.slice(), label: m.label || '', alpha: 1 })),
      };
      target.bbox = bboxOf(target.comps, target.marks);
      if (!prev || !animate || key === this.stageKey) {
        this.from = null; this.to = target; this.t0 = now - this.dur; this.stageKey = key;
        if (prev && key === this.stageKey) { this.to = target; }
        return;
      }
      this.stageKey = key;
      // growth sources: previous marks (blown-up points) and previously glowing curves
      const sources = [];
      for (const m of prev.marks) if (m.alpha > 0.5) sources.push([m.pos]);
      for (const c of prev.comps) if (c.glow) sources.push(c.pts);
      if (stage.center) sources.push([stage.center]);
      const prevById = new Map(prev.comps.map((c) => [c.id, c]));
      const from = { comps: [], marks: prev.marks.map((m) => Object.assign({}, m)), bbox: prev.bbox };
      for (const c of target.comps) {
        const p = prevById.get(c.id);
        if (p) { from.comps.push(Object.assign({}, c, { pts: p.pts.length === c.pts.length ? p.pts : resample(p.pts, c.pts.length), loopPts: p.loopPts && c.loopPts ? p.loopPts : c.loopPts, alpha: p.alpha, glow: p.glow })); continue; }
        // new component: collapse onto the point of c closest to a source
        let origin = null, bd = Infinity;
        for (const src of sources) for (const q of src) { const [pt, d] = closestOnPolyline(c.pts, q); if (d < bd) { bd = d; origin = pt; } }
        if (!origin) { const mid = c.pts[Math.floor(c.pts.length / 2)]; origin = mid; }
        from.comps.push(Object.assign({}, c, { pts: c.pts.map(() => origin.slice()), loopPts: c.loopPts ? c.loopPts.map(() => origin.slice()) : null, alpha: 0, glow: false }));
      }
      // vanishing components
      const tIds = new Set(target.comps.map((c) => c.id));
      target.vanish = [];
      for (const p of prev.comps) if (!tIds.has(p.id)) {
        const mid = p.pts[Math.floor(p.pts.length / 2)];
        from.comps.push(Object.assign({}, p));
        target.vanish.push(Object.assign({}, p, { pts: p.pts.map(() => mid.slice()), alpha: 0 }));
      }
      this.from = from; this.to = target; this.t0 = now;
    }

    animating(now = performance.now()) { return !!this.from && now - this.t0 < this.dur; }

    sample(now = performance.now()) {
      const to = this.to;
      if (!to) return null;
      const raw = Math.min(1, (now - this.t0) / this.dur);
      if (!this.from || raw >= 1) {
        return { comps: to.comps, marks: to.marks, bbox: to.bbox, t: 1 };
      }
      const t = ease(raw), from = this.from;
      const targets = to.comps.concat(to.vanish || []);
      const comps = from.comps.map((f, i) => {
        const g = targets[i];
        return Object.assign({}, g, {
          pts: lerpPts(f.pts, g.pts, t),
          loopPts: g.loopPts && f.loopPts ? lerpPts(f.loopPts, g.loopPts, t) : g.loopPts,
          alpha: lerp(f.alpha, g.alpha, t),
          glow: g.glow && t > 0.6,
        });
      });
      const marks = from.marks.map((m) => Object.assign({}, m, { alpha: m.alpha * (1 - Math.min(1, t * 2.5)) }))
        .concat(to.marks.map((m) => Object.assign({}, m, { alpha: Math.max(0, t * 2 - 1) })));
      const bbox = from.bbox.map((v, i) => lerp(v, to.bbox[i], t));
      return { comps, marks, bbox, t };
    }
  }

  root.TateMorph = { Morph, resample, bboxOf };
})(typeof window !== 'undefined' ? window : globalThis);
