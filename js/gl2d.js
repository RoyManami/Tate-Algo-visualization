/* gl2d.js — WebGL renderer for the 2D configuration pictures (Figure 4.4 style).
 * Thick polylines are extruded on the CPU into triangles (miter joins); dashes, glows
 * and pulsing singular-point markers are done in the fragment shader / with alpha.
 */
(function (root) {
  'use strict';

  const VS = `
    attribute vec2 a_pos; attribute vec4 a_col; attribute float a_dist; attribute float a_dash;
    uniform vec2 u_res;
    varying vec4 v_col; varying float v_dist; varying float v_dash;
    void main() {
      vec2 c = a_pos / u_res * 2.0 - 1.0;
      gl_Position = vec4(c.x, -c.y, 0.0, 1.0);
      v_col = a_col; v_dist = a_dist; v_dash = a_dash;
    }`;
  const FS = `
    precision mediump float;
    varying vec4 v_col; varying float v_dist; varying float v_dash;
    uniform float u_dpr;
    void main() {
      if (v_dash > 0.5 && mod(v_dist / u_dpr, 16.0) > 10.0) discard;
      gl_FragColor = vec4(v_col.rgb * v_col.a, v_col.a);
    }`;

  function compile(gl, type, src) {
    const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
    return s;
  }
  function program(gl, vs, fs) {
    const p = gl.createProgram();
    gl.attachShader(p, compile(gl, gl.VERTEX_SHADER, vs)); gl.attachShader(p, compile(gl, gl.FRAGMENT_SHADER, fs));
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p));
    return p;
  }

  class View2D {
    constructor(canvas, overlay, opts = {}) {
      this.canvas = canvas; this.overlay = overlay; this.opts = opts;
      const gl = canvas.getContext('webgl', { antialias: true, premultipliedAlpha: true, alpha: true, preserveDrawingBuffer: true });
      if (!gl) throw new Error('WebGL is not available in this browser.');
      this.gl = gl;
      this.prog = program(gl, VS, FS);
      this.buf = gl.createBuffer();
      this.loc = {
        pos: gl.getAttribLocation(this.prog, 'a_pos'), col: gl.getAttribLocation(this.prog, 'a_col'),
        dist: gl.getAttribLocation(this.prog, 'a_dist'), dash: gl.getAttribLocation(this.prog, 'a_dash'),
        res: gl.getUniformLocation(this.prog, 'u_res'), dpr: gl.getUniformLocation(this.prog, 'u_dpr'),
      };
      this.labels = []; this.hoverId = null; this.screenComps = [];
      canvas.addEventListener('mousemove', (e) => this.onHover(e));
      canvas.addEventListener('mouseleave', () => { this.hoverId = null; this.opts.onHover && this.opts.onHover(null); });
    }

    resize() {
      const dpr = Math.min(window.devicePixelRatio || 1, 2.5);
      const r = this.canvas.getBoundingClientRect();
      const w = Math.max(1, Math.round(r.width * dpr)), h = Math.max(1, Math.round(r.height * dpr));
      if (this.canvas.width !== w || this.canvas.height !== h) { this.canvas.width = w; this.canvas.height = h; }
      this.dpr = dpr; this.cssW = r.width; this.cssH = r.height;
    }

    /** world→screen (device px) transform fitting bbox */
    fit(bbox) {
      const pad = (this.opts.pad ?? 64) * this.dpr, W = this.canvas.width, H = this.canvas.height;
      const bw = Math.max(bbox[2] - bbox[0], 0.5), bh = Math.max(bbox[3] - bbox[1], 0.5);
      const s = Math.min((W - 2 * pad) / bw, (H - 2 * pad) / bh, (this.opts.maxScale || 190) * this.dpr);
      const cx = (bbox[0] + bbox[2]) / 2, cy = (bbox[1] + bbox[3]) / 2;
      return (p) => [W / 2 + (p[0] - cx) * s, H / 2 - (p[1] - cy) * s];
    }

    draw(sample, time) {
      this.resize();
      const gl = this.gl, dpr = this.dpr;
      gl.viewport(0, 0, this.canvas.width, this.canvas.height);
      gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT);
      if (!sample) { this.items = []; return; }
      const X = this.fit(sample.bbox);
      const V = [];
      const pulse = 0.5 + 0.5 * Math.sin(time / 260);
      this.screenComps = [];
      const comps = sample.comps.slice().sort((a, b) => b.mult - a.mult);
      // glows (singular locus)
      for (const c of comps) if (c.glow) {
        const pts = c.pts.map(X);
        stroke(V, pts, (10 + 6 * pulse) * dpr + width(c.mult) * dpr, [0.86, 0.2, 0.2, 0.22 * c.alpha], false);
      }
      for (const c of comps) {
        const pts = c.pts.map(X);
        this.screenComps.push({ id: c.id, pts, alpha: c.alpha });
        const hl = this.hoverId === c.id;
        const w = (width(c.mult) + (hl ? 2.2 : 0)) * dpr;
        if (hl) stroke(V, pts, w + 7 * dpr, [c.color[0], c.color[1], c.color[2], 0.18 * c.alpha], false);
        // white casing so crossings read clearly
        const K = this.casing || [0.985, 0.98, 0.97];
        stroke(V, pts, w + 3.2 * dpr, [K[0], K[1], K[2], 0.95 * c.alpha], false);
        stroke(V, pts, w, [c.color[0], c.color[1], c.color[2], c.alpha], c.dashed);
      }
      for (const m of sample.marks) {
        if (m.alpha <= 0.01) continue;
        const p = X(m.pos);
        disc(V, p, (9 + 7 * pulse) * dpr, [0.86, 0.18, 0.18, 0.18 * m.alpha]);
        disc(V, p, 5.2 * dpr, [0.86, 0.18, 0.18, 0.95 * m.alpha]);
        disc(V, p, 2.2 * dpr, [1, 1, 1, m.alpha]);
      }
      const data = new Float32Array(V);
      gl.useProgram(this.prog);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.buf);
      gl.bufferData(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
      const S = 8 * 4, L = this.loc;
      gl.enableVertexAttribArray(L.pos); gl.vertexAttribPointer(L.pos, 2, gl.FLOAT, false, S, 0);
      gl.enableVertexAttribArray(L.col); gl.vertexAttribPointer(L.col, 4, gl.FLOAT, false, S, 8);
      gl.enableVertexAttribArray(L.dist); gl.vertexAttribPointer(L.dist, 1, gl.FLOAT, false, S, 24);
      gl.enableVertexAttribArray(L.dash); gl.vertexAttribPointer(L.dash, 1, gl.FLOAT, false, S, 28);
      gl.uniform2f(L.res, this.canvas.width, this.canvas.height);
      gl.uniform1f(L.dpr, dpr);
      gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
      gl.drawArrays(gl.TRIANGLES, 0, data.length / 8);
      this.drawLabels(sample, X);
    }

    drawLabels(sample, X) {
      const showMult = sample.comps.some((c) => c.mult > 1);
      const items = [];
      if (showMult) for (const c of sample.comps) {
        if (c.alpha < 0.3) continue;
        const pts = c.pts.map(X), k = Math.floor(pts.length * 0.9);
        const a = pts[Math.max(0, k - 2)], b = pts[Math.min(pts.length - 1, k + 2)];
        let nx = -(b[1] - a[1]), ny = b[0] - a[0]; const nl = Math.hypot(nx, ny) || 1; nx /= nl; ny /= nl;
        if (ny > 0) { nx = -nx; ny = -ny; }   // keep badges on the upper side
        const off = (width(c.mult) / 2 + 11) * this.dpr;
        items.push({ cls: 'mult', text: String(c.mult), x: pts[k][0] + nx * off, y: pts[k][1] + ny * off, alpha: c.alpha, color: c.color });
      }
      for (const m of sample.marks) if (m.label && m.alpha > 0.2) {
        const p = X(m.pos); items.push({ cls: 'marklab', text: m.label, x: p[0] + 12 * this.dpr, y: p[1] - 12 * this.dpr, alpha: m.alpha });
      }
      this.items = items;
      while (this.labels.length < items.length) { const d = document.createElement('div'); this.overlay.appendChild(d); this.labels.push(d); }
      this.labels.forEach((d, i) => {
        const it = items[i];
        if (!it) { d.style.display = 'none'; return; }
        d.style.display = ''; d.className = 'lab ' + it.cls; d.textContent = it.text;
        d.style.transform = `translate(${it.x / this.dpr}px, ${it.y / this.dpr}px) translate(-50%, -50%)`;
        d.style.opacity = it.alpha;
        if (it.color) d.style.borderColor = rgb(it.color);
      });
    }

    onHover(e) {
      const r = this.canvas.getBoundingClientRect();
      const q = [(e.clientX - r.left) * this.dpr, (e.clientY - r.top) * this.dpr];
      let best = null, bd = 12 * this.dpr;
      for (const c of this.screenComps) {
        if (c.alpha < 0.5) continue;
        for (let i = 1; i < c.pts.length; i++) {
          const d = segDist(q, c.pts[i - 1], c.pts[i]);
          if (d < bd) { bd = d; best = c.id; }
        }
      }
      this.hoverId = best;
      this.opts.onHover && this.opts.onHover(best, e.clientX, e.clientY);
    }
  }

  const width = (m) => Math.min(2.4 + 1.25 * (m - 1), 9);
  const rgb = (c) => `rgb(${Math.round(c[0] * 255)},${Math.round(c[1] * 255)},${Math.round(c[2] * 255)})`;
  function segDist(p, a, b) {
    const dx = b[0] - a[0], dy = b[1] - a[1], L = dx * dx + dy * dy || 1;
    const t = Math.max(0, Math.min(1, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / L));
    return Math.hypot(p[0] - a[0] - t * dx, p[1] - a[1] - t * dy);
  }

  function vert(V, p, c, d, dash) { V.push(p[0], p[1], c[0], c[1], c[2], c[3], d, dash ? 1 : 0); }
  function stroke(V, pts, w, col, dashed) {
    const n = pts.length; if (n < 2) return;
    const hw = w / 2, nor = [], dist = [0];
    for (let i = 1; i < n; i++) dist.push(dist[i - 1] + Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]));
    for (let i = 0; i < n; i++) {
      const a = pts[Math.max(0, i - 1)], b = pts[Math.min(n - 1, i + 1)];
      let dx = b[0] - a[0], dy = b[1] - a[1]; const l = Math.hypot(dx, dy) || 1; dx /= l; dy /= l;
      let nx = -dy, ny = dx, scale = 1;
      if (i > 0 && i < n - 1) {
        // miter
        const p0 = pts[i - 1], p1 = pts[i];
        let ex = p1[0] - p0[0], ey = p1[1] - p0[1]; const el = Math.hypot(ex, ey) || 1; ex /= el; ey /= el;
        const dot = nx * -ey + ny * ex; scale = Math.min(2.5, 1 / Math.max(0.4, Math.abs(dot)));
      }
      nor.push([nx * hw * scale, ny * hw * scale]);
    }
    for (let i = 1; i < n; i++) {
      const a = pts[i - 1], b = pts[i], na = nor[i - 1], nb = nor[i];
      if (a[0] === b[0] && a[1] === b[1]) continue;
      const a1 = [a[0] + na[0], a[1] + na[1]], a2 = [a[0] - na[0], a[1] - na[1]];
      const b1 = [b[0] + nb[0], b[1] + nb[1]], b2 = [b[0] - nb[0], b[1] - nb[1]];
      vert(V, a1, col, dist[i - 1], dashed); vert(V, a2, col, dist[i - 1], dashed); vert(V, b1, col, dist[i], dashed);
      vert(V, a2, col, dist[i - 1], dashed); vert(V, b2, col, dist[i], dashed); vert(V, b1, col, dist[i], dashed);
    }
    // round caps
    disc(V, pts[0], hw, col, 10); disc(V, pts[n - 1], hw, col, 10);
  }
  function disc(V, p, r, col, seg = 28) {
    for (let i = 0; i < seg; i++) {
      const a0 = 2 * Math.PI * i / seg, a1 = 2 * Math.PI * (i + 1) / seg;
      vert(V, p, col, 0, false);
      vert(V, [p[0] + r * Math.cos(a0), p[1] + r * Math.sin(a0)], col, 0, false);
      vert(V, [p[0] + r * Math.cos(a1), p[1] + r * Math.sin(a1)], col, 0, false);
    }
  }

  root.TateView2D = View2D;
})(typeof window !== 'undefined' ? window : globalThis);
