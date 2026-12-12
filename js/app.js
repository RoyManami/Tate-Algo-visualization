/* app.js — UI glue: input, presets, running Tate's algorithm, the step timeline,
 * the 2D/3D views, the local-data panel and the Kodaira–Néron gallery.
 */
(function () {
  'use strict';
  const A = window.TateArith, T = window.Tate, F = window.TateFibers;
  const $ = (s) => document.querySelector(s);

  /* ---------- presets ---------- */
  const N_READABLE = 30, N_MAX = 100;   // pictures read well up to 30; the n box accepts up to 100

  // Examples, in the order of the Kodaira–Néron list (all at p = 5)
  const PRESETS = [
    ['I₀', [0, 0, 1, -1, 0], 5],
    ['I₁', [1, 0, 0, 0, 5], 5],
    ['I₂', [1, 0, 0, 0, 25], 5],
    ['II', [0, 0, 0, 0, 5], 5],
    ['III', [0, 0, 0, 5, 0], 5],
    ['IV', [0, 0, 0, 0, 25], 5],
    ['I₀*', [0, 0, 0, -25, 0], 5],
    ['I₁*', [1, 3, 0, 3, 24], 5],
    ['I₂*', [0, 5, 0, 125, 0], 5],
    ['IV*', [0, 0, 0, 0, 625], 5],
    ['III*', [0, 0, 0, 125, 0], 5],
    ['II*', [0, 0, 0, 0, 3125], 5],
    ['Non-minimal equation', [0, 0, 0, 625, 15625], 5],
  ];
  /** Iₙ: y² + xy = x³ + 5ⁿ (split multiplicative, v(Δ) = n at p = 5).
   *  Iₙ*: its quadratic twist by 5, y² = x³ − 27·5²·c₄ x − 54·5³·c₆. */
  function familyIn(n) { return [1n, 0n, 0n, 0n, 5n ** BigInt(n)]; }
  function familyInStar(n) {
    const I = T.invariants(familyIn(n));
    return [0n, 0n, 0n, -27n * I.c4 * 25n, -54n * I.c6 * 125n];
  }

  /* ---------- colours ---------- */
  const PALETTE = {
    light: { gold: [0.79, 0.54, 0.06], blue: [0.17, 0.37, 0.69], orbit: [[0.82, 0.25, 0.36], [0.12, 0.58, 0.52], [0.52, 0.33, 0.80], [0.88, 0.47, 0.12]],
      casing: [0.985, 0.98, 0.97], stage: '#faf8f2', ink: '#1f2430', red: '#cf3b3b' },
    dark: { gold: [0.98, 0.74, 0.30], blue: [0.45, 0.66, 1.0], orbit: [[1.0, 0.47, 0.56], [0.30, 0.84, 0.75], [0.76, 0.60, 1.0], [1.0, 0.66, 0.32]],
      casing: [0.10, 0.12, 0.16], stage: '#161a22', ink: '#e8e6df', red: '#ff7a7a' },
  };
  let THEME = 'light', GOLD, BLUE, ORBIT;
  function applyPalette() { const P = PALETTE[THEME]; GOLD = P.gold; BLUE = P.blue; ORBIT = P.orbit; }
  applyPalette();

  /* ---------- state ---------- */
  const st = { page: 'app', showAll: false, res: null, fib: null, frames: [], idx: 0, view: '2d', playing: null, orbitOf: new Map(), lastBad: [] };
  const morph = new window.TateMorph.Morph();
  let v2, glError = null;

  function styleFor(id) {
    const o = st.orbitOf.get(id);
    if (o) return { color: ORBIT[o.k % ORBIT.length], dashed: true };
    if (id === 'C0') return { color: GOLD, identity: true };
    return { color: BLUE };
  }

  /* ---------- formatting ---------- */
  const esc = (s) => String(s).replace(/[&<>]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));
  function ratEqn(q, full = false) {
    const nb = full ? (x) => x.toString() : big;
    // q: rationals {n,d}; build y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6
    const term = (c, mon, first) => {
      if (c.n === 0n) return '';
      const neg = c.n < 0n, nabs = neg ? -c.n : c.n;
      const num = c.d === 1n ? (nabs === 1n && mon ? '' : nb(nabs)) : `${nb(nabs)}/${nb(c.d)}`;
      const body = c.d === 1n ? num + mon : `(${num})${mon}`;
      return (first ? (neg ? '−' : '') : (neg ? ' − ' : ' + ')) + body;
    };
    return 'y²' + term(q[0], 'xy') + term(q[2], 'y') + ' = x³' + term(q[1], 'x²') + term(q[3], 'x') + term(q[4], '');
  }
  const big = (x) => { const s = x.toString(); return s.length > 60 ? s.slice(0, 28) + '…' + s.slice(-28) + ` (${s.replace('-', '').length} digits)` : s; };
  const vs = (v) => (v === Infinity ? '∞' : v);

  /* ---------- inputs ---------- */
  const fields = ['a1', 'a2', 'a3', 'a4', 'a6'].map((k) => $('#' + k));
  function readCurve() {
    return fields.map((f, i) => {
      try { return A.parseRational(f.value || '0'); } catch (e) { throw new Error(`a${[1, 2, 3, 4, 6][i]}: ${e.message}`); }
    });
  }
  function setCurve(arr) { fields.forEach((f, i) => { f.value = String(arr[i]); }); updatePreview(); }
  function updatePreview() {
    const box = $('#eqn');
    try {
      const q = readCurve();
      if (document.activeElement !== box) box.value = ratEqn(q, true);
      eqnMsg('');
    } catch (e) { eqnMsg(e.message); }
    fitEqn();
  }
  function eqnMsg(m) { const el = $('#eqn-msg'); el.textContent = m; el.hidden = !m; $('#eqn').classList.toggle('bad', !!m); }
  function fitEqn() { const b = $('#eqn'); b.style.height = 'auto'; b.style.height = (b.scrollHeight + 2) + 'px'; }
  /** The user typed in the equation box: read it and fill a1..a6. Returns true if it parsed. */
  function eqnTyped() {
    fitEqn();
    let q;
    try { q = window.TateEq.parseWeierstrass($('#eqn').value); } catch (e) { eqnMsg(e.message); return false; }
    fields.forEach((f, i) => { f.value = A.ratToString(q[i]); });
    $('#preset').value = '';
    eqnMsg('');
    return true;
  }

  function buildPresetMenu() {
    const sel = $('#preset');
    sel.innerHTML = '<option value="">Choose a type…</option>' +
      PRESETS.map(([label], i) => `<option value="${i}">${label}</option>`).join('');
    sel.addEventListener('change', () => {
      if (sel.value === '') return;
      const [, a, p] = PRESETS[+sel.value];
      setCurve(a); $('#prime').value = p; run();
    });
    const nBox = $('#nval');
    const loadFamily = (star) => {
      let n = parseInt(nBox.value, 10);
      if (!Number.isFinite(n)) n = 1;
      const asked = n;
      n = Math.max(star ? 0 : 1, Math.min(N_MAX, n));
      nBox.value = n;
      st.clampNote = asked > N_MAX ? `n = ${asked} is too large for this app; using n = ${N_MAX}, the largest value it supports.` : '';
      setCurve((star ? familyInStar(n) : familyIn(n)).map(String));
      $('#prime').value = 5; $('#preset').value = ''; run();
    };
    $('#btn-In').addEventListener('click', () => loadFamily(false));
    $('#btn-Ins').addEventListener('click', () => loadFamily(true));
    nBox.addEventListener('keydown', (e) => { if (e.key === 'Enter') loadFamily(false); });
  }

  /* ---------- bad primes ---------- */
  function badPrimes(rats) {
    const { ints } = T.integralModel(rats);
    const D = T.invariants(ints).disc;
    if (D === 0n) return { list: [], disc: 0n };
    const fz = A.factor(D);
    return { list: [...fz.factors.keys()], disc: D, unfactored: fz.unfactored, ints };
  }

  /* LMFDB contains every elliptic curve over Q of conductor at most 500,000 (and some larger ones).
     Its "jump" search takes any integral Weierstrass model, minimises it, and opens the curve's page. */
  const LMFDB_COMPLETE_TO = 500000n;
  function renderLmfdb(rats, N) {
    const el = $('#lmfdb');
    let ints;
    try { ints = T.integralModel(rats).ints; } catch (e) { el.hidden = true; $('#ld-lmfdb').hidden = true; return; }
    const url = 'https://www.lmfdb.org/EllipticCurve/Q/?jump=' + encodeURIComponent('[' + ints.join(',') + ']');
    if (N !== null && N <= LMFDB_COMPLETE_TO) {
      el.innerHTML = `<a href="${url}" target="_blank" rel="noopener">View this curve in the LMFDB ↗</a>`;
    } else {
      el.innerHTML = `<a href="${url}" target="_blank" rel="noopener">Look up this curve in the LMFDB ↗</a>`
        + `<span class="muted"> The LMFDB has every curve with N ≤ 500,000; ${N === null ? 'the conductor here is not known' : 'this conductor is larger'}, so the curve may not be there.</span>`;
    }
    el.hidden = false;
    const ld = $('#ld-lmfdb'); ld.innerHTML = el.innerHTML; ld.hidden = false;
  }

  function renderBadPrimes(rats, curP) {
    const box = $('#badprimes');
    let info;
    $('#lmfdb').hidden = true; $('#ld-lmfdb').hidden = true;
    try { info = badPrimes(rats); } catch (e) { box.innerHTML = ''; return null; }
    box.innerHTML = '';
    if (info.disc === 0n) return info;
    let N = 1n, complete = info.unfactored === 1n;
    const chips = [];
    for (const q of info.list) {
      let r; try { r = T.tate(rats, q); } catch (e) { continue; }
      if (r.family === 'I0') continue;   // a prime of the (non-minimal) integral model with good reduction
      N *= q ** BigInt(r.f);
      chips.push([q, r]);
    }
    for (const [q, r] of chips) {
      const b = document.createElement('button');
      b.className = 'chip' + (q === curP ? ' on' : '');
      b.innerHTML = `<b>${q}</b><span>${esc(r.kodaira)}</span>`;
      b.title = `p = ${q}: type ${r.kodaira}, f = ${r.f}, c = ${r.c}`;
      b.addEventListener('click', () => { $('#prime').value = q.toString(); run(); openLocal(); });
      box.appendChild(b);
    }
    if (!chips.length) box.innerHTML = '<span class="muted">good reduction everywhere?! (check input)</span>';
    $('#conductor').innerHTML = complete
      ? `Conductor N = ${chips.map(([q, r]) => q + (r.f > 1 ? T.sup(r.f) : '')).join('·') || '1'}${chips.length > 1 || (chips[0] && chips[0][1].f > 1) ? ' = ' + big(N) : ''}`
      : `Δ has an unfactored part ${big(info.unfactored)}; the list of bad primes may be incomplete.`;
    renderLmfdb(rats, complete ? N : null);
    return info;
  }

  /* ---------- run ---------- */
  function run(opts = {}) {
    const tRun = performance.now();
    stopPlay(); stopRecording();
    const err = $('#error'); err.textContent = ''; err.hidden = true;
    let rats, p;
    try {
      rats = readCurve();
      const ps = ($('#prime').value || '').trim();
      if (!/^\d+$/.test(ps)) throw new Error('The prime p must be a positive integer.');
      p = BigInt(ps);
      if (!A.isProbablePrime(p)) throw new Error(`${p} is not prime.`);
    } catch (e) { showError(e.message); return; }
    renderBadPrimes(rats, p);
    let res;
    try { res = T.tate(rats, p); } catch (e) { showError(e.message); return; }
    st.res = res;
    st.fib = F.build(res);
    st.orbitOf = new Map();
    st.fib.orbits.forEach((o, k) => o.forEach((id) => st.orbitOf.set(id, { k, members: o })));
    st.frames = res.trace;
    renderLocalData(res, rats);
    renderWarning(res);
    renderTrace();
    highlightGallery(res);
    morph.to = null;
    if (/[#&]perf=1/.test(location.hash)) console.log('PERF run ms', (performance.now() - tRun).toFixed(1), 'frames', st.frames.length);
    st.hashBase = '#a=' + fields.map((f) => encodeURIComponent(f.value.trim() || '0')).join(',') + '&p=' + p;
    go(opts.step != null ? opts.step : 0, false);
  }
  function syncHash() {
    if (!st.hashBase) return;
    const h = st.hashBase + (st.idx ? '&s=' + st.idx : '');
    if (location.hash !== h) history.replaceState(null, '', h);
  }
  function renderWarning(r) {
    const w = $('#warning');
    const msgs = [];
    if (st.clampNote) msgs.push(st.clampNote);
    if ((r.family === 'In' || r.family === 'Ins') && r.n > N_READABLE) {
      msgs.push(`This fibre has ${r.m} components (n = ${r.n}). The computation is exact, but the picture becomes crowded and hard to read for n > ${N_READABLE}; values up to n = ${N_READABLE} display best. Very large n may make the page slow.`);
    }
    st.clampNote = '';
    w.innerHTML = msgs.map(esc).join('<br>');
    w.hidden = !msgs.length;
  }
  function showError(m) { const err = $('#error'); err.textContent = m; err.hidden = false; }

  /* ---------- local data panel ---------- */
  function renderLocalData(r, rats) {
    const I = r.invariants, p = r.p;
    const rows = [
      ['Kodaira symbol', `<span class="kod">${esc(r.kodaira)}</span>`],
      ['Néron symbol', esc(r.neron)],
      ['Reduction', esc(r.reduction)],
      ['v<sub>p</sub>(Δ<sub>min</sub>)', r.vD],
      ['m (components over <span class="fpw"><span class="Fp bar">F</span><sub><i>p</i></sub></span>)', r.m],
      ['Conductor exponent f<sub>p</sub>', `<b>${r.f}</b>`],
      ['Tamagawa number c<sub>p</sub>', `<b>${r.c}</b>`],
      ['Φ(<span class="fpw"><span class="Fp bar">F</span><sub><i>p</i></sub></span>) = 𝓔<sub>p</sub>/𝓔<sub>p</sub><sup>0</sup>', esc(r.componentGroup)],
      ['E(ℚ<sub>p</sub>)/E<sub>0</sub>(ℚ<sub>p</sub>)', esc(r.componentGroupK)],
      ['Ẽ<sub>ns</sub>(<span class="fpw"><span class="Fp">F</span><sub><i>p</i></sub></span>)', r.nsGroup],
      ['v<sub>p</sub>(j)', r.vj === Infinity ? '∞ (j = 0)' : r.vj],
      ['Minimal model at p', `<code>[${r.minimalModel.map(big).join(', ')}]</code>`],
    ];
    if (r.rounds) rows.push(['Step 11 rescalings', `${r.rounds} (input was non-minimal at ${p})`]);
    if (r.scale !== 1n) rows.push(['Integral scaling', `aᵢ ↦ ${r.scale}ⁱ aᵢ`]);
    const ch = r.change;
    if (ch.r || ch.s || ch.t || ch.u !== 1n) rows.push(['[u, r, s, t] to minimal model', `<code>[${[ch.u, ch.r, ch.s, ch.t].map(big).join(', ')}]</code>`]);
    $('#localdata').innerHTML = `<table>${rows.map(([k, v]) => `<tr><th>${k}</th><td>${v}</td></tr>`).join('')}</table>`;
    $('#globaldata').innerHTML = `Δ = ${big(T.invariants(r.integralModel).disc)}<br>c₄ = ${big(T.invariants(r.integralModel).c4)}, c₆ = ${big(T.invariants(r.integralModel).c6)}`;
    $('#ld-title').textContent = r.family === 'I0' ? `Local data at p = ${p} (good reduction)` : `Local data at bad prime p = ${p}`;
    $('#summary').innerHTML = `<span class="kod">${esc(r.kodaira)}</span>${esc(r.reduction)}<br>f<sub>p</sub> = ${r.f}, c<sub>p</sub> = ${r.c}, v(Δ) = ${r.vD}`;
  }
  function openLocal() { if (!st.res) return; $('#modal').hidden = false; $('#modal-close').focus(); }
  function closeLocal() { $('#modal').hidden = true; }

  /* ---------- trace ---------- */
  function stepBody(e) {
    const trivial = e.change && !e.change.r && !e.change.s && !e.change.t && e.change.u === 1n;
    const tests = (e.tests || []).map(([k, v]) => `<span class="test">${esc(k)} = ${esc(vs(v))}</span>`).join('');
    const change = e.change && !trivial ? `<div class="change">coordinate change [u, r, s, t] = [${[e.change.u, e.change.r, e.change.s, e.change.t].map(big).join(', ')}]</div>` : '';
    let model = '';
    if (e.model) { const eq = T.eqnStr(e.model); model = `<div class="model"><span class="muted">equation:</span> ${esc(eq.length > 160 ? '[' + e.model.map(big).join(', ') + ']' : eq)}</div>`; }
    return `<p>${e.text.replace(/∤/g, '<span class="sym">∤</span>')}</p>${tests ? `<div class="tests">${tests}</div>` : ''}` +
      `${e.verdict ? `<div class="verdict-big">⇒ ${esc(e.verdict)}</div>` : ''}${change}${model}`;
  }
  function renderTrace() {
    const ol = $('#trace'); ol.innerHTML = '';
    st.frames.forEach((e, i) => {
      const li = document.createElement('li');
      li.className = 'step hide' + (e.kind === 'result' ? ' result' : '') + (e.step === 'B' ? ' blow' : '');
      const badge = e.step === 'B' ? '⊙' : e.step === 'R' ? '★' : e.step;
      li.innerHTML = `<div class="sh"><span class="sn">${esc(badge)}</span><span class="st">${esc(e.title)}</span></div><div class="body">${stepBody(e)}</div>`;
      li.addEventListener('click', () => { stopPlay(); go(i); });
      ol.appendChild(li);
    });
  }

  function go(i, animate = true) {
    if (!st.frames.length) return;
    st.idx = Math.max(0, Math.min(st.frames.length - 1, i));
    const e = st.frames[st.idx];
    const stage = st.fib.stages[e.pic] || st.fib.stages.final;
    morph.set(stage, styleFor, animate, e.pic);
    $('#stepno').textContent = `${st.idx + 1} / ${st.frames.length}`;
    $('#prev').disabled = st.idx === 0; $('#first').disabled = st.idx === 0;
    $('#next').disabled = st.idx === st.frames.length - 1; $('#last').disabled = st.idx === st.frames.length - 1;
    document.querySelectorAll('#trace li').forEach((li, k) => {
      li.classList.toggle('cur', k === st.idx);
      li.classList.toggle('past', k < st.idx);
      li.classList.toggle('hide', k > st.idx && !st.showAll);
    });
    const ol = $('#trace'), cur = ol.querySelector('li.cur');
    if (cur) {
      // keep the current step in view inside the trace panel (without scrolling the page)
      const top = cur.offsetTop - ol.offsetTop, bottom = top + cur.offsetHeight;
      if (bottom > ol.scrollTop + ol.clientHeight - 20) ol.scrollTop = bottom - ol.clientHeight + 20;
      if (top < ol.scrollTop) ol.scrollTop = top - 6;
    }
    const sl = $('#scrub'); sl.max = st.frames.length - 1; sl.value = st.idx;
    sl.style.setProperty('--fill', (100 * st.idx / Math.max(1, st.frames.length - 1)) + '%');
    renderLegend(stage);
    syncHash();
  }

  function renderLegend(stage) {
    const items = [];
    const ids = new Set(stage.comps.map((c) => c.id));
    if (ids.has('C0')) items.push(`<span class="lg"><i style="background:${css(GOLD)}"></i>identity component Θ₀</span>`);
    items.push(`<span class="lg"><i style="background:${css(BLUE)}"></i><span>component defined over <span class="fpw"><span class="Fp">F</span><sub><i>p</i></sub></span></span></span>`);
    const seen = new Set();
    for (const id of ids) { const o = st.orbitOf.get(id); if (o && !seen.has(o.k)) { seen.add(o.k); items.push(`<span class="lg"><i class="dash" style="color:${css(ORBIT[o.k % ORBIT.length])}"></i>Frobenius orbit of size ${o.members.length}</span>`); } }
    if ((stage.marks || []).length) items.push('<span class="lg"><i class="dot"></i>singular point of the model</span>');
    if ((stage.glow || []).length) items.push('<span class="lg"><i class="glow"></i>model singular along this curve</span>');
    if (stage.comps.some((c) => c.mult > 1)) items.push('<span class="lg"><i class="num">n</i>multiplicity</span>');
    $('#legend').innerHTML = items.join('');
  }
  const css = (c) => `rgb(${c.map((x) => Math.round(x * 255)).join(',')})`;

  function describe(id) {
    const e = st.frames[st.idx]; const stage = e && st.fib.stages[e.pic];
    const c = stage && stage.comps.find((x) => x.id === id);
    if (!c) return '';
    const o = st.orbitOf.get(id);
    const fld = o ? `not defined over <span class="Fp">F</span><sub>${st.res.p}</sub>: Frobenius permutes ${o.members.length} components (orbit of size ${o.members.length})` : (st.res.family === 'I0' ? 'defined over <span class="Fp">F</span><sub>' + st.res.p + '</sub>' : `defined over <span class="Fp">F</span><sub>${st.res.p}</sub>`);
    return `<b>${esc(c.name)}</b><br>multiplicity ${c.mult}<br>${fld}`;
  }

  /* ---------- playback ---------- */
  function stopPlay() { if (st.playing) { clearInterval(st.playing); st.playing = null; $('#play').textContent = '▶ Play'; } }
  function togglePlay() {
    if (st.playing) { stopPlay(); return; }
    if (st.idx >= st.frames.length - 1) go(0);
    $('#play').textContent = '❚❚ Pause';
    st.playing = setInterval(() => {
      if (st.idx >= st.frames.length - 1) { stopPlay(); if (rec.on && rec.auto) setTimeout(stopRecording, 1200); }
      else go(st.idx + 1);
    }, 2600);
  }

  /* ---------- views & loop ---------- */
  const PERF = /[#&]perf=1/.test(location.hash);
  let perfN = 0, perfT = 0;
  function frame(now) {
    const t0 = PERF ? performance.now() : 0;
    const s = morph.sample(now);
    try {
      if (v2) v2.draw(s, now);
      if (rec.on) paintRecordFrame();
    } catch (e) { console.error(e); }
    if (PERF) { perfT += performance.now() - t0; if (++perfN === 10) console.log('PERF frame avg ms', (perfT / 10).toFixed(2), 'comps', s && s.comps.length); }
    requestAnimationFrame(frame);
  }

  /* ---------- Figure 4.4 / Table 4.1 gallery ---------- */
  const GALLERY = [
    { fam: 'I0', n: 0, label: 'I₀', m: '1', grp: '0', vd: '0', f: '0', j: 'v(j) ≥ 0', preset: [[0, 0, 1, -1, 0], 5] },
    { fam: 'In', n: 1, label: 'I₁', m: '1', grp: '0', vd: '1', f: '1', j: 'v(j) = −1', preset: [[0, 0, 1, -1, 0], 37] },
    { fam: 'In', n: 6, label: 'Iₙ (n = 6)', m: 'n', grp: 'ℤ/nℤ', vd: 'n', f: '1', j: 'v(j) = −n', preset: [[1, 4, 1, 12, 0], 3] },
    { fam: 'II', n: 0, label: 'II', m: '1', grp: '0', vd: '2', f: '2', j: 'j ≡ 0', preset: [[0, 0, 0, 0, 5], 5] },
    { fam: 'III', n: 0, label: 'III', m: '2', grp: 'ℤ/2ℤ', vd: '3', f: '2', j: 'j ≡ 1728', preset: [[0, 0, 0, 5, 0], 5] },
    { fam: 'IV', n: 0, label: 'IV', m: '3', grp: 'ℤ/3ℤ', vd: '4', f: '2', j: 'j ≡ 0', preset: [[0, 0, 0, 0, 25], 5], ivSplit: true },
    { fam: 'I0s', n: 0, label: 'I₀*', m: '5', grp: '(ℤ/2ℤ)²', vd: '6', f: '2', j: 'v(j) ≥ 0', preset: [[0, 0, 0, -25, 0], 5], rootsP: 3 },
    { fam: 'Ins', n: 3, label: 'Iₙ* (n = 3)', m: 'n + 5', grp: 'ℤ/4ℤ (n odd), (ℤ/2ℤ)² (n even)', vd: '6 + n', f: '2', j: 'v(j) = −n', preset: [[0, 5, 0, 625, 0], 5], c: 4 },
    { fam: 'IVs', n: 0, label: 'IV*', m: '7', grp: 'ℤ/3ℤ', vd: '8', f: '2', j: 'j ≡ 0', preset: [[0, 0, 0, 0, 625], 5], ivSplit: true },
    { fam: 'IIIs', n: 0, label: 'III*', m: '8', grp: 'ℤ/2ℤ', vd: '9', f: '2', j: 'j ≡ 1728', preset: [[0, 0, 0, 125, 0], 5] },
    { fam: 'IIs', n: 0, label: 'II*', m: '9', grp: '0', vd: '10', f: '2', j: 'j ≡ 0', preset: [[0, 0, 0, 0, 3125], 5] },
  ];
  const NERON = { I0: 'a', In: 'bₙ', II: 'c₁', III: 'c₂', IV: 'c₃', I0s: 'c₄', Ins: 'c₅,ₙ', IVs: 'c₆', IIIs: 'c₇', IIs: 'c₈' };

  function buildGallery() {
    const tb = $('#gallery tbody');
    tb.innerHTML = '';
    let thumbView = null;
    const tc = document.createElement('canvas');
    tc.style.cssText = 'position:fixed;left:-9999px;top:0;width:300px;height:150px';
    const tov = document.createElement('div'); document.body.appendChild(tc); document.body.appendChild(tov);
    try { thumbView = new window.TateView2D(tc, tov, { pad: 18, maxScale: 60 }); } catch (e) { thumbView = null; }
    for (const g of GALLERY) {
      const tr = document.createElement('tr'); tr.dataset.fam = g.fam;
      const fake = { family: g.fam, n: g.n, split: true, ivSplit: g.ivSplit !== false, rootsP: g.rootsP ?? 3, c: g.c ?? 4 };
      const fb = F.build(fake);
      let img = '';
      if (thumbView) {
        const m = new window.TateMorph.Morph();
        m.set(fb.stages.final, (id) => (id === 'C0' ? { color: GOLD } : { color: BLUE }), false, 'x');
        thumbView.casing = PALETTE[THEME].casing;
        const s = m.sample();
        thumbView.draw(s, 0);
        const out = document.createElement('canvas'); out.width = tc.width; out.height = tc.height;
        const ctx = out.getContext('2d'); ctx.drawImage(tc, 0, 0);
        // copy multiplicity labels
        ctx.font = `${11 * thumbView.dpr}px system-ui, sans-serif`; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
        for (const d of thumbView.labels) {
          if (d.style.display === 'none') continue;
          const mt = /translate\(([-\d.]+)px, ([-\d.]+)px\)/.exec(d.style.transform); if (!mt) continue;
          const x = +mt[1] * thumbView.dpr, y = +mt[2] * thumbView.dpr;
          ctx.fillStyle = PALETTE[THEME].stage; ctx.beginPath(); ctx.arc(x, y, 8 * thumbView.dpr, 0, 7); ctx.fill();
          ctx.fillStyle = PALETTE[THEME].ink; ctx.fillText(d.textContent, x, y + 0.5);
        }
        img = `<img alt="configuration of type ${g.label}" src="${out.toDataURL()}">`;
      }
      tr.innerHTML = `<td class="kod">${g.label}</td><td>${g.fam === 'In' && g.n === 1 ? 'b₁' : NERON[g.fam]}</td><td>${g.m}</td><td class="thumb">${img}</td><td>${g.grp}</td><td>${g.vd}</td><td>${g.f}</td><td>${g.j}</td>`;
      tr.title = 'Load an example of type ' + g.label;
      tr.addEventListener('click', () => { setCurve(g.preset[0]); $('#prime').value = g.preset[1]; showPage('app'); run(); });
      tb.appendChild(tr);
    }
    tc.remove(); tov.remove();
  }
  function highlightGallery(r) {
    document.querySelectorAll('#gallery tbody tr').forEach((tr) => {
      let on = tr.dataset.fam === r.family;
      if (r.family === 'In' && on) on = (r.n === 1) === (tr.firstChild.textContent === 'I₁');
      tr.classList.toggle('cur', on);
    });
  }

  /* ---------- day / night ---------- */
  function setTheme(t, save) {
    THEME = t === 'dark' ? 'dark' : 'light';
    document.documentElement.dataset.theme = THEME;
    applyPalette();
    if (v2) v2.casing = PALETTE[THEME].casing;
    const b = $('#theme');
    b.textContent = THEME === 'dark' ? '☀' : '☾';
    b.title = THEME === 'dark' ? 'Switch to day mode' : 'Switch to night mode';
    b.setAttribute('aria-label', b.title);
    if (save) try { localStorage.setItem('tate-theme', THEME); } catch (e) { /* private mode */ }
    if (st.frames.length) { const e = st.frames[st.idx]; morph.set(st.fib.stages[e.pic] || st.fib.stages.final, styleFor, false, e.pic + ':' + THEME); renderLegend(st.fib.stages[e.pic] || st.fib.stages.final); }
    if (st.galleryBuilt) buildGallery();
  }

  /* ---------- video recording ---------- */
  const rec = { on: false, mr: null, chunks: [], canvas: null, ctx: null, url: null, ext: 'webm', auto: false };
  function pickMime() {
    if (!window.MediaRecorder) return null;
    for (const [m, ext] of [['video/webm;codecs=vp9', 'webm'], ['video/webm;codecs=vp8', 'webm'], ['video/webm', 'webm'], ['video/mp4;codecs=avc1', 'mp4'], ['video/mp4', 'mp4']])
      if (MediaRecorder.isTypeSupported(m)) return { m, ext };
    return null;
  }
  function startRecording() {
    const mime = pickMime();
    const src = $('#c2d');
    if (!mime || !src.captureStream) { showError('Video recording is not supported in this browser (it needs MediaRecorder and canvas capture).'); return; }
    rec.canvas = document.createElement('canvas');
    rec.canvas.width = src.width & ~1; rec.canvas.height = src.height & ~1;
    rec.ctx = rec.canvas.getContext('2d');
    paintRecordFrame();
    const stream = rec.canvas.captureStream(30);
    rec.chunks = []; rec.ext = mime.ext;
    rec.mr = new MediaRecorder(stream, { mimeType: mime.m, videoBitsPerSecond: 6e6 });
    rec.mr.ondataavailable = (e) => { if (e.data && e.data.size) rec.chunks.push(e.data); };
    rec.mr.onstop = () => {
      if (rec.url) URL.revokeObjectURL(rec.url);
      rec.url = URL.createObjectURL(new Blob(rec.chunks, { type: mime.m.split(';')[0] }));
      const r = st.res, name = `tate-${r ? (r.kodairaPlain || r.family || 'fibre').replace(/[^A-Za-z0-9*]+/g, '').replace('*', 'star') : 'fibre'}-p${r ? r.p : ''}.${rec.ext}`;
      const d = $('#download'); d.href = rec.url; d.download = name; d.hidden = false;
      d.title = 'Download the recording (' + name + ')';
    };
    rec.mr.start(250);
    rec.on = true;
    const b = $('#record'); b.classList.add('on'); b.textContent = '■ Stop'; b.title = 'Stop recording';
    // record the whole run: start from the first step and play through
    stopPlay(); go(0); rec.auto = true;
    setTimeout(() => { if (rec.on && !st.playing) togglePlay(); }, 600);
  }
  function stopRecording() {
    if (!rec.on) return;
    rec.on = false; rec.auto = false;
    try { rec.mr.stop(); } catch (e) { /* already stopped */ }
    const b = $('#record'); b.classList.remove('on'); b.textContent = '● Record'; b.title = 'Record the blow-up animation as a video';
  }
  function paintRecordFrame() {
    const c = rec.ctx, W = rec.canvas.width, H = rec.canvas.height, P = PALETTE[THEME];
    const dpr = (v2 && v2.dpr) || 1;
    c.fillStyle = P.stage; c.fillRect(0, 0, W, H);
    c.drawImage($('#c2d'), 0, 0);
    // labels from the HTML overlay
    c.textAlign = 'center'; c.textBaseline = 'middle';
    for (const it of (v2 && v2.items) || []) {
      c.globalAlpha = it.alpha;
      if (it.cls === 'mult') {
        const r = 9.5 * dpr;
        c.font = `600 ${11.5 * dpr}px system-ui, sans-serif`;
        const w = Math.max(2 * r, c.measureText(it.text).width + 8 * dpr);
        c.fillStyle = P.stage; c.strokeStyle = it.color ? css(it.color) : '#999'; c.lineWidth = 1.5 * dpr;
        c.beginPath(); c.roundRect ? c.roundRect(it.x - w / 2, it.y - r, w, 2 * r, r) : c.arc(it.x, it.y, r, 0, 7); c.fill(); c.stroke();
        c.fillStyle = P.ink; c.fillText(it.text, it.x, it.y + 0.5 * dpr);
      } else {
        c.font = `600 ${13 * dpr}px "Iowan Old Style", Palatino, Georgia, serif`;
        c.fillStyle = P.red; c.fillText(it.text, it.x, it.y);
      }
    }
    c.globalAlpha = 1;
    // caption: curve, prime and current step
    const e = st.frames[st.idx], r = st.res;
    if (e && r) {
      const plain = (h) => { const d = document.createElement('div'); d.innerHTML = h; return d.textContent.replace(/\s+/g, ' ').trim(); };
      c.textAlign = 'left'; c.textBaseline = 'top'; c.fillStyle = P.ink;
      c.font = `600 ${15 * dpr}px "Iowan Old Style", Palatino, Georgia, serif`;
      c.fillText(`[${st.idx + 1}/${st.frames.length}]  ${plain(e.title)}`.slice(0, 110), 14 * dpr, 12 * dpr);
      c.font = `${12.5 * dpr}px system-ui, sans-serif`; c.globalAlpha = 0.7;
      c.fillText(`${(() => { try { return ratEqn(readCurve()); } catch (e) { return ''; } })().slice(0, 120)}   at p = ${r.p}`, 14 * dpr, 34 * dpr);
      c.globalAlpha = 1;
    }
  }

  /* ---------- init ---------- */
  function init() {
    let saved = null; try { saved = localStorage.getItem('tate-theme'); } catch (e) { /* ignore */ }
    setTheme(saved || (window.matchMedia && matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light'), false);
    buildPresetMenu();
    fields.forEach((f) => { f.addEventListener('input', () => { updatePreview(); $('#preset').value = ''; }); f.addEventListener('keydown', (e) => { if (e.key === 'Enter') run(); }); });
    $('#prime').addEventListener('keydown', (e) => { if (e.key === 'Enter') run(); });
    const eqBox = $('#eqn');
    eqBox.addEventListener('input', eqnTyped);
    eqBox.addEventListener('keydown', (e) => { if (e.key === 'Enter' && !e.shiftKey) { e.preventDefault(); if (eqnTyped()) { run(); eqBox.blur(); } } });
    eqBox.addEventListener('blur', () => { if (!eqBox.classList.contains('bad')) updatePreview(); });
    window.addEventListener('resize', fitEqn);
    $('#paste').addEventListener('keydown', (e) => { if (e.key === 'Enter') applyPaste(); });
    $('#paste').addEventListener('paste', () => setTimeout(applyPaste, 0));
    $('#run').addEventListener('click', () => run());
    $('#first').addEventListener('click', () => { stopPlay(); go(0); });
    $('#prev').addEventListener('click', () => { stopPlay(); go(st.idx - 1); });
    $('#next').addEventListener('click', () => { stopPlay(); go(st.idx + 1); });
    $('#last').addEventListener('click', () => { stopPlay(); go(st.frames.length - 1); });
    $('#play').addEventListener('click', () => { rec.auto = false; togglePlay(); });
    $('#record').addEventListener('click', () => (rec.on ? stopRecording() : startRecording()));
    $('#theme').addEventListener('click', () => setTheme(THEME === 'dark' ? 'light' : 'dark', true));
    $('#scrub').addEventListener('input', (e) => { stopPlay(); go(parseInt(e.target.value, 10)); });
    $('#open-local').addEventListener('click', openLocal);
    $('#modal-close').addEventListener('click', closeLocal);
    $('#modal-steps').addEventListener('click', () => { closeLocal(); showPage('app'); });
    $('#modal').addEventListener('click', (e) => { if (e.target === $('#modal')) closeLocal(); });
    $('#show-all').addEventListener('click', () => {
      st.showAll = !st.showAll; $('#show-all').textContent = st.showAll ? 'Show steps so far' : 'Show all steps'; go(st.idx, false);
    });
    document.querySelectorAll('.navtabs button').forEach((b) => b.addEventListener('click', () => showPage(b.dataset.page)));
    $('#home').addEventListener('click', (e) => { e.preventDefault(); showPage('app'); });
    document.addEventListener('keydown', (e) => {
      if (e.key === 'Escape') { closeLocal(); return; }
      if (!$('#modal').hidden || st.page !== 'app') return;
      if (/INPUT|SELECT|TEXTAREA/.test(document.activeElement.tagName)) return;
      if (e.key === 'ArrowRight') { stopPlay(); go(st.idx + 1); }
      if (e.key === 'ArrowLeft') { stopPlay(); go(st.idx - 1); }
      if (e.key === ' ') { e.preventDefault(); togglePlay(); }
    });
    const tip = $('#tooltip');
    try {
      v2 = new window.TateView2D($('#c2d'), $('#o2d'), {
        onHover: (id, x, y) => {
          if (!id) { tip.hidden = true; return; }
          tip.innerHTML = describe(id); tip.hidden = false;
          const r = $('#stage').getBoundingClientRect();
          tip.style.left = (x - r.left + 14) + 'px'; tip.style.top = (y - r.top + 14) + 'px';
        },
      });
    } catch (e) { glError = e; showError('WebGL could not be initialised: ' + e.message); }
    if (v2) v2.casing = PALETTE[THEME].casing;
    buildGallery(); st.galleryBuilt = true;
    // initial curve from URL hash or default
    const h = new URLSearchParams(location.hash.slice(1));
    if (h.get('a')) { const parts = h.get('a').split(',').map(decodeURIComponent); if (parts.length === 5) setCurve(parts); }
    else setCurve([0, -1, 1, -10, -20]);
    $('#prime').value = h.get('p') || '11';
    updatePreview();
    run({ step: h.get('s') ? parseInt(h.get('s'), 10) || 0 : 0 });
    if (h.get('ld') === '1') openLocal();
    if (h.get('page') === 'table' || h.get('page') === 'about') showPage(h.get('page'));
    requestAnimationFrame(frame);
  }
  function showPage(name) {
    st.page = name;
    for (const p of ['app', 'table', 'about']) $('#page-' + p).hidden = p !== name;
    document.querySelectorAll('.navtabs button').forEach((b) => {
      if (b.dataset.page === name) b.setAttribute('aria-current', 'page'); else b.removeAttribute('aria-current');
    });
    if (name !== 'app') stopPlay();
    window.scrollTo({ top: 0 });
  }
  function applyPaste() {
    const s = $('#paste').value.replace(/[\[\]\s]/g, '');
    const parts = s.split(',').filter((x) => x !== '');
    if (parts.length === 5) { setCurve(parts); $('#paste').value = ''; run(); }
    else if (parts.length === 2) { setCurve(['0', '0', '0', parts[0], parts[1]]); $('#paste').value = ''; run(); }
    else if (s) showError('Paste five coefficients [a1,a2,a3,a4,a6] (or two, [a4,a6], for y² = x³ + a4x + a6).');
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init); else init();
})();
