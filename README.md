# Tate's Algorithm Visualizer

A self-contained web page (plain HTML/CSS/JavaScript, WebGL rendering, no dependencies), designed to help people understand Tate's algorithm visually. Given an elliptic curve over ℚ and a prime *p*, it runs Tate's algorithm and shows, step by step, the blow-ups that produce the special fibre of the minimal proper regular model. It follows Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. IV §8–9 (Figure 4.4, Table 4.1, Algorithm 9.4).

## Features

- **Input:** Weierstrass coefficients `[a1,a2,a3,a4,a6]`. They can be integers or fractions of any size (exact BigInt arithmetic), at any prime, including the wild primes 2 and 3. Non-minimal equations are handled by Step 11.
- **Local data:** Kodaira and Néron symbols, v(Δ<sub>min</sub>), the number of components m, the conductor exponent f<sub>p</sub>, the Tamagawa number c<sub>p</sub>, the component groups over 𝔽̄<sub>p</sub> and over 𝔽<sub>p</sub>, split or non-split reduction, v(j), a minimal model, and the change of coordinates that reaches it.
- **Bad primes:** found by factoring Δ. Each one is shown as a chip with its type; clicking a chip runs the algorithm there and opens the pop-up "Local data at bad prime p = …". The global conductor N is listed.
- **Algorithm trace:** shown beside the picture. Every test of Silverman's Steps 1–11, including the I<sub>n</sub>* subprocedure, with the valuations, the reduced polynomials mod p, the coordinate changes and the current equation. Earlier steps stay on screen as you advance.
- **2D view:** a Figure 4.4-style picture of the special fibre, animated through the blow-up stages. Singular points of the model pulse red, and singular curves glow. Components carry their multiplicities. Components not defined over 𝔽<sub>p</sub> are dashed and coloured by Frobenius orbit. Hover over a component for details.
- **Examples:** one curve for each type, in the order I₀, I₁, I₂, II, III, IV, I₀*, I₁*, I₂*, IV*, III*, II*, plus a non-minimal equation. A box for n with I<sub>n</sub> and I<sub>n</sub>* buttons loads y² + xy = x³ + 5ⁿ (type I<sub>n</sub> at p = 5) or its quadratic twist by 5 (type I<sub>n</sub>*), for 0 ≤ n ≤ 100. The pictures are clearest for n ≤ 30; above that the page shows a warning, because the fibre has so many components that the picture gets crowded.
- **Typing the equation:** the box under a₁…a₆ accepts an equation in x and y (`y^2 + xy = x^3 - x + 1`, `y² = x(x-1)(x+5)`, fractions and parentheses allowed); it is expanded and read as y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆.
- **Navigation:** ◀ ▶ buttons, arrow keys, a slider to scrub through the steps, and Play.
- **Video:** ● Record plays the blow-ups from the first step and records them (with the current step captioned on each frame); ⬇ Download saves the video (WebM, or MP4 in Safari).
- **LMFDB link:** for conductor N ≤ 500,000 (where the LMFDB is complete) the result links to the curve's LMFDB page; for larger N it offers a lookup, noting the curve may not be there.
- **Day / night mode:** the ☾ / ☀ button at the top right; the choice is remembered.
- **Pages:** tabs in the top bar for the App, the Kodaira–Néron table (Figure 4.4 with Table 4.1; click a row to load an example) and About.
- **Shareable links:** the URL hash stores the curve, the prime, and the step, e.g. `index.html#a=0,0,0,0,3125&p=5&s=11`. Add `&ld=1` to open the local-data pop-up, or `&page=table` / `&page=about` to open those pages.

The blow-up pictures are **schematic**. Silverman's proofs give the order in which components appear and their multiplicities, but the page does not compute explicit chart equations for your particular curve.

## Files

```
index.html        page layout
css/style.css     styles
js/arith.js       BigInt rationals, p-adic valuations, F_p root counting, Miller–Rabin, Pollard rho
js/tate.js        Tate's algorithm with a step-by-step trace
js/fibers.js      geometry of special fibres and blow-up stages, Frobenius orbits
js/morph.js       animated transitions between stages
js/gl2d.js        WebGL 2D renderer
js/app.js         UI
tests/test.js     self-checks (node tests/test.js, or tests/run.sh on macOS without node)
```

## Running locally

Open `index.html` directly in a browser. It uses classic scripts, so it works from `file://`. You can also serve the folder, for example with `python3 -m http.server`.

## Deploying to GitHub Pages

Push the folder to a repository, then go to **Settings → Pages** and deploy from the branch root. The included `.nojekyll` file stops GitHub from running the files through Jekyll.

## Tests

`tests/run.sh` runs about 52,000 checks:

- known curves (11a1, 37a1, 27a1, 32a2, and curves of known conductor)
- invariance under random integral changes of coordinates, at p = 2, 3, 5, 7, 11 and 13
- rescaling of the model by p, which must go through Step 11 and give the same answer
- for p ≥ 5, agreement with the valuation table (Table 4.1)
- for p ≥ 5, the swaps under a quadratic twist by p: I<sub>n</sub> ↔ I<sub>n</sub>*, II ↔ IV*, III ↔ III*, IV ↔ II*
- Tamagawa numbers for I₀* against brute force
- consistency between the trace and the pictures

## Credits

Built by [Joe Silverman](https://www.math.brown.edu/johsilve/) (Brown University) and [Manami Roy](https://manamiroy.github.io/) (Lafayette College) at ICERM, during the Hot Topics workshop *AI-assisted coding for Mathematical Exploration* (December 11–13, 2026).
