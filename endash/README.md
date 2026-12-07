# `endash` — Direct Functorial Type Theory Prover, Standard Library, & Four-Volume Monograph Series

**Read the Monographs, Formal Type Theory, Poster, Walkthroughs, Research Paper, & Overview:**
- [**Formal Type Theory Presentation** — *Formal Presentation of Functorial Type Theory in `endash`* (Gentzen rules, bunched contexts, coinductive ω-transfors, `W`-types, `ℕ`-indexed truncations, & worked derivations)](./FORMAL_TYPE_THEORY.md)
- [**Formal Type Theory Conference Poster (ISO A0)** — *Functorial Type Theory: A Proof Assistant for ω-Categories*](./books/poster/endash-formal-type-theory-poster-a0.pdf) ([300 DPI PNG](./books/poster/poster-functorial-type-theory.png) · [Narrated HyperFrames Presentation](https://hotdocx.github.io/slideshows/endash-ftt-poster-2026/) · [Multi-Slice Walkthrough Studio](https://hotdocx.github.io/lab/presentations/?series=endash-3vol-monograph))
- [**Research Paper** — *Functorial Type Theory Without the Profunctor Ladder: Direct Glued Normalization-by-Evaluation, Certified Algebra, and Machine-Checked Geometry in `endash`*](./books/pdf/endash-research-paper.pdf) ([Markdown](./RESEARCH_PAPER.md))
- [**Executive Overview Outline** — *`endash`: A Direct Glued-NbE Kernel for Functorial Type Theory, Certified Higher Algebra, and Arithmetic Geometry*](./books/pdf/endash-overview-article.pdf) ([Markdown](./OVERVIEW_ARTICLE.md))
- [**Volume 0** — *Functorial Type Theory: Univalent Foundations for Mathematics* (`1.3.0-endash`, Ch. 1–33)](./books/pdf/endash-vol0-foundations.pdf)
- [**Volume I** — *Functorial Type Theory, Volume I: Synthetic & Computational Higher Algebra* (`1.1.0-endash`, Ch. 1–28)](./books/pdf/endash-vol1-higher-algebra.pdf)
- [**Volume II** — *Functorial Type Theory, Volume II: Synthetic & Computational Algebraic Geometry* (`0.8.0-endash`, Ch. 1–26 + Appendices B & C)](./books/pdf/endash-vol2-algebraic-geometry.pdf)
- [**Volume III** — *Functorial Type Theory, Volume III: Synthetic & Higher Computability Theory* (`1.0.0-endash`, Ch. 1–18 + Appendices A & B)](./books/pdf/endash-vol3-higher-computability.pdf)

**npm Packages:**
- [`@hotdocx/endash-kernel`](https://www.npmjs.com/package/@hotdocx/endash-kernel) — Standalone Glued-NbE proof verifier, `.en` parser/elaborator, tactic goal inspector, LCF-certified `BigInt` CAS, CLI (`endash`), STDIO MCP server (`endash-mcp`), `< 215 KiB` gzipped browser engine, and TypeScript `.d.ts` SDK interfaces (`0` runtime dependencies).
- [`@hotdocx/endash-stdlib`](https://www.npmjs.com/package/@hotdocx/endash-stdlib) — Plain-source `.en` (`87` files) & `.ts` (`39` files) standard/mathematical libraries (`8,281` verified `0`-axiom declarations), zero-trust LCF snapshots (`arithmetic.json`, `walking-end.json`, `core-stdlib.json`, `stdlib-en-ensnaps.json`), and Proof-Graph & Tag Atlas (`endash-graph-data.json`).

---

## Overview

`endash` is a standalone proof assistant, Lean 4-compatible `.en` surface language, and LCF-certified computer-algebra system for **Functorial Type Theory** — uniting classical inductive mathematics, Homotopy Type Theory (∞-groupoids, univalence, higher inductive types), directed (∞, 1)- and Gray-categorical mathematics, Grothendieck topoi, synthetic *Higher Algebra*, arithmetic algebraic geometry, and synthetic & higher computability theory with **zero postulated axioms** across **`8,281` machine-checked declarations**.

### Key Highlights

1. **Six-Safeguard Direct Glued-NbE Architecture**:
   - `StrictCat(u)` vs. `GrayCat(u)` universe stratification (`Cat_lax : GrayCat`, preventing middle-four interchange collapse);
   - Canonical eventually-constant bitstream dualities `𝒟 ≅ ℤ₂^* × ℤ₂` (`{ diff: bigint, tail: boolean }`, closed under `homShift` and `familyBaseShift`);
   - Bunched modal contexts (`,` Cartesian product bunches vs. `;` ordered Gray/dependent telescopes);
   - Generic functorial neutral variables `𝐱 :^fun A` for `O(1)`-step ω-categorical functor conversion with untruncated recursive `.atHom` towers;
   - Substitution-stable Kosta Došen composition spines, `Q`-free coinductive ω-transfors (`k ≥ 1`), and 2-periodic polarized `Σ±(K, E)`;
   - Topological-height **Glued NbE (`v-glued` / `v-glued-grpd`)** + `BigInt` `v-nat-lit` numerals + `@[simpl_nomatch]` / `#probe` controlled unfolding.
2. **Full Plain-Source Mathematical Libraries (`0` Postulated Axioms)**:
   - [`stdlib/en/`](./stdlib/en/) — **76 `.en` library modules** across `CategoryTheory/`, `Combinatorics/`, `GroupTheory/`, `HigherAlgebra/`, `AlgebraicGeometry/`, `Computability/`, and `Realizability/`, plus **11 flagship `*Showcase.en` files** (`6,647` verified `0`-axiom declarations, including the Abelian Heart Theorem `HA 1.2.1.11`, Grothendieck Fibrations & Straightening, Barr–Beck, Six Functors & Verdier Duality, `Pic(ℙ¹) ≅ ℤ`, Grothendieck–Riemann–Roch, sharp genus-1 Hasse curve RH `t² ≤ 4q`, the `2611.00789v1` short sign-only Deligne Frobenius Weil bound modulo pre-1993 geometry, choice-free spherical Behrend 3-AP-free sets, Hilbert–Schmidt dispersion + Wolsey greedy, the 4-status de-seamed Dirichlet GRH spine, Higher PCAs, Hyland's Effective Topos `Eff`, Internal Church's Thesis, and the Cantor–Russell Full-Witness No-Classifier Theorem);
   - [`stdlib/ts/`](./stdlib/ts/) — **39 plain `.ts` files** implementing all **22 built-in native standard-library modules** (`1,634` verified `0`-axiom declarations, typed against `./prebuilt/types/sdk.d.ts`).
3. **17 LCF-Certified `BigInt` CAS Tactics**:
   - `cas_matrix_eq`, `cas_snf`, `cas_homology`, `cas_cech_p1`, `cas_ext`, `cas_ext_mul`, `cas_spectral_seq`, `cas_bar_tor`, `cas_hochschild`, `cas_cotangent`, `cas_group`, `cas_hilbert`, `cas_derham`, `cas_cyclic`, `cas_lefschetz`, `cas_theta`, `cas_stepanov`, `cas_smith`, `cas_resultant`, `cas_gauss`, `cas_pca`, `cas_trace`, and `cas_realizer` — every witness reified to explicit Core terms and verified with `0` axioms.

---

## Documentation & Agent Onboarding Map

- [**FORMAL_TYPE_THEORY.md**](./FORMAL_TYPE_THEORY.md) — **Self-contained formal type-theory presentation** (for category theorists & type theorists): Gentzen inference rules, bunched modal contexts, all 7 judgment forms, derivation-indexed `lift_x(e)`, coinductive ω-transfors (`k ≥ 1`), `Q`-free 2-periodic `Σ±`, HIT rules, metatheoretic boundaries, and worked derivations.
- [**LANGUAGE_AND_TOOLING_GUIDE.md**](./LANGUAGE_AND_TOOLING_GUIDE.md) — **Start here to write `.en` proofs or integrate `endash`**: `.en` syntax, declarations, attributes, tactics, CLI (`endash`), MCP Server (`endash-mcp`), and JS/TS SDK (`@hotdocx/endash-kernel` & `@hotdocx/endash-stdlib`).
- [**SPECIFICATION.md**](./SPECIFICATION.md) — Concise formal & algorithmic summary of universes, bitstream duality, bunched modal contexts, coinductive ω-transfors, Došen spines, HITs, univalence, Glued NbE, and LCF CAS verification.
- [**AGENTS.md**](./AGENTS.md) — Dedicated quick-reference SOP for AI/LLM coding & theorem-proving agents (Claude Code, Codex, Antigravity, Cursor).
- [**RESEARCH_PAPER.md**](./RESEARCH_PAPER.md) — Self-contained research paper presenting the direct Glued-NbE calculus, `Q`-free `Σ±`, worked categorical/topos derivations, LCF CAS synthesis, and four-volume results ([PDF](./books/pdf/endash-research-paper.pdf)).
- [**OVERVIEW_ARTICLE.md**](./OVERVIEW_ARTICLE.md) — Concise executive overview outline with independently verifiable public SHA-256 artifact & library pins ([PDF](./books/pdf/endash-overview-article.pdf)).
- [**books/series.json**](./books/series.json) — Four-volume monograph sources, `evidence.json` registers, and literature concordances (`lurie-ha-map.json`, `stacks-ega-map.json`, `rh-spine-map.json`, `higher-computability-map.json`).
- [**formalization.yaml**](./formalization.yaml) — Architectural blueprint & module taxonomy.

---

## Quickstart

### 1. Offline Browser Playground & Monograph Reader (Zero Install)
- Open [`playground/index.html`](./playground/index.html) directly in any modern browser to edit `.en` files, inspect live `line:col` tactic goal states, certify `ℙ¹` Čech cohomology in-browser, and browse the **Proof-Graph & Tag Atlas**.
- Open [`prebuilt/books/index.html`](./prebuilt/books/index.html) for the interactive Four-Volume Monograph & 4-Catalog Blueprint Portal.

### 2. Standalone CLI & MCP Server (from this repository, Node `>= 22.13`)

```bash
# Check any .en module with strict 0-axiom verification
node prebuilt/endash-cli.cjs check stdlib/en/HigherAlgebraShowcase.en --strict-axioms

# Inspect live tactic goals at 1-based line:col
node prebuilt/endash-cli.cjs goals stdlib/en/HigherAlgebraShowcase.en 18:3

# Query literature tags (@[ha], @[stacks], @[ega], @[sga], @[weil], @[rh], @[hct], @[eff], ...)
node prebuilt/endash-cli.cjs tags Deligne

# Search across all 4 monograph volumes & concordances
node prebuilt/endash-cli.cjs book query heartToAbelianCat

# Verify the entire 4-volume monograph series (413 checked claims, 146 literate blocks)
node prebuilt/endash-cli.cjs book check books

# Run public distribution smoke tests
npm test

# Launch the JSON-RPC 2.0 STDIO MCP server for AI agents / IDEs
node prebuilt/endash-mcp.cjs --workspace .
```

### 3. Via npm (`@hotdocx/endash-kernel` + `@hotdocx/endash-stdlib`)

```bash
npm install @hotdocx/endash-kernel @hotdocx/endash-stdlib
npx endash check node_modules/@hotdocx/endash-stdlib/en/FunctorialShowcase.en --strict-axioms
```

```js
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { createVerifier } from '@hotdocx/endash-kernel';

const require = createRequire(import.meta.url);
const stdlibJson = readFileSync(require.resolve('@hotdocx/endash-stdlib/walking-end.json'), 'utf8');
const verify = createVerifier(stdlibJson);

const report = verify(
  'axiom twoLoops : WalkingEnd.encode (WalkingEnd.loop ∘ WalkingEnd.loop) = 2',
  'theorem twoLoops : WalkingEnd.encode (WalkingEnd.loop ∘ WalkingEnd.loop) = 2 := rfl',
);
console.log(report.ok, report.targetTheoremsVerified); // true, ['twoLoops']
```

---

## License

Software, `.en`/`.ts` libraries, and compiled runtime artifacts are licensed under the [ISC License](./LICENSE). The four-volume monograph prose under [`books/`](./books/) is licensed under `CC-BY-SA-3.0`.
