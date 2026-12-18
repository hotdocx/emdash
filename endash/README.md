# `endash` — Direct Functorial Type Theory Prover, Standard Library, & Four-Volume Monograph Series

> **Proof-checking correction in v0.1.6.** Upgrade the kernel and library
> together and recheck proofs validated by earlier versions. Previous
> checkers could identify different path-induction families at a loop and
> accept an invalid equality, including one that contracts the circle.
> A historical receipt alone does not validate a proof under the corrected
> rule. Keep the original inputs for comparison and record a new verification
> result. Monoidal constructors now require preservation of composition and
> naturality of the structure maps.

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
- [`@hotdocx/endash-kernel`](https://www.npmjs.com/package/@hotdocx/endash-kernel) — Standalone Glued-NbE proof verifier, `.en` parser/elaborator, tactic goal inspector, LCF-certified `BigInt` CAS, CLI (`endash`), STDIO MCP server (`endash-mcp`), `< 320 KiB` gzipped browser engine, and TypeScript `.d.ts` SDK interfaces (`0` runtime dependencies).
- [`@hotdocx/endash-stdlib`](https://www.npmjs.com/package/@hotdocx/endash-stdlib) — Plain-source `.en` (`128` files) & `.ts` (`40` files) standard/mathematical libraries (`13,175` verified `0`-axiom declarations), zero-trust LCF snapshots (`arithmetic.json`, `walking-end.json`, `core-stdlib.json`, `stdlib-en-ensnaps.json`), and Proof-Graph & Tag Atlas (`endash-graph-data.json`).

---

## Overview

`endash` is a standalone proof assistant, Lean 4-compatible `.en` surface language, and LCF-certified computer-algebra system for **Functorial Type Theory** — uniting classical inductive mathematics, Homotopy Type Theory (∞-groupoids, univalence, higher inductive types), directed (∞, 1)-, Gray-, native `PseudoCat` weak-(∞, ω)-, 5-law Szlachányi `LaxCat`-, and weak bicategorical/Segal higher category theory (with external `CaTT` globular benchmark interpretation), Grothendieck topoi, synthetic *Higher Algebra*, arithmetic algebraic geometry, and synthetic & higher computability theory with **zero postulated axioms** across **`13,175` machine-checked declarations**.

### Kernel and library scope in version 2.8

The eight kernel files contain 37,716 lines. The checker compares
naturality witnesses, preserves both components under slice lifting and
uses `CatLax 0` for the Gray profile separation. Volume I follows a map
of circle families through evaluation at a point, distinguishes binary
and associator cocycles and constructs the inert then active factorization
of a pointed map. Chapter 8 proves the space-valued word extension theorem
with the empty-list and cons equations. The usual binary homomorphism
equivalence uses a set monoid target.

The directed context development extends version 2.8. Its path induction
rule compares motives at a fresh endpoint and path. Recheck older terms
with this revision before using them as evidence. The library includes
induction over context extensions and over vertex flags. Incoming
WeakPath lifts have a separate computation by path induction.
The monoidal comparison retains functors and natural transformations at
each spine level. See [the syntax guide](LANGUAGE_AND_TOOLING_GUIDE.md)
for a checked example with two dependent extensions.

### Key Highlights

1. **Six-Safeguard Direct Glued-NbE Architecture**:
   - 2D Diamond Profile Lattice `StrictCat(u) ≤ {GrayCat(u), PseudoCat(u)} ≤ LaxCat(u)` (`Cat_lax : GrayCat`, preventing middle-four interchange collapse, paired with native weak `(∞, ω)` `PseudoCat` models `WeakPath(X)` & `TransferPseudoCat`, 5-law Szlachányi `LaxCat`, and 1-strict `core-incl-fun` vs. `pseudo-core-incl` guards);
   - Canonical eventually 2-periodic bitstream dualities `𝒟_{2-per} ≅ ℤ₂^* × ℤ₂²` (`{ diff: bigint, tail: boolean, evenTail: boolean }`, including `OddOpCat` = `op_ω` and `EvenOpCat` = `co_ω` on `StrictCat`/`GrayCat`/`PseudoCat`, and `TotalOp` on directed non-pseudo `LaxCat`, closed under `homShift` and `familyBaseShift`);
   - Bunched modal contexts (`,` Cartesian product bunches vs. `;` ordered Gray/dependent telescopes, with Kernel `v2.8.0` arbitrary `k`-stage `;` Gray currying into `FunCatLax`/`FunCatOplax`/`FunCatGrayOplax`, two-sided Crans–Gray biclosed transpose `flipGray`/`unflipGray`, curried postcomposition `compGray`/`compGrayOplax`/`compGrayRight`/`compGrayCart`, curried precomposition `precompGray`, Gray diagonal `diagGrayLax`, first-class whole & relative Dependent Hom `Homd±`, Street slices `DecIn`/`DecOut`, bilateral Cayley–Yoneda `cayleyLeft`/`cayleyRight`, Lax/Gray Grothendieck totalization `DispSigma`/`DispSigmaContra`, native comma ω-categories `CommaCat`/`OplaxCommaCat`/`CartCommaCat`, and spine-normalized concrete comprehension `StructCat`);
   - Generic functorial neutral variables `𝐱 :^fun A` for `O(1)`-step ω-categorical functor conversion with untruncated recursive `.atHom` towers;
   - Substitution-stable Kosta Došen composition spines, `Q`-free coinductive ω-transfors (`k ≥ 1`), and 2-periodic polarized `Σ±(K, E)`;
   - Topological-height **Glued NbE (`v-glued` / `v-glued-grpd`)** + `BigInt` `v-nat-lit` numerals + `@[simpl_nomatch]` / `#probe` controlled unfolding.
2. **Full Plain-Source Mathematical Libraries (`0` Postulated Axioms)**:
   - [`stdlib/en/`](./stdlib/en/) — **116 `.en` library modules** across `CategoryTheory/`, `HigherCategory/`, `Combinatorics/`, `GroupTheory/`, `HigherAlgebra/`, `AlgebraicGeometry/`, `Computability/`, and `Realizability/`, plus **12 flagship `*Showcase.en` files** (`11,541` verified `0`-axiom declarations, including first-class whole & relative `Homd` & 5-law Szlachányi skew slice closure + bilateral Cayley–Yoneda + four `0`-axiom sharpness countermodels, native `WeakPath(X)` with all 9 facets of Stasheff's `K_5` & untruncated all-`ω` `SpanPseudoCat : PseudoCat 2`, `diagGrayLax` middle-four interchange & full 2D Diamond separation, `WeakFunCat` for pseudo targets and coherent prism composition for strict targets & the Qualified Coherence Triad, two-sided Crans–Gray biclosed `compGray`/`flipGray`/`precompGray` interchangers, `DispSigma` Lax/Gray Grothendieck totalization, native `CommaCat` comma ω-categories (`commaSquareTransf`, `commaUniversalEquiv`, pure Regime-1 `Cat.Adjunction` Street–Chevalley fibrations `IsNativeChevalleyFibration`), spine-normalized concrete `StructCat` `StrictCat 1` comprehension (`SetCat`, `PointedSetCat`, `MonoidCat`, `CommRingCat`, `AffSchemeCat`, `RModCat`, `freeForgetMonoidAdj`, & Algebraic SIP `monoidCat_isUnivalentNativeInfty1Cat`), & synthetic 3D Gray cubes, Ara–Guetta covariant/contravariant lax arrow/comma & `Nat`-iterated Gray cube ω-categories, full simplicial `DeltaCat1` with degeneracies, `PathOut` Street-oriental lax ω-functors, internalized slice-action lax functors, Bénabou's `LaxFunctor2 Terminal2Cat C ≃ MonadIn2Cat C`, the 2x clock-divider `NormalLaxFunctor2` & native `ClockDiv2Native`, directed `SkewCat` & Bénabou `Bicat` `(a ∘ -)` Cayley–Yoneda self-representation, general `Bicat` morphisms, non-icon transformations, modifications, propositional `IsAdjEquivBicat`, global `YonedaStrict2Cat B` biequivalence, globally univalent bicategories `UnivCat1Bicat` & `DispBicat` modular total univalence, transport-free `NativeDispCat` & Street–Chevalley adjoint fibrations, the generic Emergent Adjoint-Mate `PseudoFunctor` Doctrine `pseudoFunctorOfLeftAdjointsToStrict` & transport-free native `StrictCat` `nativePseudoFunctorOfLeftAdjoints`, cloven Grothendieck fibration straightening–unstraightening `ClovenDispFibration1 ↔ PseudoFunctor` & lax `∫_C F`, contravariant `QCoh` tensor-pullback `PseudoFunctor` over `QCohFibCat1 → AffSchemeCat1`, directly on native `RModCat` / `AffSchemeCat` (`qcohNativeAdjunction`, `qcohNativePullbackPseudo`), and as first-class `QCohNativePseudoFun : PseudoFun (Op AffSchemeCat) (CatCart 1)`, native synthetic `(∞, 1)`-categories on `StrictCat` (`grpdCat0_isUnivalentNativeInfty1Cat`, `pathCat_isUnivalentNativeInfty1Cat`, `nativeInfty1SIP`, & `nativeInfty1Nerve` equivalence with `IsCompleteAllNSegalSpace`), external `CaTT` `WType` globular pasting benchmark schemes (`by cas_pasting`, `cattTermEq_sound`, `piOmegaPasting_isContr`, & structural `WeakPath(X)` interpretation `evalCatt1InWeakPath_subst`), all-`n` Rezk Complete Segal `(∞, 1)`-spaces & `Strict2Cat` / weak `Bicat` Duskin thin 2-complicial `(∞, 2)` nerves, the Abelian Heart Theorem `HA 1.2.1.11`, Barr–Beck, Six Functors & Verdier Duality, `Pic(ℙ¹) ≅ ℤ`, Grothendieck–Riemann–Roch, sharp genus-1 Hasse curve RH `t² ≤ 4q`, the `2611.00789v1` short sign-only Deligne Frobenius Weil bound modulo pre-1993 geometry, choice-free spherical Behrend 3-AP-free sets, Hilbert–Schmidt dispersion + Wolsey greedy, the 4-status de-seamed Dirichlet GRH spine, Higher PCAs, Hyland's Effective Topos `Eff`, Internal Church's Thesis, and the Cantor–Russell Full-Witness No-Classifier Theorem);
   - [`stdlib/ts/`](./stdlib/ts/) — **40 plain `.ts` files** implementing all **22 built-in native standard-library modules** (`1,634` verified `0`-axiom declarations, typed against `./prebuilt/types/sdk.d.ts`).
3. **18+ LCF-Certified `BigInt` & Globular CAS Tactics**:
   - `cas_matrix_eq`, `cas_snf`, `cas_homology`, `cas_cech_p1`, `cas_ext`, `cas_ext_mul`, `cas_spectral_seq`, `cas_bar_tor`, `cas_hochschild`, `cas_cotangent`, `cas_group`, `cas_hilbert`, `cas_derham`, `cas_cyclic`, `cas_lefschetz`, `cas_theta`, `cas_stepanov`, `cas_smith`, `cas_resultant`, `cas_gauss`, `cas_pca`, `cas_trace`, `cas_realizer`, and `cas_pasting` — every witness reified to explicit Core terms and verified with `0` axioms.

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
# Check a module with strict 0-axiom verification
npm run check:module -- stdlib/en/HigherAlgebraShowcase.en --strict-axioms

# Inspect live tactic goals at 1-based line:col
node prebuilt/endash-cli.cjs goals stdlib/en/HigherAlgebraShowcase.en 18:3

# Query literature tags (@[ha], @[stacks], @[ega], @[sga], @[weil], @[rh], @[hct], @[eff], ...)
node prebuilt/endash-cli.cjs tags Deligne

# Search across all 4 monograph volumes & concordances
node prebuilt/endash-cli.cjs book query heartToAbelianCat

# Verify the entire 4-volume monograph series (418 checked claims, 155 literate blocks)
npm run book:check

# Run public distribution smoke tests
npm test

# Launch the JSON-RPC 2.0 STDIO MCP server for AI agents / IDEs
node prebuilt/endash-mcp.cjs --workspace .
```

The repository scripts reserve 4 MiB of JavaScript stack for deeply nested
proofs. Use a process stack of at least 8 MiB for these commands. On Node
22.23.5 the default JavaScript stack can overflow while loading a CaTT
module. A book check can then report a missing evidence owner even when
its file exists. In the original v0.1.6 archive use
`node --stack-size=4096 prebuilt/endash-cli.cjs book check books`.
See [Deep module checks](./LANGUAGE_AND_TOOLING_GUIDE.md#deep-module-checks)
for the command to use with an npm installation.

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
