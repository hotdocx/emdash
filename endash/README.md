# `endash` — Direct Functorial Type Theory Prover, Standard Library, & Four-Volume Monograph Series

> **Endash 0.5.0 · 2 January 2027 · Preliminary coverage.**
> The v3 kernel checks directed constructions, computational paths,
> J and univalence together by default. The joint replay verified
> 3,905 distinct declarations from 153 source modules, five native
> modules and two showcases, with no declared axioms. The distribution
> includes additional sources still being migrated. Some imports fail.
> The four volumes retain earlier evidence and examples. Their full
> audit and the full regression suite are pending on this kernel.
> Counts for the previous edition describe that edition only.

> **Recheck earlier proofs.** Earlier development builds
> accepted a type at a level too low for its elements and could lose
> the target of a higher presheaf action. Both failures allowed closed
> contradictions. Rebuild from the original sources. The previously distributed
> v0.1.6 checker could accept a closed term of Empty by losing a higher
> comparison in a comma construction. Its path-induction fix concerned
> a different issue. Check prior proofs again from source with a
> corrected kernel and matching library. Package version strings alone
> do not establish which checker ran. Version 0.3.0 corrected the
> v0.2.0 comparison of composites with identity transformations.
> Use the version and two source
> digests in `prebuilt/release-manifest.json` to identify the checker.
> The [measurement record](./prebuilt/measurements.json) lists the
> modules in this release’s replay under `unified`.
> An axiom-free conditional theorem still requires its inputs.

> **Earlier path-induction correction in v0.1.6.** Upgrade the kernel and library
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

## Package interfaces

Install both packages at the same version. Version 0.3.0 introduced
weak categories, weak and lax maps and the coherent transformation
Hom into the kernel. Recheck original sources and regenerate snapshots.
The proof language and some library interfaces have changed.

The library now calls the truncated suspensions of the two-point
type `Realizability.TruncatedSphere`. The earlier name suggested a
delooping of a group of order two. Already at the first suspension,
the square of the generating loop has winding number two and cannot
be reflexivity. Volume III, Chapter 17 gives the proof.

- [`@hotdocx/endash-kernel`](https://www.npmjs.com/package/@hotdocx/endash-kernel) — Standalone Glued-NbE proof verifier, `.en` parser/elaborator, tactic goal inspector, LCF-certified `BigInt` CAS, CLI (`endash`), STDIO MCP server (`endash-mcp`), browser engine, and TypeScript `.d.ts` SDK interfaces (`0` runtime dependencies).
- [`@hotdocx/endash-stdlib`](https://www.npmjs.com/package/@hotdocx/endash-stdlib) — The matching library, including 599 source modules and twelve showcases. The snapshots cover the selected foundations.


---

## Computing with paths

Use a matching build of the v3 kernel and library. The same
[directed family](./LANGUAGE_AND_TOOLING_GUIDE.md#computational-paths-in-directed-families)
can use computational paths, path induction, univalence and signed
totals of weak maps. `WPath X` presents the paths of a type and
`WSpaces` classifies types and functions. A Cartesian action requires
a justified strict presentation. For two independent changes in
reverse order use the [transport comparison](./LANGUAGE_AND_TOOLING_GUIDE.md#transport-under-a-function-type)
`Transport.interchange`.

```sh
node prebuilt/endash-cli.cjs check Foundations.Winding
node prebuilt/endash-cli.cjs eval Foundations.CircleFamily 'Circle.encodeBase SpaceLabels.control'
node prebuilt/endash-cli.cjs check stdlib/en/Native/Degree.en
node prebuilt/endash-cli.cjs eval Native.Literal Literal.direct
node prebuilt/endash-cli.cjs eval Native.Degree Measure.answer
```

The first example tracks a label winding twice. The two
[ordinary computations](./LANGUAGE_AND_TOOLING_GUIDE.md#ordinary-path-induction)
evaluate to `false` and `inl 4`.

<!-- unified replay -->
The verified examples include `Native.univalence`,
`CoherentYoneda.equiv`, the conditional space-valued and dependent
results in `Yoneda.SpaceYoneda`, and the clock equivalence
`WalkingEnd.homEquivNat`. The two-tick proof uses a comparison.
The graph proof of univalence and the signed totals use the same
kernel as the directed interval and its noninvertible edge.
<!-- end unified replay -->

`Native.univalence` reports no declared axioms.
Its trusted basis includes two telescope paths and transport laws of
univalence strength. Computation depends on the motive. General
substitution stability, normalization and a global model remain open.

## Overview

Endash implements a functorial dependent type theory for weak
ω-categories, weak or lax ω-functors and iterated lax transformations,
with a computational strict fragment. Its coherent mapping category
also supports transformations whose mixed comparisons have chosen
reversals. The word “weak” here refers to the specified unit,
composition and higher comparison data. A general model theorem
for weak higher categories remains open.

A simple way to see the difference is to choose two parallel
arrows in one fibre over a base arrow. A surface between them
lives in the Hom of that fibre. Vary the base arrow as well and
the old boundary must be transported. The [language guide](./LANGUAGE_AND_TOOLING_GUIDE.md#working-with-weak-and-lax-endpoints)
walks through this example.

### The unified calculus and its library

Use `WeakMap` and `LaxMap` for the two strengths of functor.
`WCoherent` retains weak maps and gives their coherent transformations.
Use `fun^w` when a body describes an action on changing arguments.
Evaluating a coherent transformation on an identity is the starting
point of the higher Yoneda calculation in Volume 0, Section 29.11.

The library also studies specified presentations with additional
lift data. See the [whole incoming action](./stdlib/en/HigherCategory/IncomingData.en)
and [outgoing action](./stdlib/en/HigherCategory/OutgoingData.en).
Each continuation there needs a comparison of the required direction.

The eight kernel files contain 35,320 lines. The checker compares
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
lifts on `Ambient.paths` have a separate computation by path induction.
The monoidal comparison retains functors and natural transformations at
each spine level. See [the syntax guide](LANGUAGE_AND_TOOLING_GUIDE.md)
for a checked example with two dependent extensions.

A path between ordinary parameter tuples transports the source
diagram. The directed action then takes place in the target diagram.
At reflexivity it gives the original action. See
[the moving Hom example](./stdlib/en/HigherCategory/MovingHom.en)
for a comparison that still acts on its remaining arguments.

### Scope of this release

Use `WPath` for paths in a type and `WSpaces` for spaces and maps.
For example, `Foundations.Family` turns a family of types into a
directed family with two signed totals. At each new Hom the
construction retains the data at both earlier endpoints. The
composition of paths is ordered. An interchange of independent
inputs is witnessed by a path. A strict Cartesian action needs
a separately checked presentation.

Recheck earlier files from source. Free inversion, general
sheafification and some of their application libraries still
need migration. The full book checker can fail at these imports.
For an earlier compatible pair, install both packages at 0.4.0.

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
npm run check:module -- Foundations.Winding

# Inspect live tactic goals at 1-based line:col
node prebuilt/endash-cli.cjs goals stdlib/en/Foundations/Family.en 1:1

# Report the declared axioms for the univalence proof
node prebuilt/endash-cli.cjs axioms Native.Universe Native.univalence

# Search across all 4 monograph volumes & concordances
node prebuilt/endash-cli.cjs book query heartToAbelianCat

# Full book audit, pending migration of the remaining examples
# npm run book:check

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
npm install --save-exact @hotdocx/endash-kernel@0.5.0 @hotdocx/endash-stdlib@0.5.0
npx endash check node_modules/@hotdocx/endash-stdlib/en/Native/Degree.en
npx endash eval Native.Degree Measure.answer
npx endash check Foundations.Winding
npx endash check node_modules/@hotdocx/endash-stdlib/en/CircleShowcase.en
```

```js
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { createVerifier } from '@hotdocx/endash-kernel';

const require = createRequire(import.meta.url);
const stdlibJson = readFileSync(require.resolve('@hotdocx/endash-stdlib/walking-end.json'), 'utf8');
const verify = createVerifier(stdlibJson);

const report = verify(
  'import Computability.Clock\naxiom twoLoops : WalkingEnd.encode (WalkingEnd.loop ∘ WalkingEnd.loop) = 2',
  'import Computability.Clock\ntheorem twoLoops : WalkingEnd.encode (WalkingEnd.loop ∘ WalkingEnd.loop) = 2 := WalkingEnd.twice',
);
console.log(report.ok, report.targetTheoremsVerified); // true, ['twoLoops']
```

---

## License

Software, `.en`/`.ts` libraries, and compiled runtime artifacts are licensed under the [ISC License](./LICENSE). The four-volume monograph prose under [`books/`](./books/) is licensed under `CC-BY-SA-3.0`.
