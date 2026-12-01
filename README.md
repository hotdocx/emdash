# emdash — Functorial Type Theory

**Read the book:**
[*Functorial Type Theory: Univalent Foundations for Mathematics*](./docs/emdash-book.pdf)
· [Zenodo record and DOI](https://doi.org/10.5281/zenodo.21544186)
· [Live integrated reviewer](https://hotdocx.github.io/emdash/)
· [**endash** standalone prover & 3-volume monograph (`v0.1.1`)](./endash/README.md)

emdash is a research programme and executable formalization for functorial
type theory: categorical action is part of the computational language rather
than an external structure added after the fact. The development combines
dependent type theory with categories, directed families, functors,
transfors, and higher cells, using cut-elimination-inspired operations so
that functoriality and naturality can compute.

The current foundations use strict ω-categories, strict functors, and
conventional lax transformations. Public `Hom_Cat` is `Functor_cat`;
admitted dependent families and represented Hom use `Cat_cart`. The direct
Homd ladder preserves its whole y-transformation, and dimension-one, higher
and total dualities are distinguished explicitly. The
[current Foundations account](./emdash2/reports/EMDASH_FOUNDATIONS.md) gives
the actual types and computational boundaries.

For a fresh math thread, read the [repository guidance](AGENTS.md) and the
[native SOP](emdash2/AGENTS.md), then locate the declaration and its first
consumer in the checkout you will edit. The [main handoff](docs/EMDASH_FOUNDATIONS_MAIN_HANDOFF.md)
gives the checker setup, the qualified face-indexed nerve entry and the
deferred proofs for a later resumption.
For continuing the maintenance review, start with the [phase two handoff](docs/EMDASH_REPOSITORY_READINESS_PHASE_2_HANDOFF.md).

The long-term product direction is an **open-source, AI-native, cloud-capable
scientific computing system in the TypeScript ecosystem**, with integrated
functorial type theory and proof development. Users should be able to compute,
construct and reuse mathematical objects, develop theory about them, visualize
results and share reproducible work. TypeScript supplies general programming;
explicit Core retains the mathematical checking boundary. Formal reasoning
about scientific objects does not require certifying every backend algorithm.
See the [scientific computing strategy](./docs/EMDASH_SCIENTIFIC_COMPUTING_STRATEGY.md).

The **algebra goal assistant** is the first delivered workflow. Its
[local plugin](./plugins/emdash/README.md) supports exact polynomial computation,
source-derived views and native/internal complex reuse through shared CLI/MCP
operations. The [cloud companion](./plugins/emdash-cloud/README.md) uses
GetPaidX/LastRevision's generic workspace execution service for direct
TypeScript programs and optional immediate Codex tasks. Its scientific browser
view supports source editing, exact results, plots, retained reuse and export
over a portable project. Broader scientific domains remain future work. See the
[product orientation](./docs/EMDASH_ALGEBRA_GOAL_ASSISTANT_ORIENTATION.md) and
[Codex plugin plan](./docs/EMDASH_ALGEBRA_GOAL_ASSISTANT_PLUGIN_PLAN.md).
The long-term native CAS/checker direction is independent of Singular and
Lambdapi; current profile-specific conformance requirements remain in force.
The [release ledger](./docs/EMDASH_LOCAL_CLOUD_RELEASE_PLAN.md) records npm,
Codex plugin and hosted deployment identities and their verification status.

The active development now carries that calculus into local geometry:
Cat-valued presheaves, ordinary sieves and sites, a direct fixed-site
sheafification construction, universal-property commutative algebra, affine
geometry organized by the invertibility sieve $D_R(f)$, site-relative
schemes, and a supplied projective-line presentation. These layers keep
representability, locality, and construction hypotheses explicit.

A native TypeScript algebra engine now complements that formal layer with
exact polynomial/module algorithms and categorical whole-operation lowering.
Typed proof–CAS bindings retain the actual presentations, relation witnesses
and universal choices. Whole kernel/cokernel adjunctions are the primary
interface for H, the connecting transformation δ and categorical exactness.
The native LES and general snake both have checked displayed proof–CAS
certificates for nonsplit polynomial-module computations. The
[worked book example](./emdash2/book/chapters/31-additive-abelian-and-homological-computation.md#homology-nonsplit-worked-example)
and [native final audit](./docs/TYPESCRIPT_EMDASH_NATIVE_UNIVERSALITY_FINAL_AUDIT.md)
explain both the connection and its supplied-model assumptions. Native affine
localization and varying-ring Čech cochains are also available; Čech
cohomology is not yet supplied by that cochain layer.

The ordinary universality layer now constructs whole unit/counit data from a
Hom comparison and introduces the existing `Adjunction` interface while
retaining its native computation heads. A whole classifier Γ and the
comparison H_family≅H_native∘Γ preserve coherent homology inputs and their
selected inverses. The [universality final audit](./docs/TYPESCRIPT_EMDASH_CATEGORICAL_UNIVERSALITY_FINAL_AUDIT.md)
record the ordinary qualification and the separate higher-profile boundary.

Its universal-construction layer now also combines whole monad extension with
selected finite Cartesian and indexed computation. A chosen product functor,
whole projections, pairing, and a terminal-arrow transfor support Došen-style
triangular cuts. In slices, postcomposition, chosen pullback base change, and
selected dependent products form the internal chain
`Sigma_u |- u* |- Pi_u`, with whole mate action and no manually stored
pullback-cone square.

Its groupoidal layer now also contains an opaque Circle HIT and a checked
encode--decode equivalence between its based loop space and the integers,
together with the concrete WalkingEnd-to-Circle nonnegative comparison and a
coherent product-transport closure theorem. The existing extracted compositor also has a checked readable path-level
comparison with the usual `ap`/path-composition presentation and retained
higher action. Public functors are strict; the readable path comparison does
not make ordinary `ap` equations new runtime rewrites. A classified computational truncation reflector now supplies
restricted point-computing elimination and recursor-derived whole map action;
its first concrete consumer proves the Circle merely connected and its set
truncation contractible, without choosing global based paths or replacing the
truncated carrier judgmentally by `Unit`. Category-indexed
`Groupoidify(C)` has a whole unit and a target-side equivalence between maps
out of the realization and path-valued functors on `C`; specialization
recovers the groupoidal Interval from the directed WalkingArrow. A selected
strict-object/lax-arrow Gray profile then derives a nonidentity walking-square
interchanger from whole internal laxity. Its checked coordinate swap is a
classified `LaxTransfor` arrow and gives an iterable whole transformation
graph whose capped arrows compute to the literal square
`G[g] o epsilon[x] ==> epsilon[y] o F[g]`. The classified view makes the
pre/right leg compute and retains the post/left cell as its filler. The graph
beta retains its reviewed overlap with normal identity computation; generic functor identity/composition is strict, while stronger transformation
naturality requires its actual profile or a justified named computation. Fixed-bracketing positive
Gray cubes and an internal Nat-recursive decoder then reach native cubical
levels. Dimensions one
through three, the selected `I tensor_R I` direction, four square edges, six
cube faces, and arbitrary-variable-dimension recursion are checked. This is
the earlier positive Gray decoder. The installed face-indexed nerve comparison
now has actual inverse data and both inverse laws on the selected biclosed
profile. Source functoriality and the packaged groupoidification adjunction,
general tensor coherence and full Gray monoidality are separate questions.
[Whole native and geometric nerves](emdash2/reports/EMDASH_FOUNDATIONS.md#whole-native-and-geometric-face-indexed-nerves)

An internal semisimplicial substrate now complements that local cell calculus:
computing face codes form an augmented injective simplex category; iterated
joins and Yoneda give distinct geometric and representable simplices; the
boundary and three horns of the two-simplex are ordinary sieves; and a bounded
path-groupoid 2-nerve computes all three horn fillers. Categorical decalage
adds whole base and cone-tip observations and selected levelwise cone fibres.
A variable-dimension decoder now realizes every nonempty skip/keep face code
by recursive join maps; its whole identity/composition laws remain gated by
join uniqueness. On the dependent side, one `homd_`/Sigma action now exposes
both compositor triangles and an iterable tetrahedron map whose dependent
component is the next internal-action projection. The generic compositor of
the represented family now also supplies a whole source associator. Typed
stable-owner comparisons expose a directed cell from `(h o g) o f` to
`h o (g o f)` in every target category; its Path specialization is invertible
even when the global associativity prototype is disabled. For a
constructor-visible three-edge Sigma spine, that same cell projects as the
native `(kappa,lambda)` tetrahedron input, maps through the existing dependent
action componentwise, and retains another hom action. More globally, flagged
native simplex classifiers through dimension three now iterate `PathOut_cat`;
their whole map action is derived recursively from ordinary functor action,
and visible boundaries expose all edges, triangular faces, the fourth face,
and the top dependent filler without a parallel simplex record. The
dimension-four acceptance level is also active: it derives another whole
`PathOut` action, exposes tetrahedral faces through 0234, and deliberately
retains the final 1234/top-filler frame so the later internal code carries
recursive readable endpoint views. Degeneracies and generic-dimensional
horns/Kan filling remain open. The full displayed-cell comparison for this
flagged construction has its own scope. The installed augmented
semisimplicial comparison uses the whole face-indexed coefficient families
described in [Foundations](emdash2/reports/EMDASH_FOUNDATIONS.md#whole-native-and-geometric-face-indexed-nerves).

That finite pattern now has an internal code. Codes are intrinsically indexed
by their decoded category: zero is indexed by `C`, and a successor at flag
`x : Obj(K)` is indexed by `PathOut_K(x)`. Consequently decoding does not
interpret arbitrary category syntax. Selected codes recover the native
classifiers through dimension four, existing `FaceCode` supplies boundary
references, and typed endpoint-view packages preserve the formal/readable
distinction discovered at dimension four.

Mapped decoding is functorial as well as internal. Given `F : C -> D`, the
code action recursively maps every stored flag, returns a target code over
`D`, and reuses the existing whole `pathout_map_func` at each successor. The
selected codes compute back to the native maps through dimension four, and a
further hom action remains available; no parallel simplex-map calculus is
introduced.

Nonempty semisimplicial faces now act on the same codes. The existing
skip/keep `FaceCode` recursively selects either a face of the fixed flag, the
corresponding face of the target simplex, or the whole outgoing-path image.
This computes all three edges of a visible triangle and retains higher action.
Visible face composition is preserved by the existing code owner; generic
opaque whole-functor uniqueness remains an explicit later comparison.

The ordinal comparison is now constructive in variable dimension. The
triangle and tetrahedron slices expose their ordinary faces and dependent top
cells; the four-simplex is constructed by repeated whole `PathOut` lift,
maps under every `H : Functor(Delta[4],C)`, and exposes all five
tetrahedral cofaces. A genuine Nat recursion then constructs one canonical
intrinsic source for every `Delta[n]`. Arbitrary-target observation and
nonempty-face access reuse the existing mapped decoder and `FaceCode`
action, with selected computations checked through dimension four and another
higher action retained. The current `DependentSimplexObservation(C,n)` is
an object package; a whole `DependentSimplex_cat(C,n)` and its
mapping-category equivalence with `Functor_cat(Delta[n],C)` remain future
work.

The same internal-hom/Sigma architecture now has a fully varying cubical
counterpart. For the admitted whole family
`E : T(K1) → Cart(K2,Cat_cart)`, Cartesian Sigma formation and total fibre
duality produce a family over O(K1). The existing `homd_int` and an outer
total dual then give the derived lax-arrow category.
Iterating that category gives native edges, squares, cubes, and arbitrary
dimensions. The internal augmented semicube category uses `{L,R,*}` face
codes, its whole nerve computes the native levels, and Yoneda standard
semicubes decode through that same nerve action to the native face functors.
Thus the combinatorial and dependent-hom presentations are connected
internally without a primitive cube category or a second totalization theory.
The direct Yoneda object slice sends a native cube to its coherent face family
and evaluates back at the identity face. Independently, strict realizations of
the fixed-bracketing Gray cubes decode into the same native levels by curry,
walking-generator action, whole transformation graphs, and a canonical level
shift. These are complementary object-level adequacy results, not yet an
equivalence of mapping categories.

The current v3.2 edition is a checked development draft and a working,
bounded product—not a finished foundation, complete proof assistant, or claim
of global metatheory.

[![The Functorial Type Theory book on an ivory study desk, with a QR code linking to the emdash repository.](./.github/assets/emdash-book-ivory-study-desk-qr.png)](./docs/emdash-book.pdf)

## Read And Review

The checked-in overview is
[*Functorial Type Theory: An Executable Architecture for Directed Dependency*](./docs/emdash3_2.pdf)
(0.4.2-dev). The checked-in edition of
[*Functorial Type Theory: Univalent Foundations for Mathematics*](./docs/emdash-book.pdf)
is 0.10.2-dev, also available as [assembled Markdown](./docs/emdash-book.md).
The local draft sources are book 0.11.0-dev and overview 0.5.0-dev and
include the face-indexed comparisons. [Draft handoff](docs/EMDASH_FOUNDATIONS_MAIN_HANDOFF.md)
· [Earlier archived book and DOI](https://doi.org/10.5281/zenodo.21544186)
The active mathematical source is
[`emdash2/emdash3_2.lp`](./emdash2/emdash3_2.lp), together with its one-way
extension modules under `emdash2/`. The maintained code repository is
[hotdocx/emdash](https://github.com/hotdocx/emdash); the archived book and
ongoing source need not have the same version date.

Use the
[live integrated reviewer](https://hotdocx.github.io/emdash/)
to elaborate the bounded categorical syntax, inspect explicit Core and
computation, run the three-panel research report, and read the book in the
same client-side workbench.

To run that reviewer locally after bootstrapping a fresh checkout:

```bash
./scripts/bootstrap-worktree.sh
./scripts/pnpmw run reviewer:dev
```

For a compact terminal walkthrough of the same architecture:

```bash
./scripts/pnpmw run demo:external-review
```

The [foundations and DevOps review](./docs/TYPESCRIPT_EMDASH_FOUNDATIONS_DEVOPS_AND_CONTINUATION_REVIEW.md)
records the earlier qualification boundaries. The
[action-profile acceptance audit](./docs/EMDASH_ACTION_PROFILE_INTEGRATION_FINAL_AUDIT.md)
records the qualified reimplementation on the dedicated integration branch;
the [main integration review](./docs/EMDASH_ACTION_PROFILE_MAIN_INTEGRATION_REVIEW.md)
records the compatibility assessment, refreshed book and local fast-forward.

The browser workbench is published from `main` by GitHub Pages. It is wholly
client-side and does not require a Lambdapi process or other production
backend.

## What The Reviewer Shows

The reviewer brings four parts of the project into one place:

- an outer dependent logical framework, including a Sigma-telescope example;
- ordinary, natural, displayed-functorial, and displayed-natural categorical
  binders in their reviewed profiles;
- readable source, backend-neutral explicit emdash Core, inferred types,
  structural lowering, computation, and source-located failures; and
- the mathematical book alongside the executable examples and preserved
  minimal-Core playground.

The examples include nested functorial abstraction, a genuinely dependent
displayed chain, and a displayed-natural telescope whose named variables cross
one Sigma dependency. They are intended to expose the architecture and its
present boundary, not to simulate completion of the book's entire notation.

## AI-Native Proof And Workspace Foundation

The local TypeScript/emdash layer now also provides a source-first foundation
for AI-authored developments: immutable proof plans, stable named goals,
fingerprinted checked artifacts, exact module/fragment workspace graphs,
locked mounted-file verification with offline cache reuse, finite explicit-
dictionary selection, and stable paper/diagram/proof bindings. These features
include a checked contextual `have` whose fact stays visible as a named source
obligation even when unused, plus root-scoped typed-term `refine` templates
which expand to ordinary `have`/`exact` plans. Fresh replay also derives a
portable direct-dependency graph over stable named open goals without changing
the proof artifact. A browser-safe two-revision semantic diff now checks both
declaration workspaces while leaving proof source inert, reports exact
declaration and structural dependency impact, and conservatively identifies
unchanged proofs which require recheck—even when the current proof no longer
checks. Selected-proof maintenance can then replay one exact current proof,
project stable rejection diagnostics, and propose freshly checked `exact` or
one-step-`apply` replacements for an open named hole. Acceptance returns an
ordinary stale-safe plan patch and fresh replay evidence; persisting the
changed source and refreshing its outer fingerprint remain explicit caller
actions. These features lower to backend-neutral explicit Core and use the
TypeScript checker; they do not require a resident proof server, MCP round
trip, or Lambdapi process.

Ask the repository itself for the exact implemented and deferred envelope:

```bash
./scripts/emdash capabilities --format text
./scripts/emdash check --format text
./scripts/emdash goals --format text
./scripts/emdash workspace check \
  --project-root /absolute/project \
  --data-root /absolute/data

# Explicitly execute the demo management module as a macro, then check only
# its materialized canonical data through the general development command.
node --require ts-node/register \
  examples/v3_2_ai_proof_development_source.ts \
  > /absolute/project/emdash.proof-development.source.json
./scripts/emdash development goals \
  --project-root /absolute/project \
  --format text
./scripts/emdash development graph \
  --project-root /absolute/project \
  --format text
```

The legacy proof commands deliberately exercise a fixed checked proof module;
`workspace check` accepts only canonical locked workspace files; and
`development check|goals|build|graph` accepts only the fixed canonical
proof-development file under an explicit real root. It never imports the
management module or discovers an ambient project. The capability record
states those scopes rather than presenting this qualified local foundation as
an unrestricted host-language sandbox. In the browser reviewer's evidence
view, **Check paper proof states** replays the release-pinned examples and
keeps the named open goal visibly incomplete.

The detailed trust boundary, validation history, and consumer-gated next work
are in the
[`proof-assistant and goal-graph plan`](./docs/TYPESCRIPT_EMDASH_PROOF_ASSISTANT_AND_GOAL_GRAPH_PLAN.md).

## Architecture And Authority

| Layer | Present role |
| --- | --- |
| Active Lambdapi v3.2 development | Authors and checks the categorical declarations, computation rules, and proof-time comparisons. It remains the mathematical authority. |
| TypeScript surface and explicit Core | Recursively elaborates a reviewed direct-TypeScript and textual surface into backend-neutral explicit owners. |
| Generic TypeScript dependent LF | Checks explicit Core, performs conversion and bounded reduction, and runs entirely in the client for the reviewer profile. |
| Lambdapi conformance route | Optionally emits deterministic judgments and compares selected results with the active kernel. It is a development oracle, not a production backend. |
| Native algebra and categorical programs | Execute exact algorithms over explicit presentations, retaining whole results and their prerequisite/lowering information. Heavy CAS work is not hidden in Core conversion. |
| Proof–CAS realization | Reifies selected data and records explicit equation/provider/model bindings. It does not automatically construct a closed coherent model or verify every native algorithm. |

The TypeScript implementation is therefore a real small checker/evaluator,
but only for its recorded profile. Readable syntax may omit parameters that
bidirectional typing can recover; it may not invent categorical action or
external naturality evidence when no internal construction owns it.

## Current Boundaries

- Local `main` includes the corrected foundations and the checked face-indexed
  cubical and simplicial nerve MVP. The explicit Pi/Sigma frontend repair
  passes its affected scopes. The local book and overview describe the
  structural assumptions and both indexed comparisons. Degeneracies and raw
  higher-cell reconstruction are deferred. The [main handoff](./docs/EMDASH_FOUNDATIONS_MAIN_HANDOFF.md)
  records the open full-suite gates and how to resume the work.
  The historical Empty diagnostics concern the pre-migration profiles.
  Global consistency remains an open metatheoretic question.
- The text adapter is not a parser for every notation in the book or for
  arbitrary Lambdapi source. It accepts the reviewed mathematical
  constructions and fails closed outside them.
- Displayed contexts support arbitrary finite depth in the canonical ordered
  sibling/Sigma normal form, including displayed-functorial and displayed-
  natural witnesses, together with qualified depth-generic finite
  Hom-category recursion. Arbitrary dependency or variance DAGs, general mixed
  introduction/curry, exchange across dependency, and unrestricted displayed
  coherence remain open.
- The remaining Lambdapi library has not been proven mechanically
  transferable as one batch. Bulk transfer qualification is deliberately
  deferred to a future goal.
- Direct cover completion constructs a fixed-site Cat-valued sheafification
  reflector. A commutative-ring lift, left exactness, and base-change
  semantics are not yet derived from it.
- The affine and site-relative scheme layers retain supplied structure-sheaf
  and locality capabilities. The projective-line package retains its global
  object and actual overlap; representation-independent schemes, graded
  `Proj`, and general projective space remain open.
- Whole K/Q/H and δ use supplied adjunction-model, normality and
  interpretation contracts. The native displayed LES/snake certificates
  derive output exactness without a new output assumption. The large
  six-term package comparison and earlier symbolic zero-endpoint experiment
  remain deferred; the retained ordinary finite-window iterator is a
  separate reference interface. The [consolidation review](./docs/TYPESCRIPT_EMDASH_CATEGORICAL_CORE_CONSOLIDATION_REVIEW.md)
  records reusable categorical owners, qualified retirement of superseded
  wrappers, and retained ordinary observations. Whole contraction and guarded
  terminal/initial adjunction interfaces are now explicit; the further whole
  input/H comparison is retained as an unqualified follow-up. Closed concrete models,
  unrestricted CAS reduction and Čech cohomology remain separate work.
- Systematic groupoidal specialization for every former, a generic
  category-to-groupoid reflector, and general normalization, confluence,
  canonicity, consistency, and semantic soundness for the combined calculus
  are not claimed. The Circle/Integer and representative product closure
  results are concrete checked slices, not those global theorems.

These are continuation boundaries, not hidden assumptions of the examples
that already run.

## Contributor Setup And Focused Commands

The [DevOps guide](./docs/DEVOPS.md) documents check selection, verification
profiles and retained execution receipts. Use `./scripts/emdash dev doctor`
to inspect local prerequisites and `./scripts/emdash dev check --explain` to
see the applicable gates before running them.

Node 22.13 or newer is required. The repository uses the pinned pnpm wrapper
and one workspace lockfile; Lambdapi is additionally required for formal
kernel and conformance checks.

```bash
./scripts/bootstrap-worktree.sh
```

Use the smallest gate that covers a change:

```bash
./scripts/pnpmw run reviewer:dev        # integrated local browser reviewer
./scripts/pnpmw run demo:external-review
./scripts/pnpmw run check:ts            # root TypeScript workbench
./scripts/pnpmw run kernel:check         # active Lambdapi kernel
./scripts/pnpmw run book:check           # authored book contracts
```

Codex CLI and Antigravity CLI can work independently or review each other's
changes. See the [agent setup and handoff guide](docs/AGENT_COLLABORATION.md).

Repository workflow and authority are defined in [`AGENTS.md`](./AGENTS.md);
formal-kernel changes also follow
[`emdash2/AGENTS.md`](./emdash2/AGENTS.md). Renewed TypeScript work starts
from the
[`v3.2 elaborator handoff`](./docs/TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md),
which routes to the living plans and detailed validation history.

## Standalone Direct Prover And Three-Volume Monograph (endash)

The [`endash/`](./endash/README.md) subproject distributes a standalone,
zero-dependency direct Glued-NbE kernel for Functorial Type Theory (`v0.1.1`)
alongside **7,721** zero-axiom declarations across **68** plain-source `.en`
modules ([`endash/stdlib/en/`](./endash/stdlib/en)) and **39** plain-source
TypeScript native standard-library modules
([`endash/stdlib/ts/`](./endash/stdlib/ts)), prebuilt CLI and MCP JSON-RPC 2.0
binaries, a hermetic browser prover, and a checked three-volume monograph
series:

- [Overview article PDF](./endash/books/pdf/endash-overview-article.pdf) and
  [source](./endash/OVERVIEW_ARTICLE.md)
- [Volume 0 — Foundations (`1.3.0-endash`, PDF)](./endash/books/pdf/endash-vol0-foundations.pdf)
- [Volume I — Higher Algebra & Spectral Homotopy (`1.1.0-endash`, PDF)](./endash/books/pdf/endash-vol1-higher-algebra.pdf)
- [Volume II — Synthetic & Certified Algebraic Geometry (`0.8.0-endash`, PDF)](./endash/books/pdf/endash-vol2-algebraic-geometry.pdf)
- [Language & tooling guide](./endash/LANGUAGE_AND_TOOLING_GUIDE.md) ·
  [Type-theory specification (`1.0.0`)](./endash/SPECIFICATION.md)
- Standalone repository: [hotdocx/endash](https://github.com/hotdocx/endash) ·
  npm packages: `@hotdocx/endash-kernel` and `@hotdocx/endash-stdlib`

## Related Projects

- [endash](https://github.com/hotdocx/endash) — standalone direct Glued-NbE
  Functorial Type Theory prover, standard libraries, and three-volume monograph.
- [Arrowgram](https://github.com/hotdocx/arrowgram/) — diagrams and structured
  technical documents.
- [Hotdocx](https://hotdocx.github.io/) — browser publishing and research
  workspaces.
- [LastRevision.pro](https://LastRevision.pro/) — hosted AI workspaces and
  automation.

## Historical TypeScript Prototype

Repository history and parts of the root workbench preserve an earlier
dependent-language feasibility prototype with bidirectional elaboration,
holes, unification, rewriting, and proof-state machinery. Those generic
mechanisms remain useful evidence, but the prototype's old category-specific
design is not an authority for v3.2. The
[`elaborator handoff`](./docs/TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md) records
what was retained, replaced, and graduated in the renewed architecture.
