<a id="appendix-formal-presentation"></a>

# Appendix G. Formal Presentation Of Functorial Type Theory In `endash`

This appendix summarizes the formal architecture of functorial type theory as
implemented in **`endash`**, following the structural discipline of Appendix A
of the [HoTT Book](#ref-hott-book): contexts and judgments first, then core
categorical/homotopical rule families, `.en` elaboration and LCF-certified
computer algebra, directed/groupoidal HIT signatures, and explicit metatheoretic
boundaries. For the complete standalone Gentzen rule tables, derivation-indexed
lifting clauses, and worked micro-derivations, see the companion specification
`FORMAL_TYPE_THEORY.md`.

In `endash`, eight TypeScript modules implement the trusted kernel
(`35,320 LOC`, no runtime dependencies). The kernel checks explicit
Core derivations by bidirectional typechecking and glued
normalization by evaluation (NbE). The same check applies to a term
written by hand, one produced by a tactic and one read from a snapshot.

| Layer | Responsibility | What the kernel checks |
| --- | --- | --- |
| Source and books | Modules, `calc`, `obtain`, `ext` and literate examples | The elaborated term |
| Elaborator | Implicit arguments, universes, structures and typeclass search | Each explicit declaration |
| Algebra solvers | Smith normal form, Gröbner bases, syzygies, Massey pages and `Ext` | The proof built from the computed witness |
| Core (`220` AST tags) | Terms, categories and directed contexts | The typing premises of each constructor |
| Trusted kernel | Seven judgments, conversion, variance and `printAxioms` | Types, values and axiom dependencies |

Core records the bunched contexts, the two-periodic duality mask
`{ diff, tail, evenTail }` and the signed relative Hom.
The evaluator uses `186` semantic `Value` tags. Each strict
functor acts on an entire changing Hom. For a transformation,
the off-diagonal action depends on both ends and on the input arrow.
A path supplied to `cart-transf-mk` has identity and composition
laws. The resulting transformation lives in `FunCatNatural`.
Simultaneous application of two changing inputs requires
the stronger `FunCatCart` judgment.

In the library, `IncomingAction.over` and `OutgoingAction.over`
are signed totals. The base arrow and its displayed filling both
survive the lift. `IncomingData.descend` pastes the image of the
filling after the comparison at the pair of arrows.
`OutgoingData.descend` uses the opposite order. To descend again
one needs a comparison at the resulting Hom. The strict instance
builds it. More general programs specify their continuations.

A prescribed family records the values of an indexed operation
on two compatible input restrictions. The checker compares
the outputs on their intersection and verifies each implementation.
Indexed trees use a separate computation. Observing a generator
executes one transition and leaves the children available at
their new indices.
`sigma-fibre` selects the family over the first coordinate of a
dependent pair. `WitnessImage.send` transports a selected inverse
and its higher witnesses along a strict functor. `Ambient.paths`
uses identity elimination for composition. The library also
specifies skew laws and the comparison witnesses used in transfer.

Other Core operations include ordered Gray currying, `comp-gray-fun`,
`flip-gray-fun`, `disp-sigma-cat`, `comma-cat`, `struct-cat`,
`Trunc` and `WType`. Structured transformations require the local
set evidence for the underlying Homs. The kernel keeps the variance
of each argument and uses no negative levels for object variables.

```text
.en modules / literate ```en book blocks / TypeScript stdlib builders
  -> parser + desugarer + bidirectional elaborator + tactics + LCF CAS reifiers
  -> explicit endash Core terms (with zero-trust SHA-256 kernel + authoring .ensnap caching)
  -> 35,320 LOC trusted Glued-NbE kernel (declareDef / declareTheorem / printAxioms === [])
```

Every declaration across `endash`'s `22` built-in standard-library modules
(`1,651` declarations) and `566` `.en` library and showcase modules (`20,566`
declarations; **`22,217` total**) passes through `declareDef` or `declareTheorem`
in the trusted kernel with `printAxioms === []` (`0` axioms).

<a id="appendix-formal-presentation-g1"></a>

## G.1 Judgments, Bunched Contexts, And Universes

Let `Γ = Σ₀ ; Σ₁ ; … ; Σ_{s-1}` be a **bunched modal context** built from the
empty context `·`, Cartesian sibling extension (`Γ , x :^obj A` or
`Γ , x :^(fun, σ) C`), and ordered directed/natural stage extension
(`Γ ; x :^(fun, σ) C` or `Γ ; a :^nat C`). The kernel verifies seven mutually
recursive typing/checking judgments (`Γ ⊢ C cat_s @ u`, `Γ ⊢ A grpd @ u`,
`Γ ⊢ t ⇒ A`, `Γ ⊢ t ⇐ A`, `Γ ⊢_fun e : C`, `Γ ; a :^nat A ⊢_cell^m c : F[a] →_B G[a]`,
and `Γ ; a :^nat K ; u :^fun E[a] ⊢_disp b : D[a]`) together with algorithmic
definitional equality `Γ ⊢ t ≡ u : A`.

Universes are stratified by cumulative levels `u ∈ ℕ` (`0 ≤ u < u + 1`):

- `Grpd(u)` classifies ∞-groupoids (`n`-types and homotopy types);
- `StrictCat(u)` classifies strict ω-categories admitting simultaneous Cartesian
  product composition `Hom(x, y) × Hom(y, z) → Hom(x, z)`;
- `GrayCat(u)` (`StrictCat(u) ≤ GrayCat(u)`) classifies 1-strict sesqui-/Gray-ω-categories
  retaining non-identity whiskering interchangers;
- The internal `path-interchange-u` profile permits path-valued interchange
  under its own premises. An arbitrary directed crossing does
  not determine a path.
- `Cat_cart(u) : StrictCat(u + 1)` classifies strict ω-categories with strict
  natural ω-transfors, serving as the codomain of admitted directed families
  `Catd_u(K) := Functor(K, Cat_cart(u))`.
- `CatNatural u` has the same objects, with path-natural transformations
  in its Homs. Composition of functors computes strictly. Interchange
  has an invertible comparison. The span embedding uses this classifier.
- `Cat_lax(u) : GrayCat(u + 1)` classifies strict ω-categories with lax
  ω-transfors without middle-four interchange collapse.

The embedding of a type A has `Obj(Path A) ≡ A` and
`Hom (Path A) x y ≡ Path (x = y)`. The type of maps from
`Groupoidify C` into A has inverse data with the type of
strict functors from C into `Path A`. This statement has
a small strict source and a small target type. There is
no general passage here from a function on objects to
a directed functor.

<!-- evidence:FORMAL-KERNEL-PRESENTATION -->

> **Formal status — checked.** Evidence `FORMAL-KERNEL-PRESENTATION` covers the
> active universe hierarchy, bunched contexts, bitstream dualities, and
> categorical classifiers verified across `phase1_core_and_soundness.test.ts`
> through `phase_v1_omega_higher_transfors.test.ts`.

### Weak categories and changes of argument

A weak category A has a type of objects and a weak category
A(x,y) for each pair. The latter can again serve as a source or
target. `WeakMap A B` and `LaxMap A B` distinguish the grade of
the map. A weak map has structural comparisons with specified
inverse data. Restricting a directed comparison to a pair of
objects never creates such inverse data.

The formation `WCoherent A B` keeps weak maps and takes coherent
transformations between them. Its map to the ordinary Hom forgets
structure. `WLocalComparison` restricts a coherent transformation
to the two rows on an entire input Hom. Both rows are whole maps
from A(x,y) to B(Fx,Gy). The comparison between them can be
observed on a changing arrow before choosing the next argument.
Its reversibility does not reverse a pure component of the
transformation. A library predicate testing an existing square
gives no new formation rule.

For fixed x the abstraction
`fun^w (F : WCoherent A B) => WeakMap.apply A B F x`
constructs evaluation. The body must supply action on the changing
map, with its actual grade. Substitution of a transformation
recovers its component at x. Merely specifying a value for each F
would leave this action unspecified.

For an incoming column with strict classifier H, take a lax map D
from a weak index and a leg from the constant diagram at b to HD.
`WPairIn` produces the diagram with coordinates (Dx, sₓ). Its
edge over f carries H(Df)sₓ → sᵧ. The outgoing column `WPairOut`
uses the leg from HD to the constant and the edge sₓ → sᵧH(Df).
The operation on varying inputs is weak. Its value is a lax diagram.
Chapter 29 treats the corresponding action on the next Hom.

### Directed substitution and path induction

The directed prefix and the simplex dimension are separate indices.
For a family E over K and a family D over its total, a movement is
((p,a),b). The last component belongs over the complete pair (p,a).
Only the full prefix identity specializes this to ordinary fibre Hom in
general. The checked module `HigherCategory.DirectedContexts` uses internal
induction on the number of extensions. A whole substitution acts on the
prefix and retains the reindexed dependent component at every Hom.

For ordinary parameters θ ∶ Θ, the full movement first includes a
path ρ in Θ. The directed pair (p,a) or triple ((p,a),b) then starts
at the transported object. Over ρ ≡ refl, the original directed
movement remains. This restriction leaves even an explicit Path
coordinate free to move. `HigherCategory.MovingProjection` computes
the projection in both cases. `HigherCategory.MovingHom` preserves
a represented comparison before its last two arguments, then reads
off the original laxity by evaluating at identities.

A strict functor acts on vertex flags by iterating the outgoing slice
construction. In `HigherCategory.ContextualSimplexAction`, identity and
composition hold for any number of vertices. The image of a tetrahedron
contains the mapped volume. For a displayed map, observing a transported
edge in a flag with arbitrary tail recovers its laxity arrow. The analogous
weak unary comparison has two associators. Its actual dependent projection
computes by path induction for incoming lifts of weak path maps. General
open weak maps retain comparison data. The indexed equivalence and full
weak simplicial action remain separate questions.

One conversion check is crucial here. Transport around a loop can depend
on the entire type family. J must compare motives at a fresh endpoint and
a fresh path to it. Testing only the reflexive fibre previously identified
transport in a constant family with transport in a varying one, which
would contract the circle. The checker now rejects that identification.

### Ordinary computations

The kernel uses the total of paths from true in Bool as Unit.
It moves a pair in order. Apply J to the type path for Boolean negation
with the moving type itself as motive. Starting at true gives false.
Using the constant natural number family and starting at eight gives
eight. The two calculations in `Native.Literal` test the difference.

In this judgment, dropping a contractible fibre and exchanging two
independent variables give trusted universe paths. Their transport
rules preserve the chosen centre and the dependent label respectively.
Together these principles have univalence strength. The ordinary
library is checked separately from the directed inventory below.

### Directed use of computational paths

In the unified calculus the Hom of the weak path category of X
at x and y is the weak path category of x = y. A function acts
by its action on paths. The collection of types and functions
also has a weak category structure, with the path category on
each function type as Hom. The core map sends an equality of
types to transport.

For a family D let m(p) denote its transport along p. An incoming
arrow over p from u to v has a path from m(p) composed with u
to v. An outgoing arrow compares u with v composed with m(p).
Evaluation at tt when the incoming anchor is Unit recovers
the ordinary dependent sum up to equivalence. Taking Hom
interchanges the signs, so the closure proof proceeds by
simultaneous induction. The example of the circle retains a
two-turn label after composition.

The formal monad calculation uses the object of the strictly
terminal category as index. The general singleton of ordinary
paths has a contraction proof. The distinction matters already
at the empty flag in the simplex action. The two types coincide
in the original directed presentation.

In the directed signature, a reflexivity proof for composition of
coercions can fail after specializing to two coordinate changes in
reverse order. The library gives a path comparing the orders in
`Transport.interchange`. General substitution stability remains open.

<a id="appendix-formal-presentation-g2"></a>

## G.2 Bitstream Dualities, Coinductive ω-Transfors, And 2-Periodic `Σ±`

For `C : GrayCat(u)` and `x, y : Obj(C)`, the kernel forms `Hom_C(x, y)`,
identities `id_C(x) : x →_C x`, and diagrammatic composition `g ∘ f : x →_C z`.
The allowed duality masks have a finite prefix of changes followed by
a two-periodic tail. The fields `tail` and `evenTail` give the eventual
odd and even bits. A finite `diff` mask toggles exceptional dimensions.
Composition is pointwise XOR. A shift exchanges the two tail bits.
The Hom shift and the displayed-family base shift satisfy
`homShift(σ)(d) = σ(d + 1)`, and fibrewise base right-shift
`familyBaseShift(σ)(1) = 0`, `familyBaseShift(σ)(d + 1) = σ(d)` satisfying
`homShift(familyBaseShift(σ)) ≡ σ`:

```text
Dual(σ, Dual(τ, C))  ≡  Dual(composeDuality(σ, τ), C)
Hom_{Dual(σ, C)}(x, y)  ≡  Dual(homShift(σ),  σ(1) = 1 ? Hom_C(y, x) : Hom_C(x, y)).
```

Strict ω-functors `F : Functor(A, B)` evaluate on objects (`fapp0`) and possess
an untruncated recursive tower of hom-functors (`fapp1`) across all dimensions
`k ≥ 1`. Positive-dimensional cells of `Functor_m(A, B)` form an
untruncated tower. The two modes `cart` and `natural` admit a
naturality path. The directed modes `lax`, `oplax`, `gray-oplax`
and `lax-oplax` specify the orientations at the first and later cuts.
- A `1`-transfor `ε : F ⇒_m G` carries components `ε_x` (`tapp0`).
  On `f : x → y` the off-diagonal action (`tapp1`) gives
  `G[f] ∘ ε_x` for `oplax` and `gray-oplax`, and `ε_y ∘ F[f]`
  otherwise. A directed mode supplies recursive comparisons (`tlaxity`).
- higher `k`-transfors `θ : μ ⇛_m ν` (`k ≥ 2`) carry directed `Hom^k_B`
  components `θ_x` together with coinductive `(k+1)`-cylinder fillers.
  In the ordinary lax mode these lie in
  `Functor_lax(Hom_A(x, y), Hom_B(F[x], G[y]))`. Reversing
  the tail selects the Gray oplax mode for the next Hom.

Admitted families `E : Functor(K, Cat_cart(u))` and contravariant families
`H : Functor(Dual(T, B), Cat_cart(u))` support fibre projection `E[k]`,
base-arrow reindexing `E[p] : E[k] → E[l]`, coherent sections `Π_K E`
(satisfying `Π_K Const_K(C) ≅ Functor_lax(K, C)` at all ω-dimensions), and
direct `Q`-free **2-periodic Grothendieck totals `Σ^+(K, E)` and `Σ^-(B, H)`**:

```text
Homd^+_E(u, v)[p]                ≡  Hom_{E[y]}(E[p](u), v)
Homd^-_H(u, v)[p]                ≡  Hom_{H[x]}(u, H[p^op](v))
Hom_{Σ^+(K, E)}((x, u), (y, v))  ≡  Σ^-(Hom_K(x, y), Homd^+_E(u, v))
Hom_{Σ^-(B, H)}((x, u), (y, v))  ≡  Σ^+(Hom_B(x, y), Homd^-_H(u, v)).
```

<!-- evidence:CAT-ITERATED-HOMS -->
<!-- evidence:CAT-FUNCTOR-CALCULUS -->
<!-- evidence:TRANSF-POINT-OFFDIAGONAL -->
<!-- evidence:TRANSF-STRICT-NATURALITY -->
<!-- evidence:CAT-DIRECTED-FAMILIES -->

> **Formal status — checked.** Evidence `CAT-ITERATED-HOMS`,
> `CAT-FUNCTOR-CALCULUS`, `TRANSF-POINT-OFFDIAGONAL`,
> `TRANSF-STRICT-NATURALITY`, and `CAT-DIRECTED-FAMILIES`.

<a id="appendix-formal-presentation-g3"></a>

## G.3 Kernel Architecture, Snapshot Verification, And Soundness Controls

Rather than trusting unverified text files or serialized caches, `endash`
enforces a strict kernel-verification boundary:

1. **Zero-Axiom Discipline (`printAxioms === []`):** `GlobalEnv` tracks transitively every axiom used by any constant, auditing all `1,651` native stdlib declarations and all `20,566` `.en` library and showcase declarations (`22,217` total) with `requireAxiomFree: true` plus proof/data extraction separation (`THEOREM_DATA_PROJECTION` and `DISCARDED_PROOF_ARGUMENT`).
2. **Re-Verified Snapshots (`.ensnap.json` & `stdlib-core-snapshot.json`):** Incremental SHA-256 `.ensnap` package caches skip *elaboration* of unchanged upstream `.en` modules while **re-checking every loaded Core term through `declareDef` / `declareTheorem`** and rejecting tampered proof terms or smuggled `sorry` axioms (`NC-14a`).
3. **Permanent soundness controls (`NC-1` through `NC-52b`).** The two active tiers use 361 test files. They check refusal of variance clashes, illegal exchange across `;`, collapse of `WalkingEnd.loop` or `WalkingArrow.seg` into isomorphisms, collapse of `GrayCat` into `StrictCat`, Axiom K / UIP on `Circle`, higher-cell truncation of `Functor_m(A, B)` (`NC-26a`), forged CAS matrices, and broken book or export boundaries (`NC-26b`).

**Directed comparisons in the library.** `LocalOperations.Lax`
contains whole local functors, a directed unit and a comparison
on each composable pair. `Prescribed.Normal` fixes the unit values.
`PseudoOperations.Pseudo` supplies inverse evidence and an action
on the chosen witnesses. These operations give the specified
observations at a local site. Higher extensions use further data,
as in `IncomingExtension.Continue`.

For path-valued Homs, a supplied naturality path computes before any
reflexivity shortcut. Its identity and composition witnesses certify the
unit and pasted square. Equality of component maps alone cannot identify
two such transformations. A selected inverse and its unit and
counit are observable. Reading one layer of an indexed witness
leaves the two respective subtrees available in different Homs.

<!-- evidence:FORMAL-KERNEL-PRESENTATION -->

> **Formal status — checked.** Evidence `FORMAL-KERNEL-PRESENTATION`.

<a id="appendix-formal-presentation-g4"></a>

## G.4 Formation, Introduction, Elimination, Computation, And Action

Every mathematical construction in `endash` answers six questions:
*formation*, *introduction*, *elimination*, *computation*, *universality*, and
*functorial/higher-cell action*.

### Equality, Sigma/Pi, And Slice Base Change

`Eq(A, x, y)` eliminates via `J` with `J(A, x, P, d, x, refl_x) ≡ d`,
supporting `eqAp`, `eqApd`, `coe`, `funext`, and groupoid univalence `ua`
(`TT-EQUALITY-INDUCTION`, `TT-SIGMA-PI-PATHS`). The categorical
operations `Sigma(±)` and `Pi` act on directed families.
The separate type-family calculation `Σ_u ⊣ u^* ⊣ Π_u` and
Frobenius reciprocity (`LCCC.frobenius_equiv`) use a function u
between small types. General directed slice adjoints require
additional choices (Chapter 30). See `CAT-SIGMA-PI`,
`MONAD-TRIANGULAR-COMPUTATION`, `TRIANGULAR-BINARY-PRODUCTS`,
`TERMINAL-OBJECT-COMPUTATION`, `PULLBACK-SLICE-BASE-CHANGE`,
`SLICE-DEPENDENT-PRODUCTS`, `ADJ-TRIANGLE-CUTS`,
`WEIGHTED-LIMIT-REPRESENTABILITY`.

<!-- evidence:TT-EQUALITY-INDUCTION -->
<!-- evidence:CAT-SIGMA-PI -->
<!-- evidence:TT-SIGMA-PI-PATHS -->
<!-- evidence:ADJ-TRIANGLE-CUTS -->
<!-- evidence:WEIGHTED-LIMIT-REPRESENTABILITY -->
<!-- evidence:MONAD-TRIANGULAR-COMPUTATION -->
<!-- evidence:TRIANGULAR-BINARY-PRODUCTS -->
<!-- evidence:TERMINAL-OBJECT-COMPUTATION -->
<!-- evidence:PULLBACK-SLICE-BASE-CHANGE -->
<!-- evidence:SLICE-DEPENDENT-PRODUCTS -->

> **Formal status — checked.** The ten cited evidence entries verify equality
> induction, groupoidal and categorical Sigma/Pi, adjunction/monad triangle
> cuts, weighted-limit preservation, and slice `Σ_u ⊣ u^* ⊣ Π_u`.

### Directed And Groupoidal HITs, Gray Laxity, And Homology

- **`WalkingEnd` (`Cat.WalkingEnd`, `Cat.ListBridge`):** Base `⋆`, directed loop `ℓ : ⋆ → ⋆`, contextual eliminator, `Hom_W(⋆, ⋆) ≃ ℕ ≃ List(Unit)`, and `¬IsIso(ℓ)` (`WE-SIGNATURE`, `WE-CONTEXTUAL-ELIMINATOR`, `DHIT-DERIVED-ELIMINATORS`).
- **Groupoidal HITs, Truncation Ladder, Well-Founded Trees, & Free Inversion (`Init.Prelude`, `HoTT.Circle`, `HoTT.Groupoidify`, `HoTT.Spectra`):** `Circle` (`π₁(𝕊¹) ≃ ℤ`), `Pushout(f, g)`, `Trunc0(X)`, `Nat`-indexed `(d − 1)`-truncation `Trunc(d, X)` (`PropTrunc = Trunc(0, X)`, `SetQuot`, `K(ℤ, 2)`), polynomial well-founded trees `WType(A, B)`, `Groupoidify(WalkingEnd) ≃ Circle`, `Groupoidify(WalkingArrow) ≃ Unit`, covariant `Groupoidify.map`, and `Groupoidify ⊣ Path` (`CIRCLE-HIT-COMPUTATION`, `WALKING-INTERVAL-GROUPOIDIFICATION`, `GENERIC-GROUPOIDIFICATION-MAPPING`, `TT-WTYPE-TREES`, `TT-NAT-TRUNC-LADDER`).
- **Gray Laxity, Biclosed Crans–Gray Composition, & Ordered `k`-Stage `;` Currying (`Cat.WalkingArrow`):** Non-identity walking-square whiskering interchanger in `GrayCat`, emerging directly from the internalized `.laxity` action of curried Gray postcomposition (`comp-gray-cart-fun`) and biclosed Crans–Gray lax-over-lax / oplax-over-oplax composition (`comp-gray-fun`) together with ordered `k`-stage `;` Gray currying (`FUNCTORD-WHOLE-LAXITY`, `GRAY-COMPUTATIONAL-PROFILE`, `GRAY-RIGHT-CLOSURE`).
- **Homology and algebra.** Chosen kernels and cokernels, maps of chain windows, representative proofs for abelian groups and separate matrix certificates (`NATIVE-KERNEL-COKERNEL-UNIVERSALITY`, `NATIVE-WHOLE-HOMOLOGY`, `NATIVE-CAS-DISPLAYED-EXACTNESS`).

<!-- evidence:WE-SIGNATURE -->
<!-- evidence:WE-CONTEXTUAL-ELIMINATOR -->
<!-- evidence:DHIT-DERIVED-ELIMINATORS -->
<!-- evidence:CIRCLE-HIT-COMPUTATION -->
<!-- evidence:WALKING-INTERVAL-GROUPOIDIFICATION -->
<!-- evidence:GENERIC-GROUPOIDIFICATION-MAPPING -->
<!-- evidence:TT-WTYPE-TREES -->
<!-- evidence:TT-NAT-TRUNC-LADDER -->
<!-- evidence:FUNCTORD-WHOLE-LAXITY -->
<!-- evidence:GRAY-COMPUTATIONAL-PROFILE -->
<!-- evidence:GRAY-RIGHT-CLOSURE -->
<!-- evidence:NATIVE-KERNEL-COKERNEL-UNIVERSALITY -->
<!-- evidence:NATIVE-WHOLE-HOMOLOGY -->
<!-- evidence:NATIVE-CAS-DISPLAYED-EXACTNESS -->

> **Formal status — checked.** All twelve cited HIT, Gray, homological, and
> LCF CAS evidence entries resolve to `0`-axiom declarations in `endash`.

<a id="appendix-formal-presentation-g5"></a>

## G.5 `.en` Elaboration, Tactics, Incremental Packages, And Browser Prover

The `.en` surface compiler translates Lean-4-inspired mathematical modules
directly to explicit `endash` Core:

- **Declarations & Polymorphism:** `import`, `namespace`, `universe u v`, `inductive`, `structure`, `class`, `instance`, `def`, `theorem`, custom `infixl`/`infixr`/`prefix`/`notation`, `@[simpl_nomatch]`/`@[irreducible]` unfolding controls, and cross-reference attributes `@[ha "..."]`, `@[kerodon "..."]`, `@[stacks "..."]`, `@[vol0 "..."]`.
- **Proof Ergonomics & Tactics:** Term-mode and tactic-mode `calc` chains over `=` and `≃`, nested tuple destructuring `let ⟨a, b, c⟩ := ...` and `obtain ⟨w, hw⟩ := h`, `ext`/`funext`, `congr`, focused `·` subgoal blocks, `rw`, `simp`, `cbn`, `dsimp`, `unfold`, `decide`, `cat_assoc`, and LCF CAS tactics (`cas_basis_change`, `cas_cech`, `cas_ext`, `cas_ext_mul`, `cas_spectral_seq`, `cas_smith`, `cas_gauss`).
- **Incremental `.ensnap` Builder & Offline Browser Engine:** `endash pkg build` caches verified module deltas keyed by SHA-256 content and dependency hashes, while the zero-Node-builtin browser prover separates the kernel/elaborator engine cleanly from the compressed stdlib pack so the offline playground remains instantaneous.

<!-- evidence:FORMAL-ELABORATION-BOUNDARY -->

> **Formal status — checked (`.en` compiler & browser prover) with explicit
> surface boundary.** Evidence `FORMAL-ELABORATION-BOUNDARY`. The `.en` parser,
> desugarer, bidirectional elaborator, tactic engine, incremental `.ensnap`
> package builder, CLI/MCP goal server, and offline browser
> prover are active and verified. Arbitrary prose notation outside `.en` and
> automatic coherence synthesis from unstructured functions remain intentionally
> outside the parser.

<a id="appendix-formal-presentation-g6"></a>

## G.6 Directed Higher-Inductive Signatures

For a strict C the unit of groupoid completion acts on directed cells.
For C = Path X its action is given by iterated ap on the point map.
For a full functor C → Path Y, extension is available at arbitrary Y.
The inverse paths between restriction and extension at each input are
trusted rules for the HIT. Point and edge homotopy data alone require
a 1-type target. A universal 1-type bound on the result of completion
would force the same bound on X by reflection. Chapter 27 applies
this argument to the suspension of the circle. Use
`Groupoidify.trunc1` to ask for the 1-type reflection separately.

While `endash` provides native kernel/stdlib support for `WalkingEnd`,
`WalkingArrow`, `JoinCat`, `Circle`, `Pushout`, `Trunc0`, `Trunc`, `WType`, `Groupoidify`, and
`Sheafify` (as well as arbitrary positive `Grpd`-valued `inductive` ADTs in
`.en`), it does **not** yet expose a user-extensible general schema for
arbitrary higher-dimensional directed cell complexes with automatic positivity
and coherence checking.

<!-- evidence:DHIT-GENERAL-SCHEMA -->

> **Formal status — research boundary.** Evidence `DHIT-GENERAL-SCHEMA`. Each
> active directed or groupoidal HIT in `endash` is individually verified; a
> general user-declared directed-HIT signature compiler remains open research.

<a id="appendix-formal-presentation-g7"></a>

## G.7 Basic Metatheory And Its Boundary

Concrete models inside `endash`—such as `Nat` and `List Unit` modeling
`WalkingEnd` (`WE-BNAT-MODEL`) or `BZ2` separating strictness from univalence—validate
specific signatures and block inconsistency pitfalls. However, local kernel
acceptance, `0`-axiom audits, and negative test suites do **not** prove global
metatheorems for the entire calculus:

| Metatheoretic property | Current status in `endash` |
| --- | --- |
| Core typing & `0`-axiom verification of active library | Checked (`printAxioms === []`) across the entire verified library (`35,320 LOC` TCB) |
| Soundness controls against known collapse modes (`NC-1`..`NC-52b`) | Checked by 361 active test files (including source checks for signed totals, coherent naturality, inverse witnesses and higher projections) |
| Concrete `Nat` / `List Unit` monoid model of `WalkingEnd` | Checked (`WE-BNAT-MODEL`, `LEAN-LIST-SUBSUMPTION-BRIDGE`) |
| Global termination / strong normalization of NbE on all well-typed inputs | Open research metatheorem (`research-boundary`) |
| Global canonicity & decidability of conversion | Open research metatheorem (`research-boundary`) |
| Semantic soundness in a complete weak `(∞, ω)`-category model | Open research metatheorem (`research-boundary`) |

<!-- evidence:WE-BNAT-MODEL -->
<!-- evidence:FORMAL-METATHEORY-BOUNDARY -->

> **Formal status — checked local model (`WE-BNAT-MODEL`) and research boundary
> (`FORMAL-METATHEORY-BOUNDARY`).** Global normalization, canonicity,
> decidability, consistency, and semantic soundness of the full combined
> functorial calculus remain open metatheoretic research questions.
