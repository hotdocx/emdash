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

In `endash`, category theory is neither simulated inside a set-theoretic record
encoding nor delegated to unverified rewrite-rule files. Instead, a **compact,
zero-dependency TypeScript trusted computing base (`37,716 LOC` across 8 kernel
modules)** implements a direct **`Q`-free Glued Normalization-by-Evaluation
(NbE) kernel**:

| Layer | Responsibility in `endash` | Trusted Computing Base? |
| --- | --- | --- |
| `.en` surface syntax & literate books | human-readable `.en` modules, `calc`/`obtain`/`ext` tactics, literature tags, & Markdown monographs | Untrusted (desugars to Core) |
| Bidirectional elaborator & typeclasses | implicit holes `_`, metavariable unification, `universe u v`, nominal `structure`/`class`/`instance`, & `.ensnap` caching | Untrusted (`declareDef` re-checks Core) |
| `BigInt` CAS & spectral-sequence solvers | SNF (`P A Q = D`), Gröbner bases, syzygies, projective resolutions, Massey pages, & `Ext` algebra lifts | Untrusted (LCF witness reification) |
| Explicit `endash` Core (`226` AST tags) | explicit bunched-context derivations over the 2D Diamond lattice `StrictCat ≤ {GrayCat, PseudoCat} ≤ LaxCat`, 2-periodic bitstream dualities `{ diff, tail, evenTail }`, first-class `Homd^±_{D,E,FF}`, coinductive `OmegaEquiv` & mode-total `LaxFun`, uniform `c-dec-hom` `DecIn`/`DecOut` & fiber-preserving `dec-lift-lax-fun`, `WeakPath`, 5-law `skew-lax-cat`, unilateral Mac Lane `transfer-pseudo-cat`, `path-hom-fun`, coherent `(natId, natComp)` `cart-transf-mk`, `k`-stage `;` Gray currying, Crans–Gray biclosed `comp-gray-fun` & `flip-gray-fun`, `disp-sigma-cat`, `comma-cat`, `struct-cat` + `IsSetGrpd`-verified `struct-transf`, `Trunc`, `WType`, and `Q`-free categorical primitives | Kernel input boundary |
| Direct `Q`-free Glued-NbE Kernel | bidirectional Core checking (`7` judgments), witness-faithful Glued-NbE conversion (`184` `Value` tags, `0` negative-level `n-obj-var`s), variance locking, & `printAxioms` auditing | **Yes (`37,716 LOC` TCB)** |

```text
.en modules / literate ```en book blocks / TypeScript stdlib builders
  -> parser + desugarer + bidirectional elaborator + tactics + LCF CAS reifiers
  -> explicit endash Core terms (with zero-trust SHA-256 kernel + authoring .ensnap caching)
  -> 37,716 LOC trusted Q-free Glued-NbE kernel (declareDef / declareTheorem / printAxioms === [])
```

Every declaration across `endash`'s `22` built-in standard-library modules
(`1,634` declarations) and `128` `.en` library and showcase modules (`11,541`
declarations; **`13,175` total**) passes through `declareDef` or `declareTheorem`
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
- `PseudoCat(u)` (`StrictCat(u) ≤ PseudoCat(u)`, `GrayCat(u) ≰ PseudoCat(u)`,
  `PseudoCat(u) ≰ GrayCat(u)`) classifies weak `(∞, ω)`-categories with
  coinductively invertible `OmegaEquiv` associators and unitors;
- `LaxCat(u)` (`{GrayCat(u), PseudoCat(u)} ≤ LaxCat(u)`) classifies skew / lax
  `(∞, ω)`-categories with directed associator and unitor coherators;
- `Cat_cart(u) : StrictCat(u + 1)` classifies strict ω-categories with strict
  natural ω-transfors, serving as the codomain of admitted directed families
  `Catd_u(K) := Functor(K, Cat_cart(u))`; and
- `Cat_lax(u) : GrayCat(u + 1)` classifies strict ω-categories with lax
  ω-transfors without middle-four interchange collapse.

Via the adjoint triple `Groupoidify ⊣ Path ⊣ Obj`, every groupoid `A : Grpd(u)`
embeds natively as `Path(A) : StrictCat(u)` with `Obj(Path(A)) ≡ A` and
`Hom_{Path(A)}(x, y) ≡ Path(x =_A y)`, eliminating any external `τ` decoding
operator.

<!-- evidence:FORMAL-KERNEL-PRESENTATION -->

> **Formal status — checked.** Evidence `FORMAL-KERNEL-PRESENTATION` covers the
> active universe hierarchy, bunched contexts, bitstream dualities, and
> categorical classifiers verified across `phase1_core_and_soundness.test.ts`
> through `phase_v1_omega_higher_transfors.test.ts`.

### Directed substitution and path induction

The directed prefix and the simplex dimension are separate indices.
For a family E over K and a family D over its total, a movement is
((p,a),b). The last component belongs over the complete pair (p,a).
Only the full prefix identity specializes this to ordinary fibre Hom in
general. The checked module `HigherCategory.DirectedContexts` uses internal
induction on the number of extensions. A whole substitution acts on the
prefix and retains the reindexed dependent component at every Hom.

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

<a id="appendix-formal-presentation-g2"></a>

## G.2 Bitstream Dualities, Coinductive ω-Transfors, And 2-Periodic `Σ±`

For `C : GrayCat(u)` and `x, y : Obj(C)`, the kernel forms `Hom_C(x, y)`,
identities `id_C(x) : x →_C x`, and diagrammatic composition `g ∘ f : x →_C z`.
Every ω-dimensional opposite in `𝒟 ≅ ℤ₂^* × ℤ₂` is represented canonically by
`σ = { diff : bigint, tail : boolean }` with `O(1)` composition, Hom left-shift
`homShift(σ)(d) = σ(d + 1)`, and fibrewise base right-shift
`familyBaseShift(σ)(1) = 0`, `familyBaseShift(σ)(d + 1) = σ(d)` satisfying
`homShift(familyBaseShift(σ)) ≡ σ`:

```text
Dual(σ, Dual(τ, C))  ≡  Dual(composeDuality(σ, τ), C)
Hom_{Dual(σ, C)}(x, y)  ≡  Dual(homShift(σ),  σ(1) = 1 ? Hom_C(y, x) : Hom_C(x, y)).
```

Strict ω-functors `F : Functor(A, B)` evaluate on objects (`fapp0`) and possess
an untruncated recursive tower of hom-functors (`fapp1`) across all dimensions
`k ≥ 1`. Positive-dimensional cells of `Functor_m(A, B)` (`m ∈ {cart, lax, oplax}`)
form an untruncated **coinductive ω-transfor tower (`k ≥ 1`)**:
- `1`-transfors `ε : F ⇒_m G` carry point components `ε_x` (`tapp0`), Došen
  off-diagonal arrow actions `ε[f] := ε_y ∘ F[f]` (`tapp1`), and (for
  `m ∈ {lax, oplax}`) recursive laxity squares `ε_lax(x, y)` (`tlaxity`);
- higher `k`-transfors `θ : μ ⇛_m ν` (`k ≥ 2`) carry directed `Hom^k_B`
  components `θ_x` together with coinductive `(k+1)`-cylinder fillers
  `θ_lax(x, y)` in `Functor_lax(Hom_A(x, y), Hom_B(F[x], G[y]))`.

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

1. **Zero-Axiom Discipline (`printAxioms === []`):** `GlobalEnv` tracks transitively every axiom used by any constant, auditing all `1,634` native stdlib declarations and all `11,541` `.en` library and showcase declarations (`13,175` total) with `requireAxiomFree: true` plus proof/data extraction separation (`THEOREM_DATA_PROJECTION` and `DISCARDED_PROOF_ARGUMENT`).
2. **Re-Verified Snapshots (`.ensnap.json` & `stdlib-core-snapshot.json`):** Incremental SHA-256 `.ensnap` package caches skip *elaboration* of unchanged upstream `.en` modules while **re-checking every loaded Core term through `declareDef` / `declareTheorem`** and rejecting tampered proof terms or smuggled `sorry` axioms (`NC-14a`).
3. **Permanent Soundness Controls (`NC-1` through `NC-52b`):** `168` automated regression suites verify that the kernel deterministically rejects variance clashes, illegal exchange across `;`, collapse of `WalkingEnd.loop` or `WalkingArrow.seg` into isomorphisms, collapse of `GrayCat` into `StrictCat`, Axiom K / UIP on `Circle`, higher-cell truncation of `Functor_m(A, B)` (`NC-26a`), forged CAS matrices, and broken book or export boundaries (`NC-26b`).

**Weak rules in version 2.8.** For either orientation, a slice Hom uses
a dependent pair over the base cell. Substituting a concrete category
preserves the pair. The two projections read its base and fibre. A lift acts
on both and pastes the mapped fibre with the compositor comparison. In
pseudo mode the unitor and compositor also have equivalence projections.

For path-valued Homs, a supplied naturality path computes before any
reflexivity shortcut. Its identity and composition witnesses certify the
unit and pasted square. Equality of component maps alone cannot identify
two such transformations. Conversion also compares the observable inverse
and law fields of transfers, lax functors, equivalences and skew categories.
The checker represents an open projection by its owner and arguments.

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
(`TT-EQUALITY-INDUCTION`, `TT-SIGMA-PI-PATHS`). At the categorical level,
2-periodic `Sigma(±)`, `Pi`, binary products, terminal contraction, slice base
change `Σ_u ⊣ u^* ⊣ Π_u`, and Frobenius reciprocity (`LCCC.frobenius_equiv`)
retain full ω-functorial action (`CAT-SIGMA-PI`,
`MONAD-TRIANGULAR-COMPUTATION`, `TRIANGULAR-BINARY-PRODUCTS`,
`TERMINAL-OBJECT-COMPUTATION`, `PULLBACK-SLICE-BASE-CHANGE`,
`SLICE-DEPENDENT-PRODUCTS`, `ADJ-TRIANGLE-CUTS`,
`WEIGHTED-LIMIT-REPRESENTABILITY`).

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
- **`AbelianCat` Homology & Certified CAS (`Cat.Homology`, `Algebra.CAS`):** Kernel/cokernel adjunctions, 6-Term Snake Lemma, direct LES, and LCF-certified `BigInt` SNF/Gröbner/syzygy witnesses (`NATIVE-KERNEL-COKERNEL-UNIVERSALITY`, `NATIVE-WHOLE-HOMOLOGY`, `NATIVE-CAS-DISPLAYED-EXACTNESS`).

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
- **Proof Ergonomics & Tactics:** Term-mode and tactic-mode `calc` chains over `=` and `≃`, nested tuple destructuring `let ⟨a, b, c⟩ := ...` and `obtain ⟨w, hw⟩ := h`, `ext`/`funext`, `congr`, focused `·` subgoal blocks, `rw`, `simp`, `cbn`, `dsimp`, `unfold`, `decide`, `cat_assoc`, and LCF CAS tactics (`cas_snf`, `cas_cech`, `cas_ext`, `cas_ext_mul`, `cas_spectral_seq`, `cas_smith`, `cas_gauss`).
- **Incremental `.ensnap` Builder & `< 232 KiB` Browser Engine:** `endash pkg build` caches verified module deltas keyed by SHA-256 content and dependency hashes, while the zero-Node-builtin browser prover (`< 232 KiB` gzipped cap) separates the kernel/elaborator engine cleanly from the compressed stdlib pack so the offline playground remains instantaneous.

<!-- evidence:FORMAL-ELABORATION-BOUNDARY -->

> **Formal status — checked (`.en` compiler & browser prover) with explicit
> surface boundary.** Evidence `FORMAL-ELABORATION-BOUNDARY`. The `.en` parser,
> desugarer, bidirectional elaborator, tactic engine, incremental `.ensnap`
> package builder, CLI/MCP goal server, and `< 232 KiB` gz zero-CDN browser
> prover are active and verified. Arbitrary prose notation outside `.en` and
> automatic coherence synthesis from unstructured functions remain intentionally
> outside the parser.

<a id="appendix-formal-presentation-g6"></a>

## G.6 Directed Higher-Inductive Signatures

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
| Core typing & `0`-axiom verification of active library | Checked (`printAxioms === []`) across the entire verified library (`37,716 LOC` TCB) |
| Soundness controls against known collapse modes (`NC-1`..`NC-52b`) | Checked by `168` automated regression suites (including `< 90s` `check:soundness` covering `DecIn`/`DecOut`, coherent naturality, observable-field conversion, & fiber-preserving slice lifts) |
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
