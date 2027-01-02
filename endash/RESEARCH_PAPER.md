---
title: "Functorial Type Theory Without the Profunctor Ladder: Direct Glued Normalization-by-Evaluation, Certified Algebra, and Machine-Checked Geometry in endash"
authors: "The emdash and endash contributors"
edition: "research paper"
editionVersion: "1.1.0"
publicationDate: "2026-12-25"
status: "research article"
---

> **Foundations recovery in Endash 0.2.0.** The earlier development baseline
> admitted closed contradictions through underclassified universes and
> lost higher endpoints. This account uses the recovered revision after
> the v0.1.6 distribution. That checker could accept a closed term of
> Empty through a lost comma comparison. Recheck historical proof
> results with a corrected checker and its matching library.
>
> **Endash 0.3.0 revision, 29 December 2026.** This revision introduced
> the weak mapping calculus and coherent restriction rules.
>
> **Endash 0.4.0 revision, 31 December 2026.** Section 4.5 adds direct
> path induction in the ordinary profile.
>
> **Endash 0.5.0 · 2 January 2027 · Preliminary coverage.**
> The v3 kernel checks directed constructions, computational paths,
> J and univalence together by default. The joint replay verified
> 3,905 distinct declarations from 153 source modules, five native
> modules and two showcases, with no declared axioms. The distribution
> includes additional sources still being migrated. Some imports fail.
> The four volumes retain earlier evidence and examples. Their full
> audit and the full regression suite are pending on this kernel.
> Counts for the previous edition describe that edition only.

> Section 4.6 treats directed families and computational paths
> in the same context. The standalone kernel has a `35,320 LOC`
> TypeScript Trusted
> Computing Base. Global metatheorems for the combined calculus (external
> normalization, confluence, and categorical model completeness) and explicit
> classical/analytic hypotheses in the arithmetic-geometry spine remain separate
> research boundaries documented in Sections 6 and 7.

Companion monographs:
[Volume 0 — *Functorial Type Theory: Univalent Foundations for Mathematics*](./books/pdf/endash-vol0-foundations.pdf) (`1.3.0-endash`) ·
[Volume I — *Functorial Type Theory, Volume I: Synthetic & Computational Higher Algebra*](./books/pdf/endash-vol1-higher-algebra.pdf) (`1.1.0-endash`) ·
[Volume II — *Functorial Type Theory, Volume II: Synthetic & Computational Algebraic Geometry*](./books/pdf/endash-vol2-algebraic-geometry.pdf) (`0.8.0-endash`) ·
[Volume III — *Functorial Type Theory, Volume III: Synthetic & Higher Computability Theory*](./books/pdf/endash-vol3-higher-computability.pdf) (`1.0.0-endash`) ·
[Executive Overview Outline](./OVERVIEW_ARTICLE.md) ([PDF](./books/pdf/endash-overview-article.pdf)).
Formal specification: [FORMAL_TYPE_THEORY.md](./FORMAL_TYPE_THEORY.md) · [SPECIFICATION.md](./SPECIFICATION.md).
Language & tooling reference: [LANGUAGE_AND_TOOLING_GUIDE.md](./LANGUAGE_AND_TOOLING_GUIDE.md).
Public repository: [github.com/hotdocx/endash](https://github.com/hotdocx/endash) (and `endash/` in [github.com/hotdocx/emdash](https://github.com/hotdocx/emdash)).

# Abstract

What information about a higher transformation can we recover
from its value at an identity? The answer depends on the
transformation type. For a lax section on a coslice, reconstruction
has a directed comparison to the given section. For coherent
transformations out of a representable, evaluation is a categorical
equivalence. With space coefficients, identifying the resulting
objects by paths requires a further comparison. A calculation on
the walking arrow separates the first two conclusions.

We describe the functorial dependent type theory implemented by
**Endash**. The language admits weak $\omega$-categories, weak or
lax functors and iterated transformations. The strict fragment has
computational rules for signed context extension and internal action.
A weak abstraction checks how its body acts on a changing argument.
Restriction of a coherent transformation yields another transformation
on the whole input Hom. These rules can be used at arbitrary finite
height. A general weak operation may remain neutral even when a
strict instance computes.

The implementation checks explicit terms by glued normalization
by evaluation. The preceding edition counted `22,217` declared
names across `576` modules (`22` native and `554` `.en`) and `12`
showcases, including generated declarations. Axiom reports refer
to the dependencies of terms checked against the stated rules.
We identify the additional assumptions in the applications and
the metatheory still needed for the combined calculus.

# 1. Introduction: Collapsing the Logical-Framework and Profunctor Detour

Modern mechanized mathematics faces a persistent tension between *computational
canonicity* and *categorical expressivity*. When formalizing homological algebra,
homotopical algebra, or algebraic geometry in a proof assistant, three foundational
architectures have historically competed:

1. **Analytic Set- or Type-Theoretic Encodings.** Systems built over classical
   set theory or intensional type theory with classical axioms (such as Lean 4's
   Mathlib) encode categories, functors, sheaves, and $(\infty,1)$-categories
   (e.g. as quasi-categories $X : \Delta^{\mathrm{op}} \to \mathsf{Set}$) on top
   of point-set data. This strategy scales to vast libraries, but universal
   constructions rarely compute definitionally, coherence obligations proliferate
   with categorical dimension, and routine reliance on `Classical.choice`,
   `propext`, and `Quot.sound` severs proof terms from executable computation.
2. **Purely Groupoidal Synthetic Foundations.** Homotopy Type Theory and
   Univalent Foundations (HoTT/UF) internalize $\infty$-groupoids so that
   transport, path induction ($J$), higher inductive types (HITs), and Voevodsky's
   univalence axiom compute directly on invertible paths (as realized in Cubical
   Agda and Arend). However, every morphism in a pure groupoidal universe is
   invertible. Directed phenomena—non-invertible arrows, adjunctions, lax
   natural transformations, Grothendieck fibrations with non-invertible Cartesian
   lifts, and non-split exact sequences—must once again be encoded analytically
   or via auxiliary simplicial layers (`rzk`).
3. **Rewrite-Rule Logical-Framework Encodings of Functorial Type Theory.** The
   `emdash` research programme proposed a synthetic directed calculus in which
   categories, functors, transformations, dependent families, total categories,
   and section categories are native types whose functorial and natural actions
   normalize by Kosta Došen-style cut elimination. Its v3.2 Lambdapi specification
   validated the mathematics across ~27,100 lines of formal declarations, `1,156`
   rewrite rules, and `210` unification hints. Yet hosting an inner directed
   calculus inside an external $\lambda\Pi$-modulo-rewriting framework incurred
   two severe bottlenecks:
   - First, dependent hom-categories and displayed transformations were mediated
     by an intricate ~3,000-line profunctor/`Q`-equipment ladder (`UProf`,
     `homd_id_int`, and explicit shifted `TotalOp` wrappers) whose rewrite rules
     created high-degree critical-pair overlaps and multi-minute cold checking
     budgets.
   - Second, rewriting operated syntactically rather than semantically, requiring
     manual orientation of associativity, functor composition, and duality
     involutions across hundreds of symbol heads.

## 1.1 Contributions of `endash`

This paper asks whether Functorial Type Theory can stand on its own feet as a
**small, self-contained, direct Normalization-by-Evaluation (NbE) kernel**—comparable
in architectural simplicity to Agda or Lean's kernel, while retaining both
univalent $\infty$-groupoids and directed $(\infty,\omega)$/Gray-categorical
computation with **zero postulated axioms**.

We answer this question affirmatively in **`endash`**. Specifically:

1. **Four Subtle Inconsistency & Collapse Traps Identified and Blocked (§2).**
   A naive direct NbE implementation of functorial type theory collapses or loops
   on four classical pitfalls: (i) Godement middle-four interchange turning lax
   2-categories into commutative groupoids; (ii) opposite-duality drift between
   1-cell reversal $T$ and 2-cell reversal $C_2$ under dependent family shifting;
   (iii) terminal-object $\eta$-conversion identifying every endofunctor of a
   one-object category (such as the walking endomorphism $\mathsf{WalkingEnd}$)
   with the constant functor; and (iv) diagonal functorial variable substitution
   into mixed-variance positions $\mathrm{Hom}_A(x, x)$. We show how six compact
   kernel invariants eliminate all four traps structurally.
2. **Polarized dependent calculus (§2.5–§2.6).** The direct local
   computation uses alternating positive and negative totals. The whole
   represented action is a lax transformation on the extended context.
   Its indexed component, variation in the base and separate strict
   source action are computational observations.
3. **Topological-Height Glued NbE at Library Scale (§3).** Scaling
   zero-axiom constructive algebra and real analysis (Cauchy reals, rational
   Taylor series, and 20-field algebraic structures) inside an intensional kernel
   without `Classical.choice` stresses naive NbE unfolding. Assigning each global
   definition its topological dependency height $h(d)$ and evaluating definitions
   to lazy glued nodes (`v-glued`) with speculative same-head congruence
   and height-ordered fallback forcing reduced repeated work on the
   historical benchmark. Section 3 reports those measurements with
   their input sizes. They are not performance estimates for the
   expanded library.

4. **Worked Synthetic Directed, Groupoidal, and Geometric Bridges (§4).** We walk
   through three machine-checked pillars side-by-side: the directed equivalence
   $\mathrm{Hom}_{\mathsf{WalkingEnd}}(\mathsf{base}, \mathsf{base}) \simeq \mathbb{N}$
   (with $\neg\mathrm{IsIso}(\mathsf{loop})$), the groupoidal equivalence
   $\Omega(S^1) \simeq \mathbb{Z}$ linked to $\mathsf{WalkingEnd}$ via the
   universal groupoidification adjunction $\mathsf{Groupoidify} \dashv \mathsf{Path}$,
   and the `Sheafify` mapping property into set-valued sheaves.
   The two-chart computation and the three outcomes of evaluation
   on a representable give further applications.

5. **LCF-Certified Proof–CAS Synthesis & Four-Volume Formalization (§5–§6).**
   Twenty untrusted `BigInt` computer-algebra modules synthesize witnesses
   outside the TCB and reify them into kernel-checked certificates (`by cas_basis_change`,
   `by cas_spectral_seq`, `by cas_group`, `by cas_hilbert`, `by cas_derham`,
   `by cas_lefschetz`, `by cas_theta`, `by cas_smith`, `by cas_gauss`, `by cas_pca`,
   `by cas_trace`, `by cas_realizer`, `by cas_pasting`, etc.), culminating in `22,217` `0`-axiom
   declarations across Volumes 0–III—from non-strict higher categories
   (`HomdSlicesAndSkewSharpness`, `NativeWeakPathAndSpanPseudoCat`,
   `GrayDiagonalAndDiamondUnification`, `WeakTransformationsAndCaTTComparison`,
   `CransGrayTensorCubes`, `GrayCommaAndSlices`, `BiclosedGrayAndComplicialBicat`,
   `UnivalentAndDisplayedBicategories`, `SyntheticDisplayedAndChevalleyFibrations`,
   `NativeCommaAndChevalleyAdjunctions`, `NativeConcreteCategoriesAndAlgebraicSIP`,
   `AdjointMatePseudofunctors`, `NativeStrictAdjointMatesAndQCoh`,
   `NativeInfinityOneCategoriesAndSIP`, external `CaTT` comparison modules `CaTTGlobularWeakOmega` &
   `CaTTSemanticModelsAndPiOmega`, `ClovenFibrationsPseudoStraightening`,
   `QCohPseudofunctorAndFiberedDescent`, `DeltaCat1`, `LaxFunctor2`,
   bilateral `(a ∘ -)` / `(- ∘ c)` Cayley–Yoneda self-representation, untruncated `SpanPseudoCat`, global `YonedaStrict2Cat`
   biequivalence, all-$n$ Rezk Complete Segal spaces, and `Thin2ComplicialSpace`
   2-complicial nerves), abelian hearts with explicit input data (`HA 1.2.1.11`),
   and Grothendieck–Riemann–Roch on $\mathbb{P}^1$ to the sharp genus-1 Hasse
   bound ($t^2 \le 4q$), the `2611.00789v1` sign-only Deligne Frobenius Weil bound
   modulo pre-1993 geometry, spherical Behrend sets, a four-status epistemic
   taxonomy of the constructive Dirichlet GRH spine, and Hyland's Effective Topos
   $\mathcal{E}\mathrm{ff}$ with Internal Church's Thesis.

# 2. The Six-Safeguard Direct Functorial Calculus

The trusted core of `endash` resides in eight TypeScript modules (`duality.ts`,
`ast.ts`, `value.ts`, `context.ts`, `kernel_ops.ts`, `stdlib_types.ts`, `eval.ts`,
`check.ts`) totaling `35,320 LOC` (Kernel `v3.0.0`, `220` Core AST constructors, `186` semantic `Value` tags)
with zero external runtime dependencies, zero metavariables, and zero unification
hints. Every term checked by `checkTerm` or `inferTerm` is fully explicit. We
present the core judgments and the local invariants used by the
evaluator. Section 7 separates the tested cases from metatheory.

## 2.1 Universes and strength of interchange

The type universe is cumulative. The following three category judgments use
strictly associative and unital composition. The weak judgment
of Section 2.7 is separate. At a fixed universe
level the subsumption order is

$$
\mathsf{strict}\;\leq\;\mathsf{path\text{-}interchange}
\;\leq\;\mathsf{gray}.
$$

`CatCart 0`, `CatNatural 0` and `CatLax 0` illustrate these
three strengths. Only the first licenses joint evaluation of a map
and its input as a Cartesian functor. The second retains a naturality
path and its two laws. In the third, a crossing can yield the generating
arrow of the walking interval. The type `FunCatLax A B` itself
inherits strict composition and interchange from a strict B.

For a different composition law, `Ambient.Operations` supplies
its own objects, Homs, units and composition. `Ambient.Comparisons`
specifies the two unit constraints and associator. The caller can
supply the higher evidence that a particular comparison is invertible.

- **$\mathsf{Grpd}(u)$** classifies intensional Martin-Löf types / $\infty$-groupoids:
  $\mathsf{Empty}$, $\mathsf{Unit}$ (with judgmental $\eta$), $\mathsf{Nat}$
  (with large elimination into $\mathsf{Grpd}(w)$), $\mathsf{Bool}$,
  $\mathsf{Sum}(A, B)$, $\mathsf{List}(A)$, $\Pi_{(x:A)} B(x)$, $\Sigma_{(x:A)} B(x)$
  (both with $\beta$ and $\eta$), associative path spines $x =_A y$ with $J$,
  univalence $\mathsf{ua} / \mathsf{coe}$, function extensionality $\mathsf{funext}$,
  and groupoidal HITs ($\mathsf{Circle}$, $\mathsf{Pushout}$, $\mathsf{Trunc}_0$,
  $\mathsf{Groupoidify}(C)$).
- **$\mathsf{StrictCat}(u)$** classifies strict $\omega$-categories, in which
  composition $\mathrm{comp}_C : \mathrm{Hom}_C(y, z) \times \mathrm{Hom}_C(x, y) \to \mathrm{Hom}_C(x, z)$
  is strictly functorial on the Cartesian product $\times$—that is, strict
  Godement middle-four interchange holds for 2-cells in $\mathrm{Hom}_C$.
- **$\mathsf{GrayCat}(u)$** classifies sesqui-/Gray-$\omega$-categories, in which
  composition is strictly functorial *unilaterally* in each argument (precomposition
  $(- \circ f)$ and postcomposition $(g \circ -)$ are strict functors with strict
  associativity and units), *without* asserting simultaneous $\times$-interchange.

Why is this split essential? Consider the category of small strict categories. It
admits two distinct enrichments at level $u + 1$:

$$
\mathsf{Cat}_{\mathrm{cart}}(u) : \mathsf{StrictCat}(u + 1),
\qquad
\mathsf{Cat}_{\mathrm{lax}}(u) : \mathsf{GrayCat}(u + 1).
$$

Both share $\mathrm{Obj} \equiv \mathsf{StrictCat}(u)$. However,
$\mathrm{Hom}_{\mathsf{Cat}_{\mathrm{cart}}(u)}(A, B) \equiv \mathsf{Cart}(A, B)$
consists of strict functors and *strict* natural transformations, where horizontal
interchange holds strictly; whereas
$\mathrm{Hom}_{\mathsf{Cat}_{\mathrm{lax}}(u)}(A, B) \equiv \mathsf{Functor}_{\mathrm{lax}}(A, B)$
consists of strict functors and *lax* transformations $\eta : F \Rightarrow G$,
whose naturality square on $p : x \to_A y$ is a non-invertible directed cell
$\lambda_\eta(p) : G[p] \circ \eta_x \Rightarrow \eta_y \circ F[p]$.

In a Gray 2-category, horizontal composition of two lax transformations $\eta$ and
$\theta$ along $A \xrightarrow{F,G} B \xrightarrow{H,K} C$ has *two distinct*
whiskered paths (`H[η] ∘ θ_F` vs. `θ_G ∘ K[η]`) related by a non-identity lax
interchanger cell rather than judgmental equality. Stratifying
$\mathsf{Cat}_{\mathrm{lax}}(u) : \mathsf{GrayCat}(u + 1)$ statically rejects
applying $\mathsf{StrictCat}$-only operations (`compProdFun`, `homRepFun`, and
Cartesian diagonal contraction) to $\mathsf{Cat}_{\mathrm{lax}}(u)$ (Soundness
Control **`NC-1`**), while allowing vertical composition inside each hom-category
$\mathsf{Functor}_{\mathrm{lax}}(A, B) : \mathsf{StrictCat}(u)$ to remain strict!

Kernel `v2.3.0` completes this biclosed Crans–Gray tensor interface with three
zero-`Value`-delta Core mechanisms (**`NC-32a`, `NC-35a`**):
1. **Arbitrary `k`-stage `;` Gray currying (`lam-gray-fun`)**:
   `fun^f (x₁ : A₁ ; … ; x_k : A_k) : D => …` into `FunCatLax` ($[A, B]_{\mathrm{lax}}$,
   alias `GrayHom`, backward-compatible with `FunctorLax`) and `grayFunOplax` into
   `FunCatOplax` evaluate left- and right-associated ordered multi-stage Gray
   applications at all $\omega$-dimensions while failing closed with
   `STAGE_EXCHANGE_FORBIDDEN` on any stage transposition and
   `LAX_DIAGONAL_FORBIDDEN` on same-stage lax diagonals;
2. **Whole curried Gray postcomposition (`comp-gray-cart-fun` / `compGrayCart`)**:
   inhabits $\mathsf{Functor}\bigl([B, D]_{\mathrm{lax}},\, \mathsf{FunCatLax}([A, B]_{\mathrm{cart}}, [A, D]_{\mathrm{lax}})\bigr)$,
   mapping $\beta : G_0 \Rightarrow_{\mathrm{lax}} G_1$ to $F \mapsto (\beta \triangleleft F)$,
   whose emergent `.laxity(F_0, F_1)` at $\alpha : F_0 \Rightarrow_{\mathrm{cart}} F_1$
   is judgmentally the Gray interchanger modification at all $\omega$-dimensions
   (including neutral $\alpha$ 3-cells); and
3. **Biclosed Crans–Gray enriched composition (`comp-gray-fun` / `compGray` / `compGrayOplax`)**:
   for $B, D : \mathsf{StrictCat}$, inhabits
   $\mathsf{Functor}\bigl([B, D]_m,\, \mathsf{FunCat}_m([A, B]_m, [A, D]_m)\bigr)$
   for $m \in \{\mathrm{lax}, \mathrm{oplax}\}$, whose emergent `.laxity` recovers
   the lax-over-lax and oplax-over-oplax Crans–Gray horizontal interchanger
   judgmentally by `refl`, powering 1-line functoriality of Ara–Guetta lax arrow
   and comma $\omega$-categories! Crucially, surface hygiene separates `FunCatLax A B`
   (strict $\omega$-functor objects with lax transformations) from genuinely
   non-strict functors `HigherCategory.LaxFunctor2`, `HigherCategory.LaxFunctorBicat`,
   and `HigherCategory.PseudoFunctorBicat`.

## 2.2 Bitstream dualities and the two shifts

Each positive dimension has a reversal bit. A finite difference mask
toggles exceptions to a tail of period two. The odd tail bit is
`tail` and the even bit is `evenTail`, defaulting to `tail` when
omitted. Composition applies XOR to the two masks and to the respective
tail bits. Both shifts exchange the two tails. Hom discards the lowest
bit. The family base shift prepends a zero, so its new mask is the old
mask shifted left with the **old even tail bit** inserted at the bottom.

The table specializes these formulas to the eventually constant subgroup
𝒟, with equal odd and even tail bits. This subgroup contains the usual
dimension-one and total opposites and all their finite shifts.

| Operation | Mathematical Meaning | Exact Bitstream Formula |
| --- | --- | --- |
| $\mathrm{id}_{\mathcal{D}}$ | Identity (no dimension reversed) | `{ diff: 0n, tail: false }` |
| $T = \mathrm{Op}_1$ | Reverse 1-cells only ($\sigma(1)=1, \sigma(\ge 2)=0$) | `{ diff: 1n, tail: false }` |
| $C_n$ | Reverse $n$-cells only ($\sigma(n)=1$) | `{ diff: 1n << BigInt(n - 1), tail: false }` |
| $O = \mathrm{TotalOp}$ | Reverse all dimensions ($\sigma(d)=1$) | `{ diff: 0n, tail: true }` |
| $R = \mathrm{Co}_{\ge 2}$ | Keep 1-cells, reverse all $d \ge 2$ ($O \circ T$) | `{ diff: 1n, tail: true }` |
| $\sigma \circ \tau$ | Group composition ($\sigma^2 = \mathrm{id}_{\mathcal{D}}$) | `{ diff: σ.diff ^ τ.diff, tail: σ.tail !== τ.tail }` |
| $\mathsf{homShift}(\sigma)$ | Induced duality on $\mathrm{Hom}(x, y)$: $\tau(d) = \sigma(d+1)$ | `{ diff: σ.diff >> 1n, tail: σ.tail }` |
| $\mathsf{familyBaseShift}(\sigma)$ | Shifted base duality for fibrewise $\sigma$: $\tau(1)=0, \tau(d+1)=\sigma(d)$ | `{ diff: (σ.diff << 1n) | (σ.tail ? 1n : 0n), tail: σ.tail }` |

Notice the algebraic payoff of the last two rows. When we dualize every fibre
$E[k]$ of a dependent family $E : K \to \mathsf{Cat}_{\mathrm{cart}}$ by $\sigma$,
1-cells $p : x \to_K y$ in the base keep their direction ($\tau(1) = 0$) so
covariant transport $E[p] : E[x] \to E[y]$ still goes forward, while a $(d+1)$-cell
in $K$ acts on $d$-cells in the fibres and therefore experiences $\sigma(d)$!
Bitwise shifting satisfies:

$$
\mathsf{familyBaseShift}(T) = C_2,
\qquad
\mathsf{familyBaseShift}(O) = R,
\qquad
\mathsf{homShift}(\mathsf{familyBaseShift}(\sigma)) \equiv \sigma
$$

identically for *all* $\sigma \in \mathcal{D}$, statically rejecting unshifted
opposite families (Soundness Control **`NC-2`**). Semantically, every category
evaluates to a pair `{ core: VCatCore, dual: Duality }`, absorbing nested duals
via a fixed number of bitwise operations. Their cost depends on the number of bits in the finite mask.

## 2.3 Bunched Modal Contexts (`,` vs. `;`) and Variance Locks

To author functors `fun^f (x : Op C, y : C) => Hom C x y` directly with variables
while preventing illegal diagonal contractions, `endash` organizes typing contexts
as a **bunched modal telescope**

$$
\Gamma \;=\; \Sigma_1 \;;\; \Sigma_2 \;;\; \dots \;;\; \Sigma_m,
$$

where each stage $\Sigma_j = (x_1 :^{\mu_1, \sigma_1} A_1, \dots, x_k :^{\mu_k, \sigma_k} A_k)$
is a comma-separated Cartesian bunch of bindings annotated with variable mode
$\mu_i \in \{\mathsf{obj}, \mathsf{fun}, \mathsf{nat}\}$ and active duality lock
$\sigma_i \in \mathcal{D}$:

1. **Comma bunches (`,`)** represent simultaneous product variation in
   $\mathsf{Cart}(A_1 \times A_2, B)$, permitting diagonal pairing $(x, x)$ when
   codomains lie in $\mathsf{StrictCat}$.
2. **Semicolon boundaries (`;`)** represent sequential / Gray-curried stages
   $A_1 \to_{\mathrm{lax}} (A_2 \to_{\mathrm{lax}} B)$, across which simultaneous
   diagonal exchange is forbidden (**`NC-5`**).
3. **Contravariant and shifted locking.** Checking the source argument $x$ of
   $\mathrm{Hom}_C(x, y)$ applies $\mathsf{lockContext}(T, \Gamma)$, multiplying
   every functorial variable's active lock by $T$ (and applying
   $\mathsf{familyBaseShift}$ across `;`-stages). Referencing a functorial
   variable $x :^{\mathsf{fun}, \sigma} A$ requires $\sigma \equiv \mathrm{id}_{\mathcal{D}}$.
   Consequently:
   - In `fun^f (x : Op C, y : C) => Hom C x y`, $x$ enters with lock $T$ (from
     `Op C`), receives a second $T$ in the source slot of `Hom C x y`, and checks
     at $T \circ T = \mathrm{id}_{\mathcal{D}}$!
   - In `fun^f (x : C) => Hom C x x`, $x$ checks at $\mathrm{id}_{\mathcal{D}}$
     in the target slot but sees lock $T \neq \mathrm{id}_{\mathcal{D}}$ in the
     source slot, failing closed with `DUALITY_LOCK_MISMATCH` (**`NC-5`**)!

## 2.4 Generic functorial variables and conversion

How should an NbE kernel decide judgmental equality $F \equiv G : \mathsf{Functor}(A, B)$
between two functors of arbitrary $\omega$-categories when a functor has an
infinite tower of higher cell actions ($F_0$ on objects, $F_1$ on 1-cells, $F_2$
on 2-cells, $\dots$)?

The checker uses **generic functorial neutral variables**
$\mathbf{x} = \mathsf{VFunVar}(\ell, A)$. Unlike an ordinary object variable
$v = \mathsf{VObjVar}(\ell, \mathrm{Obj}(A))$ (which collapses to $\mathsf{tt}$
whenever $\mathrm{Obj}(A) \equiv \mathsf{Unit}$), a functorial neutral variable
$\mathbf{x} :^f A$ carries the *entire categorical identity* of $A$:

- $\mathbf{x}$ collapses to $\mathsf{tt}$ **if and only if** $A$ itself is the
  terminal category $\mathbf{1}$ (not merely when $\mathrm{Obj}(A) \equiv \mathsf{Unit}$!);
- when $A \equiv A_1 \times A_2$, $\mathbf{x}$ expands $\eta$-structurally to
  $(\pi_1(\mathbf{x}), \pi_2(\mathbf{x}))$; and
- inside `eval`, applying a functor $F$ to $\mathbf{x}$ evaluates $F(\mathbf{x})$
  whose neutral spine retains $F$'s action on formal morphisms of $A$ via lazy
  functorial lifting (`liftBodyToFun`).

On WalkingEnd the identity returns the generic variable. The constant
returns the sole object. This distinguishes the two maps despite their
agreement on objects. For some profiles the checker also observes
arrows, comparisons or coherence data. Neither the work needed to
normalize a generic image nor the cost of comparing it is constant.
The method relies on each admitted operation preserving further action
under substitution. The comma example below shows the consequences
when that invariant fails.

## 2.5 Substitution-Stable Došen Spines and Coinductive $\mathsf{Transf}^\pm$

In structural Hom-categories ($\mathbf{1}$, $A \times B$, $\mathsf{Path}(X)$,
$\mathsf{Cart}(A, B)$, $\mathsf{Functor}_{\mathrm{lax}}(A, B)$, and $\Sigma^\pm(K, E)$),
cells evaluate directly to canonical structural tuples, path spines, transformation
closures, or dependent pairs. In base, neutral, or HIT Hom-categories, morphisms
$f : x \to_C y$ normalize to **flat associative Kosta Došen spines**
`VSpine(C, x, y, [a_n, ..., a_1])`:

- $\mathrm{id}_C(x)$ evaluates to the empty spine `[]`;
- composition concatenates spines (reversing order when $\mathrm{revDim}(C.\mathrm{dual}, 1) = 1$)
  and performs adjacent boundary reductions:
  1. **Type-directed identity drop**: $F[p] \mapsto []$ whenever $p$ is judgmentally
     an identity in $\mathrm{Dom}(F)$;
  2. **Inward neutral functor fusion**: for a *neutral* functor $F$ whose domain
     Hom is a compound structural category (such as $A \times B$ or $\Sigma^\pm$),
     adjacent $[F[g], F[f]]$ fuse inward to $[F[g \circ f]]$ (so
     $F[(\mathrm{id}, g)] \circ F[(f, \mathrm{id})] \equiv F[(f, g)]$ holds by `refl`!);
  3. **Outward homomorphic distribution**: concrete functor lambdas $\lambda^f$,
     recursors, projections, and neutral functors over atomic cell domains
     distribute outward over multi-atom spines, eliminating inward/outward
     ping-pong!

A transformation $\varepsilon : \mathsf{Transf}^{\mathrm{lax}}(A, B, F, G)$ is
then a `Q`-free coinductive semantic value providing an object family
$\varepsilon_x : \mathrm{Hom}_B(F[x], G[x])$ and a hom-indexed family of laxity
transformations $\lambda_\varepsilon(x, y)$ whose action on any spine
$p = [a_n, \dots, a_1]$ expands deterministically by the **Leibniz derivation law**:

$$
\lambda_\varepsilon([]) \;\equiv\; \mathrm{id}_{\varepsilon_{x_0}},
\qquad
\lambda_\varepsilon([a_n, \dots, a_1])
\;\equiv\;
\bigcirc_{i=1}^{n}
\Bigl(
  G[a_n \circ \dots \circ a_{i+1}]
  \;\triangleright\;
  \lambda_\varepsilon(a_i)
  \;\triangleleft\;
  F[a_{i-1} \circ \dots \circ a_1]
\Bigr).
$$

### Intrinsic Hom revision

Endash 0.2.0 corrects an error in v0.1.6. That
distribution could accept a closed term of Empty when a comma
construction lost the comparison at its fourth Hom. The revised
calculation retains the two legs and the actual comparison at every
step. The regression requires rejection of the false identification
and checks ordinary identity action on both inputs. Older receipts
need a fresh check on the intended source. Zero postulates describe
what was used by a derivation relative to a checker. They do not prove
that checker consistent.

A second failure arose when a supplied naturality path was treated
as joint Cartesian action. In the presence of a circle loop, one
order of evaluation kept the loop and the other erased it. Treating
these readings as definitionally equal could prove Empty. The
revised checker separates simultaneous evaluation in FunCatCart
from the path comparison in FunCatNatural. CatNatural admits
composition on functors and invertible interchange. This distinction
preserves the loop and allows the affine pullback example to retain
its actual local functor.

The section description has a second calculation using ordinary
Hom on signed total contexts. At the last index, the two versions
are related by the projection and the inclusion of the chosen
fibre. At the next Hom the sign changes. The calculation in
HigherCategory.HomLadder retains the whole projected functor under
an arbitrary remaining number of restrictions.

The simplex construction chooses the last vertex, then continues
in its incoming slice. Restricting a label by an ordinal map and
preserving a repeated vertex under a lax map are different claims.
On a marked input the action in sequence agrees with the single
composite. Its structural inputs include the empty composite.
For a general weak action, the comparison on a triangle also
uses the local comparison at the two factors of the filling.
Reversing that paste requires the corresponding inverse data.

The two short edges can have opposite comparison directions.
At their common change the image of the incoming 4-simplex
retains an additional loop at a unit. Removing it requires a law
on that loop. Strict promotion computes the structural reading
and still maps an independently supplied top cell. The interval
construction similarly retains all its earlier endpoints and
supports independent iteration of simplex length, number of
parameters and height of a globular change. These are results
under the indicated hypotheses on actions and their restrictions.

A family can now be applied to a movement of its entire prefix.
In `Sigma (x : K; u : E.map0 x; v : D.map0 (x,u))` the movement that
acts on D contains both p and a cell above p. Changing only the latter
can change the fibre. When the family is representable, successive
extension gives a triangle and a volume with their actual boundary
pastes. The surface form `Hom E x u y v` leaves the signed movement
slot open. `Hom E p u v` selects it.

For the represented construction, the negative index is
Op(FunCatLax I (Op U)). Two opposites do different jobs. This inner
one governs the index. The outer one on the category of sections comes
from the dimension-two shift of the first variable. The section is a
whole lax transformation. Restriction gives both its Q-component at y
and the forward comparison before selecting v or f. The relative
construction restricts along the map of totals. Its comparison can
be noninvertible even when its endpoints are fixed. No claim about a
general composition of arbitrary profunctors by coends is needed.

The ordinary parameters also live in the theory. To move them,
let θ be a point of the type of input data and let ρ be a path to a
second point. Transport the source directed object along ρ. The
remaining directed movement d now lies in the target instance.
An arrow of the total is (ρ,d). At ρ ≡ refl the full action restricts
to the original directed action, including any explicit path axis.
This change of instance does not add a vertex to the simplex.
An arbitrary functor of bases calls for reindexing at
each dependent extension.

The same construction lifts the represented Hom over (K,D,E,F).
The comparison χ at q ∶ y → z is still a transformation in v and the
incoming index p. On an arrow a it computes F.laxity(q)[v] ∘ E[q][a].
The two appropriate identity inputs recover F's own laxity.
Restriction to reflexivity in the parameters gives the identity on χ.
It leaves χ free to be noninvertible. In `HigherCategory.MovingHom` a
path of the arrow generating F can still be observed in the recovered
value, as can a path between two such changes.

The surface binder `fun^m` turns a scoped expression into its action.
Each dependent entry moves over the entire earlier movement. Ordinary
parameters move along paths. Directed changes require a checked map
or section. `onMovement` applies the available action of a map to a
particular movement. Both forms elaborate to existing Core terms.

The identity root of the dependent Hom is a Core operation. In
`HigherCategory.DependentHom` the defined `Homd.root F` restricts
that representation using a displayed map F. At x,u,y the residual
is a functor on the target fibre into Cartesian index functors. It
can be weakened to the earlier presheaf observation. The comparison
in `Homd.along` retains the two open arguments in the Cartesian
presentation itself.

Joint composition in a strict category compares independent changes
at the same typed cut, including after descent to further Homs.
Reassociation uses the actual three columns and their earlier
boundaries. An arbitrary cell between composites may have no supplied
factorization. Its application must remain typed at the computed ends.
The Gray diagonal has a whole local functor into a strict target,
while its outer comparison remains directed. A separate oriented
face can still be required for a further slice. These computations
give no general confluence or consistency theorem.

Two tests explain the scope of the rules. First, the checker must
distinguish the open action of a functor F out of Path X from the
action rebuilt from x ↦ F[x]. The latter uses ap. Path induction can
relate these actions on a given path, but conversion may not silently
identify them in an arbitrary predicate. Second, the free completion
of Path X admits X as a retract. Assigning the completion a blanket
1-type bound would force that bound on X and contradict the suspension
of the circle. The former combination of unrestricted recursion and
this bound admitted a closed Empty. Free completion now preserves
higher paths. Its restriction and extension laws are explicit trusted
HIT paths at the given input. A 1-type reflection requires a separate
truncation or evidence for the particular shape.

### Naturality and substitution in version 2.8

A substitution can turn an open naturality square into a loop. Replacing that
loop by reflexivity because its endpoints now coincide would erase observable
data. In version 2.8, evaluation reads the supplied path first. Identity and
composition laws constrain it, and conversion compares it. A local set proof
can discharge these laws. Propositionality of the displayed predicate alone
does not imply that the underlying Hom is a set.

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
open weak maps retain comparison data. An indexed inverse witness can
be observed at every finite depth. Acting on a larger label also
requires the compatibility of the next comparison with projection.

One conversion check is crucial here. Transport around a loop can depend
on the entire type family. J must compare motives at a fresh endpoint and
a fresh path to it. Testing only the reflexive fibre previously identified
transport in a constant family with transport in a varying one, which
would contract the circle. The checker now rejects that identification.

The classifier distinction also affects the separate library
presentations of weak transformations.
`WeakFunCat` accepts pseudo targets at independent universe levels. It
provides operations on transformation data. The general proof of the
composition prism in `vcompWeakLaxTransf_compPrism` uses a strict target,
which includes `GrpdCat 0`. The weak path example proves coherence for the
specific point shifts. The representations retain the chosen inverses
and the action on them. Directed cells and paths have different
introduction rules.

## 2.6 The 2-Periodic Polarized Grothendieck Construction $\Sigma^\pm(K, E)$

The local computation uses a **2-periodic Grothendieck construction**. A covariant family over $K$ is
simply $E : \mathsf{Catd}(K) := \mathsf{Functor}(K, \mathsf{Cat}_{\mathrm{cart}}(u))$,
and a displayed functor $FF : \mathsf{Functord}(E, D)$ is literally a lax
transformation $\mathsf{Transf}^{\mathrm{lax}}(K, \mathsf{Cat}_{\mathrm{cart}}(u), E, D)$,
whose displayed 1-cell action on $p : x \to_K y$ and $u : \mathrm{Obj}(E[x])$ is
projected directly from $\lambda_{FF}$:

$$
\mathsf{fdapp}_1(FF, p, u) \;:=\; \bigl(\lambda_{FF}(x, y)[p]\bigr)_u \;:\; D[p](FF_x(u)) \longrightarrow_{D[y]} FF_y(E[p](u)).
$$

What is the Hom-category of a covariant total category $\Sigma^+(K, E)$ between
$(x, u)$ and $(y, v)$? An object of that Hom-category is a pair $(p, \alpha)$
with $p : \mathrm{Hom}_K(x, y)$ and $\alpha : \mathrm{Hom}_{E[y]}(E[p](u), v)$.
Notice how $\alpha$'s domain $E[p](u)$ varies *contravariantly* in a 2-cell
$\beta : p \Rightarrow p'$ of $\mathrm{Hom}_K(x, y)$: precomposing along
$E[\beta]_u : E[p](u) \to E[p'](u)$ pulls $\alpha' : E[p'](u) \to v$ *back* to
$\alpha' \circ E[\beta]_u : E[p](u) \to v$! And at the *next* dimension (3-cells
$\gamma : \beta \Rrightarrow \beta'$), variance flips *back* to covariant!

Rather than inventing an infinite hierarchy of equipment types, `endash` defines
*two mutually recursive polarities* $\Sigma^+(K, E)$ (for $E : K \to \mathsf{Cat}_{\mathrm{cart}}$)
and $\Sigma^-(B, H)$ (for $H : T(B) \to \mathsf{Cat}_{\mathrm{cart}}$):

$$
\begin{aligned}
\mathrm{Hom}_{\Sigma^+(K, E)}\bigl((x, u), (y, v)\bigr)
&\;\equiv\;
\Sigma^-\!\Bigl(
  \mathrm{Hom}_K(x, y),\;
  \lambda^f\bigl(p : T(\mathrm{Hom}_K(x, y))\bigr).\,
  \mathrm{Hom}_{E[y]}(E[p](u), v)
\Bigr),
\\[4pt]
\mathrm{Hom}_{\Sigma^-(B, H)}\bigl((p, \alpha), (p', \alpha')\bigr)
&\;\equiv\;
\Sigma^+\!\Bigl(
  \mathrm{Hom}_B(p, p'),\;
  \lambda^f\bigl(\beta : \mathrm{Hom}_B(p, p')\bigr).\,
  \mathrm{Hom}_{H[p]}(\alpha, H[\beta^{\mathrm{op}}](\alpha'))
\Bigr),
\end{aligned}
$$

with composition $(q, \beta) \circ_{\Sigma^+} (p, \alpha) \equiv (q \circ p,\, \beta \circ E[q][\alpha])$
and $(\gamma, \theta_2) \circ_{\Sigma^-} (\beta, \theta_1) \equiv (\gamma \circ \beta,\, H[\beta^{\mathrm{op}}][\theta_2] \circ \theta_1)$.
Because $H : T(B) \to \mathsf{Cat}_{\mathrm{cart}}$ reverses 1-cell composition
order on $T(B)$, $H[\beta^{\mathrm{op}}] \circ H[\gamma^{\mathrm{op}}] \equiv H[(\gamma \circ_B \beta)^{\mathrm{op}}]$
holds strictly! This 2-periodic closed loop handles *all* finite dimensions
simultaneously, making open-family $\Sigma^\pm$ associativity and directed Yoneda
`PathOut` elimination $\beta$-equations hold **judgmentally by `refl`** (**`NC-4`**).

## 2.7 Directed Abstraction And Coherent Restriction

Consider a term depending on an object of $A$. Object substitution
explains what happens at $x:A$. To bind that variable functorially
one must also account for $f:x\to y$ and changes of $f$. If the
new variable is in a family $E$, the earlier movement $p$ is an
index of the type of its change. For instance, in the positive
case the new label lies in $E(y)(E(p)u,v)$. With this $p$ fixed,
a surface is an arrow between two such labels in that very fibre.
For changing $p$ one instead takes the Hom of the total.

### Grades and projection

There are two independent choices. The map may have directed
structural comparisons, or it may carry reversals. The arrows
between maps also have a profile. For $A,B$ at levels $i,j$ the
following three mapping categories illustrate the distinction.

| Category | Objects | First Hom | Level |
| --- | --- | --- | --- |
| `LaxMap A B` | Lax maps | Lax transformations | $\max(i,j)$ |
| `WeakMap A B` | Weak maps | Lax transformations | $\max(i,j)$ |
| `WCoherent A B` | Weak maps | Coherent transformations | $\max(i,j+1)$ |

The first two rows use the conventional lax direction. Further
orientations can be specified when forming their Homs. In the last
row mixed comparisons have chosen reversals while components can
still be directed. For equal levels this is the Hom of the weak
category of weak categories. A projection to the second row fixes
objects and maps each cell at its projected ends. Each Hom is again
a weak category. In particular, taking a modification does not
reset the grade or the earlier arguments.

Consider the literal term

```en
def evaluate (A B : WeakCat 0) (x : WObj A) :=
  fun^w (F : WCoherent A B) => WeakMap.apply A B F x
```

This is a weak map from the coherent category to $B$. Its
value at a transformation is the component at $x$. Varying the
transformation gives the indicated modification component. The
introduction rule checks the action of the body. Substitution
of a fixed weak map acting on a varying argument retains the
actual intermediate endpoints of the composite. Two independent
variables can exchange in a coherent family. In contrast, a
directed comparison in one specified order supplies no general
exchange or contraction rule.

### A local transformation

Write $s:F\Rightarrow G$ for a coherent transformation. Fix $x,y$
and set $P=A(x,y)$, $D=B(Fx,Gy)$. There are two maps $P\to D$,

$$
 L(f)=G(f)s_x,\qquad R(f)=s_y F(f).
$$

The coherent restriction `WLocalComparison` gives a transformation
$L\Rightarrow R$ **in the coherent mapping category**. Its ordinary
projection is the corresponding component of the comparison between
the two whole actions. The formula at a change $f\Rightarrow g$
therefore still includes the action on that change.

Here is the recursion behind its reversal rule. Given a nonempty
sequence of input pairs in $P$, prepend the pair $(x,y)$ in $A$
and read the chosen mixed comparison of $s$ there. This removes
one restriction while retaining both endpoints at every earlier
stage. The inverse, its unit and its counit are observed at their
respective boundaries. The calculation can be repeated on any
finite input. It gives no inverse to $s_x$. Varying $s$ is a
second operation with a separate boundary. The two observation
orders may require a change of boundary before comparison.

For an existing lax cell, the library can instead ask whether
certain comparisons admit reversals. This predicate supports
recognition of lift preservation. A proof of mere existence
cannot select the reverse that the preceding computation uses.
The natural theory hence takes the coherent Hom directly.
A varying family of tested transformations retains a whole map
into the ordinary Hom along with the required tests.

### A signed diagram with a varying leg

For a weak $H:A\to B$ and $b:B$, write $T^+(H,b)$ for the
incoming total of $u:b\to Hx$. An edge over $f:x\to y$ is
labelled $H(f)u\to v$. In $T^-(H,b)$ the leg goes from $Hx$
to $b$ and the label is $u\to vH(f)$. The incoming Hom is an
outgoing total over $A(x,y)$ with classifier $f\mapsto H(f)u$
and anchor $v$. The dual formula has classifier $f\mapsto vH(f)$
at $u$. Both formulas keep the same base arrow.

For introduction, suppose that $A,B,H$ have the strict
presentations and $K$ is weak. Write $\mathcal L(K,A)$ for the
first row of the table and $H_*$ for postcomposition. We obtain
weak maps

$$
 J^\pm:T^\pm(H_*,\Delta b)\longrightarrow
       \mathcal L(K,T^\pm(H,b)).
$$

For example, an incoming input is a lax $D$ together with
$s:\Delta b\Rightarrow HD$. Its value at $x$ is $(Dx,s_x)$.
Its image of $f$ has first coordinate $Df$ and second coordinate
the square $H(Df)s_x\to s_y$. Thus the application produces
a lax diagram even though the operation on the varying input
is weak. The library recovers the coordinates after iterating
Hom restriction. For a general weak classifier the same
introduction needs comparison frames that are absent from this
strict calculation.

# 3. Topological-Height Glued NbE and Controlled Unfolding at Scale

Pure eager Normalization-by-Evaluation works effortlessly on small foundational
calculi (`< 1,000` declarations), where unfolding every transparent global `def`
during evaluation costs milliseconds. When scaling `endash` to constructive real
analysis (`ExactRat1`, Bishop regular `CauchyReal1`, forward-Taylor complex
Dirichlet $\eta(s)$) and deep algebraic hierarchies (`CommRing1`, 20-field
homological/lattice bundles, and `22,217` `0`-axiom declarations), three severe
algorithmic bottlenecks emerge in eager NbE:

1. **Deep Definition Unfolding.** Checking $f(x) \equiv f(x)$ when $f$ stands
   atop 40 layers of rational and Cauchy-sequence definitions eagerly unfolds
   both sides to multi-megabyte $\lambda$-terms before comparing identical spines.
2. **Exponential $\Sigma$-Neutral Projection Cloning.** In a record telescope
   $R = \Sigma_{f_1} \Sigma_{f_2} \dots \Sigma_{f_{20}}$ with $\eta$-conversion,
   repeatedly projecting `.snd.snd...fst` on a neutral variable $r : R$ clones
   nested $\eta$-expanded pairs exponentially if projections are not shared.
3. **Unary Peano Numerals.** Arithmetic constants such as Sernau's half-period
   modulus $18480 = 2 \cdot 9240$ allocate $O(n)$ heap nodes and overflow call
   stacks under recursive `nat-elim`.

## 3.1 Lazy Glued Definitions with Height-Ordered Fallback Forcing

In Wave 18 (`+298 LOC` TCB delta), `endash` upgraded `eval.ts` and `check.ts` to
**topological-height Glued NbE** (inspired by Coquand–Kovacs glued evaluation),
preserving **100% of judgmental conversion** without user hints:

- **Topological Height.** Because `GlobalEnv` is strictly acyclic (**`NC-7a`**),
  every transparent `def` $d$ receives an exact integer height at declaration time:
  $$
  h(d) \;=\; 1 + \max\bigl(\{0\} \cup \{h(c) \mid c \in \mathrm{directDefs}(d)\}\bigr).
  $$
- **Glued Semantic Nodes.** Evaluating `global-ref(d)` applied to spine arguments
  $\vec{v}$ produces a glued semantic value
  $\mathsf{VGlued}(d, h(d), \vec{v}, \mathsf{forceThunk})$ storing both the
  unreduced symbolic head $(d, \vec{v})$ and a memoized lazy thunk evaluating
  $d$'s body at $\vec{v}$.
- **Speculative congruence and fallback forcing.** When converting two
  glued values $u = \mathsf{VGlued}(d_1, h_1, \vec{v}_1, \tau_1)$ and
  $w = \mathsf{VGlued}(d_2, h_2, \vec{v}_2, \tau_2)$:
  1. If $d_1 = d_2$ and $|\vec{v}_1| = |\vec{v}_2|$, the converter first attempts
     pairwise conversion $\vec{v}_1 \equiv \vec{v}_2$. If every argument converts,
     `conv` returns `true` without forcing either body. The recursive argument checks have their own cost.
  2. Crucial soundness subtle point: if $d_1 = d_2$ has a *constant or
     non-injective* body (for instance `def constZero (n : Nat) : Nat := 0`),
     $\mathsf{constZero}(x)$ and $\mathsf{constZero}(y)$ have $x \not\equiv y$,
     yet must still be judgmentally equal! Therefore, if speculative spine
     comparison returns `false`, `conv` **does not fail**—it falls through and
     forces both thunks!
  3. When $d_1 \neq d_2$ (or only one side is glued), `conv` forces strictly the
     side of *maximal height* ($h_1 > h_2 \implies \text{force } \tau_1$;
     $h_2 > h_1 \implies \text{force } \tau_2$; $h_1 = h_2 \implies \text{force both}$).
     Because forcing replaces a node of height $h$ by definitions of height
     $< h$, unfolding terminates strictly in finite steps while never missing an
     equal intermediate head!

Paired with memoized `etaWrapNeutral` on `v-sigma-grpd` and compact `BigInt`
closed numerals `v-nat-lit(n)` (with iterative `nat-elim`), Glued NbE delivered
the following results on the historical 58-module `.en` library
(**`NC-25a`**):

| Benchmark Workload | Pre-Glued NbE (Wave 17) | Glued NbE (Wave 18) | Speedup / Reduction |
| --- | --- | --- | --- |
| Cold 55/58-module `.en` build (`build.mjs`) | `2,491.65 s` | `239.20 s` (`442.76 s` w/ `+3` Wave 18 modules) | **$10.4\times$ faster** ($5.63\times$ w/ larger corpus) |
| Zero-trust `.ensnap` re-verification | `2,533.22 s` | `177.32 s` | **$14.3\times$ faster** |
| Three-volume `endash book build` (`118` sections) | `3,068.70 s` (`51m 09s`) | `313.26 s` (`690.79 s` w/ Ch. 27–28 & Deligne) | **$9.8\times$ faster** |
| Shared-DAG `stdlib-en-ensnaps.json` size | `67.8 MiB` raw | `28.00 MiB` raw (`2.0 MiB` `.gz`) | **$2.42\times$ smaller** |

## 3.2 Elaborator Reducibility Attributes and Static Proof/Data Hygiene

Outside the TCB, the `.en` elaborator (`src/elab/`) exposes Lean/Rocq-style
unfolding controls: `@[reducible]`, `@[semireducible]`, `@[irreducible]`, and
constructor-guarded **`@[simpl_nomatch]`** (via `quoteGluedWithFilter`), alongside
interactive `cbn`, `dsimp`, `unfold`, and `#probe` diagnostics. Simultaneously,
`endash` enforces three static epistemic and extraction invariants:

1. **Transitive Zero-Axiom Tracking (`axiomsUsed`).** Every `declareDef`,
   `declareTheorem`, and `declareAxiom` call computes the exact transitive union
   of postulated axioms (`#print axioms`) using the stored dependency sets. All `22,217`
   library declarations satisfy `axiomsUsed === []`.
2. **OCaml-Style Proof/Data Separation (`THEOREM_DATA_PROJECTION`).** Computational
   `def` bodies are statically audited to forbid projecting runtime witnesses out
   of opaque `theorem` proofs.
3. **Anti-Vacuity & Non-Bypass Gates (`DISCARDED_PROOF_ARGUMENT` & `MISSING_REQUIRED_DEPENDENCY`).**
   In theorem spines modeling conditional mathematical reductions, the module
   comparator statically rejects proofs that silently drop hypothesis binders,
   project across constant-motive `Eq.rec`, or bypass required engine lemmas.

# 4. Worked Core Derivations: Directed, Groupoidal, and Geometric

To illustrate how the six kernel safeguards cooperate in practice, we examine
three flagship formalizations from Volume 0 (`stdlib/en/{FunctorialShowcase,CircleShowcase,SheafSchemeShowcase}.en`).

## 4.1 Synthetic Arrow Induction (`PathOut`) and $\mathrm{Hom}_{\mathsf{WalkingEnd}}(\mathsf{base}, \mathsf{base}) \simeq \mathbb{N}$

For any $Z : \mathsf{StrictCat}(u)$ and $x : \mathrm{Obj}(Z)$, the coslice
category of outgoing arrows is the covariant Grothendieck total category

$$
\mathrm{PathOut}_Z(x) \;:=\; \Sigma^+_{y : Z}\,\mathrm{Hom}_Z(x, y),
$$

with canonical basepoint $\mathsf{idPt}_x := (x, \mathrm{id}_x)$ and canonical
tautological family arrow $\rho_{x,y,p} := (p, \mathrm{id}_y) : \mathsf{idPt}_x \to (y, p)$
(since $\mathrm{Hom}_Z(x, p)(\mathrm{id}_x) \equiv p \circ \mathrm{id}_x \equiv p$
on Došen spines!). For any dependent motive $M : \mathsf{Catd}(\mathrm{PathOut}_Z(x))$
and basepoint datum $m_0 : \mathrm{Obj}(M[\mathsf{idPt}_x])$, transporting $m_0$
along $\rho_{x,y,p}$ yields synthetic directed arrow induction:

$$
\mathsf{ind}_{\mathrm{PathOut}}(M, m_0, y, p) \;:=\; M[\rho_{x,y,p}](m_0) \;:\; \mathrm{Obj}\bigl(M[(y, p)]\bigr).
$$

Because $\rho_{x,x,\mathrm{id}_x} \equiv (\mathrm{id}_x, \mathrm{id}_x) \equiv \mathrm{id}_{\mathsf{PathOut}_Z(x)}(\mathsf{idPt}_x)$
and $\rho_{x,z,q \circ p} \equiv (q, \mathrm{id}_z) \circ_{\Sigma^+} (p, \mathrm{id}_y)$
hold structurally in $\Sigma^+$, **both** the reflexivity computation rule
$\mathsf{ind}(M, m_0, x, \mathrm{id}_x) \equiv m_0$ **and** the step rule on
$q \circ p$ hold **judgmentally by `refl`** (`src/stdlib/yoneda.ts`)!

The walking endomorphism $E$ has a point $b$, a generating
endomorphism $l$ and discrete Homs. For a weak diagram of spaces
$F$ on $E$ and a strict category-valued family $D$, contextual
induction takes a function $u:F(b)\to\mathrm{Obj}(D(b))$ and a
directed square
$$
s(a): D(l)(u(a))\longrightarrow u(F(l)(a)).
$$
The rule `WEndInd` returns components $r_x$ and arrows
$D(p)(r_x(a))\to r_y(F(p)(a))$ for $p:x\to y$. Its component
at $b$ and its square at $l$ compute to $u$ and $s$.

For the [clock](./stdlib/en/Cat/WalkingEnd.en), $F$ sends $b$ to
the natural numbers and $l$ to successor. Let $D$ be the based
representable $\mathrm{Hom}_E(b,-)$. The function $u(n)=l^n$
satisfies $u(n+1)\equiv l\circ u(n)$ by the defining equation
of `power`. Thus $s(n)$ is the identity arrow. Taking
$\mathrm{encode}(p)=F(p)(0)$ gives a normalization cell
$$
p\longrightarrow \mathrm{power}(\mathrm{encode}(p))
$$
in $\mathrm{Hom}_E(b,b)$. Its discreteness supplies an equality.
The inverse law $\mathrm{encode}(\mathrm{power}(n))=n$ follows
by induction on $n$, using the unit and composition comparisons
of $F$ in the two branches. These are the homotopies of
`WalkingEnd.homEquivNat`. Only the generating tick computes
directly. In particular a right inverse of $l$ would give a
successor equal to zero, contradicting `Nat.succ_ne_zero`
(`NC-6`).

## 4.2 Univalent Circle $\Omega(S^1) \simeq \mathbb{Z}$ and Universal Groupoidification

In [FunctorialShowcase.en](./stdlib/en/FunctorialShowcase.en) and
[CircleShowcase.en](./stdlib/en/CircleShowcase.en), `endash` places directed
$\mathsf{WalkingEnd}$ side-by-side with the groupoidal Circle $S^1 : \mathsf{Grpd}(0)$:

```en
import HoTT.Circle

-- Judgmental univalence coercion along (ua Int.succEquiv)² and (ua Int.succEquiv)⁻³:
theorem ua_plus_two :
    coe (ua Int.succEquiv ∙ ua Int.succEquiv) Int.zero = Int.ofNat 2 := rfl

theorem ua_minus_three :
    coe ((symm (ua Int.succEquiv) ∙ symm (ua Int.succEquiv)) ∙ symm (ua Int.succEquiv)) Int.zero
      = Int.negSucc 2 := rfl

-- Directed loop is NOT invertible, whereas groupoidal Circle.loop IS invertible:
theorem directed_not_iso : ¬ IsIso WalkingEnd WalkingEnd.base WalkingEnd.base WalkingEnd.loop :=
  WalkingEnd.loop_not_isIso

theorem circle_loop_iso : IsIso (Path Circle) Circle.base Circle.base Circle.loop :=
  Circle.loop_isIso
```

More generally, for any strict category $C : \mathsf{StrictCat}(u)$, the kernel
HIT $\mathsf{Groupoidify}(C) : \mathsf{Grpd}(u)$ freely adjoins inverses to all
morphisms via spine-homomorphic $\eta_C : C \to \mathsf{Path}(\mathsf{Groupoidify}(C))$
satisfying $\eta_C(\mathrm{id}_x) \equiv \mathrm{refl}$ and
$\eta_C(g \circ f) \equiv \eta_C(g) \bullet \eta_C(f)$ judgmentally. For arbitrary
groupoidal X, the two induction laws identify Res(Ext(F)) with F and
Ext(Res(h)) with h. These are trusted paths between whole inputs and
their reconstructions. The resulting equivalence is between types of
maps and strict functors. A separate homotopy method based on points
and edges requires X to be a 1-type. The library checks source
functoriality, two-sided naturality and the two triangles for
**`Groupoidify ⊣ Path`**, recovering both
$\mathsf{Groupoidify}(\mathsf{WalkingEnd}) \simeq S^1$ (group-completing
$\mathbb{N}$ to $\mathbb{Z}$) and $\mathsf{Groupoidify}(\mathsf{WalkingArrow}) \simeq \mathsf{Unit}$
(contracting the directed interval $\mathbf{I} = \{0 \to 1\}$) without postulates relative to those rules.

## 4.3 Two Uses Of Local Data

Work over the local core of a small strict category. This site
retains the original arrows and uses paths between them in its
local Homs. A family of cover witnesses is stable under pullback.
Let $P$ be a presheaf of small types. The higher inductive
completion $aP$ has set-valued fibres.

For a cover $S$ of $U$ and a matching family $m$ in $aP$, glue
takes an arbitrary probe $p:V\to U$. Restricting its output along
$q:W\to V$ replaces $p$ by $pq$. This computation keeps $S$.
The pullback path compares the result at $p$ with gluing over
$p^*S$ at an identity. When $p$ belongs to $S$, every further
refinement belongs to the pullback. The matching law therefore
identifies the pulled-back family with the restrictions of $m_p$.
Silent cancellation now returns $m_p$. Function extensionality
and the set bound compare the entire matching families.

For a set-valued sheaf $Y$, the recursor extends a presheaf
map $P\to Y$. Precomposing with the unit gives the other
direction. The inverse laws provide
$\operatorname{PshHom}(aP,Y)\simeq_{\mathrm i}\operatorname{PshHom}(P,Y)$.
The library also proves pointwise idempotence and preservation
of terminal objects and binary products. Neither pullback
preservation in general nor a reflector on arbitrary category-valued
presheaves is established by these results.

A second calculation starts with two specified charts and a
coordinate change on the overlap. In
[the two-chart example](./stdlib/en/SheafSchemeShowcase.en),
the two sequences of coefficients, extended by zero to negative
indices, must agree after replacing $z$ by $-z$. This leaves the
common constant. The carrier proof works over a pointed set. For
the two-element set it rules out an identification with the
affine-line polynomial model. It does not rule out every affine
candidate. Volume II separately computes the section and first
Čech carriers of the twisting objects for all integral twists.

In Volume III another check of the distinction between a bound and
an identification uses $\lVert\Sigma^r S^0\rVert_r$. At $r=1$
the map from the Circle and its inverse extend across the
truncation. Reading back the doubled generating loop gives integer
two. Thus a type of the right truncation height cannot be identified
with a delooping of the group of order two on that ground alone.

## 4.4 What Evaluation At An Identity Detects

### A directed return

Let $A$ be weak, $a:A$, $B$ strict and $F:A\to B$ weak.
Write $X=a/A$, $c=(a,1_a)$ and $\pi:X\to A$. With a fixed
$U:B$, let $S$ be the category of lax transformations from
$\Delta U$ to $F\pi$. Write $H=B(U,Fa)$. Evaluation and extension
are maps

$$
 V:S\longrightarrow H,\quad V(s)=s_c,\qquad
 E:H\longrightarrow S,\quad E(u)_{(x,f)}=F(f)u .
$$

The unit $1_H\Rightarrow VE$ has inverse data. The return
$\epsilon:EV\Rightarrow 1_S$ comes from the square of the
section on the distinguished leg to $(x,f)$. It is directed.
For example let $A$ be the walking arrow with $a=0$. Take the
constant diagram at the walking arrow in the strict category
of categories and $U$ terminal. The constant section at zero
and the section that follows the generating edge have the same
value at $c$. Reconstruction gives the former. At the other end
the return to the latter is $0\to1$. Its reverse would give
$1\to0$. Even agreement at the evaluating point cannot supply
that reverse.

### Coherent Yoneda

Now let $G$ be a weak diagram in the weak category of weak
categories. Write $Y_a(x)=A(a,x)$ and $T$ for the coherent Hom
from $Y_a$ to $G$. When $A$ and the values of $G$ are at $i$,
raise $G(a)$ to the level $i+2$ of $T$. There is a categorical
equivalence with forward map

$$
 T\longrightarrow {\uparrow}G(a),\qquad s\longmapsto s_a(1_a).
$$

The inverse sends $u$ to the transformation with value $G(f)u$
at $f:a\to x$. For the first inverse comparison use the unit
of $G$. For the second, a component calculation gives
$G(f)s_a(1_a)\to s_x(f1_a)$, followed by the action on the
unitor. To get the comparison as a whole we need naturality
while the argument and the transformation vary. The represented
action, the coherent comparison on a changing input and exchange
at the indicated weights provide it. `CoherentYoneda.equiv`
constructs the chosen inverse data in the weak classifier.
Both the representing point and the diagram have their own
variation. This theorem does not replace an arbitrary lax
section on $X$ by a transformation coherent on every vertical
arrow.

A consequence of the equivalence is that precomposition with
a reversible arrow reflects reversibility. To use this through
a further Hom, compare the two actual endpoints by the inverse
data before restricting again. Induction on the remaining
height keeps the **same** outer leg. This is the hypothesis used
by `FixedLift.reflect`. Choosing an unrelated reversible leg at
the last step would change the statement.

### A path of transformations

For a space-valued diagram $F$ and a parameter $J$, take
$T_J$ out of $Y_a$ into the diagram $x\mapsto\operatorname{Path}(J\to F(x))$.
Every modification maps into a path category. Reflection of
reversibility gives an inverse tree back in $T_J$. If $T_J$ is
locally univalent, in the sense that paths classify arrows with
the property of being equivalences, the result becomes

$$
 \operatorname{Obj}(T_J)\simeq (J\to F(a)).
$$

A second theorem starts with a space diagram on the coslice
itself. It uses a decoder from compatible modifications to
paths of transformations to turn the directed return into a path.
Neither premise is a consequence established here of ordinary
function extensionality on component functions. This is the
precise gap between the categorical conclusion and an unrestricted
identity-type theorem.

## 4.5 Direct path induction in an ordinary context

Fix a type $A$ and a point $a$. For a family $M(b,p)$ on the total
of paths $p:a=b$, path induction moves a datum at $(a,\mathsf{refl})$
to the fibre over $(b,p)$. How can we tell whether the family moves?
Its two endpoint types alone do not suffice. For the equivalence
that exchanges the two Booleans, those types are both Bool, yet the
moving family sends true to false. The constant family of natural
numbers sends eight to eight. The examples `Literal.direct` and
`Literal.constant` compute these answers with J itself.

The unified kernel checks the family at a fresh endpoint and a
fresh path. For a dependent pair, move its first field along the
path, then move the second over that section. To apply a transported
function to a target argument, take its inverse lift, apply the
function there and correct the resulting index by the return path.
The chosen witness matters. A family opaque at the two fresh
variables can leave J neutral. In a circle cover the action on the
actual edge computes winding. The doubling map acts on the two-turn
loop with winding number four. Applying the map once more gives eight.

Both use the based total of paths from true in Bool as Unit and move
pairs in order. They have two trusted universe paths.
One drops a contractible fibre, projecting in one direction and
inserting the supplied centre in reverse. The other exchanges two
independent variables and retains the label over them. Apply these
operations to the relation $f(x)=y$ for an equivalence $f$. Its row
contracts by path induction and its column by the given fibre data.
Inserting a row centre, exchanging and projecting therefore computes
$f(x)$, while reversal selects the given preimage. The library corrects
the base loop using the identity equivalence. It proves contractibility
of the fibres of the canonical J-defined map from paths to equivalences.
This proof has no declared axioms. The two principles with their
transport laws have the strength of univalence.

One import graph supports both ordinary and directed terms.
In a pair, the two traversals of a square use different orders.
The interchange proof uses J. Weak maps carry the comparison for a
composite explicitly, so the ordinary computation of transport does
not impose Cartesian interchange on every directed family.

## 4.6 Directed families over computational paths

Which operations on paths can be used together with a directed
context? Consider the weak category $W(X)$ with objects in $X$,
identity given by reflexivity and Hom $W(x=y)$. There is no last
dimension in this rule. The universe level bounds the size of $X$.
A function acts on each successive Hom by taking its action on
paths. Given independent changes of two variables, the two routes
are related by induction on the second change. Keeping the order
in the composite makes this comparison stable under reversal in
the two-loop substitution test.

There are two useful objects one universe higher. The path category
of the universe has equalities of types as arrows. The classifier of
spaces has functions as arrows, with the path category on functions
as its Hom. The weak map `SpaceCore` from the former to the latter
sends an equality to transport. Its local action agrees with the
J-defined action. Completeness of the classifier uses the theorem
about the canonical map of Section 4.5.

For a family $D:I\to U$, write $m(p)$ for transport along the
image of $p:x=y$ under D. Fix a type T. In the incoming total
the objects over x are maps $u:T\to D(x)$. The two object types
of displayed Homs have the following descriptions.

$$
\begin{aligned}
  H_+(u,v) &= \sum_{p:x=y} (m(p)\circ u=v),\\
  H_-(u,v) &= \sum_{p:x=y} (u=v\circ m(p)).
\end{aligned}
$$

The second line takes $u:D(x)\to T$ and $v:D(y)\to T$.
Evaluation at the point of Unit in the first line identifies the
represented family with the ordinary dependent sum by an
equivalence. Its proof uses the contraction of Unit. The strictly
terminal indexing category has a different role. Its object type
permits judgmental uniqueness, for example in the empty ordinal
code and the strict terminal two-category for monad classification.

Restriction to Hom exchanges the signs. A simultaneous induction
on depth proves the space criterion for both totals when it holds
at all depths on the source and locally on the target. A chosen
reverse remains relevant to composition. In the circle family
the outgoing label has winding number two by conversion. On
the incoming side a proof about the chosen reverse identifies
the label with two successive turns.

These calculations use the same dependent path calculus as
Section 4.5. They do not grant strict Cartesian interchange to a
general path type. Library clients requiring the strict classifier
of groupoids or the entire strict core inclusion retain their
directed presentation. The concrete simplicial and Segal results
concern specified diagrams. A comparison between the entire
globular calculus and simplicial models remains open.

# 5. Untrusted Elaboration and LCF-Certified Proof–CAS Synthesis

A guiding principle of `endash` is that **heavy symbolic computation never enters
the Trusted Computing Base**. All `18` `BigInt` computer-algebra modules in
`src/cas/` execute *outside* the kernel as untrusted witness finders, reifying
their output into compact first-order algebraic certificates checked by ordinary
kernel type-checking (`checkTerm`) against definitions in `stdlib/ts/*_bridge.ts`:

$$
\text{Untrusted } \mathtt{BigInt}\text{ CAS Solver}
\;\xrightarrow{\;\text{synthesizes }(U, V, D, \text{syzygies})\;}\;
\text{Explicit Core Term}
\;\xrightarrow{\;\mathtt{checkTerm}\; (\text{0 axioms})\;}\;
\text{Verified Theorem}.
$$

| Tactic Family | Untrusted Solver Algorithm | Kernel-Checked Certificate Equations (`0` Axioms) | Representative Mathematical Applications |
| --- | --- | --- | --- |
| `cas_basis_change`, `cas_homology`, `cas_cech_p1` | Exact `BigInt` / $k[x]$ Hermite & Smith Normal Form, cycle/boundary lifts | $U A V = D$, $U U^{-1} = I$, $V V^{-1} = I$, $d_i \mid d_{i+1}$, $d_0 \circ d_1 = 0$ | Nonsplit 6-term Snake Lemma over $\mathbb{Z}$, $H^i(\mathbb{P}^1_k, \mathcal{O}(n))$ ($n = -2..2$ over $\mathbb{F}_2, \mathbb{Q}$) |
| `cas_ext`, `cas_ext_mul`, `cas_spectral_seq` | Free resolutions, Yoneda chain-map lifts, exact-couple page reduction | $d^2 = 0$, $f \circ d = d' \circ f$, $E_{r+1} \cong \ker d_r / \operatorname{im} d_r$ | Multiplicative $\mathrm{Ext}^*_{\mathbb{F}_2[x]/(x^2)}$ vs. Koszul $\Lambda(e_1,e_2)$; UCSS & $KU^*(\mathbb{R}P^2)$ AHSS |
| `cas_bar_tor`, `cas_hochschild`, `cas_cotangent`, `cas_cyclic`, `cas_derham` | Normalized Bar/Hochschild, Kähler Jacobian, Connes $(b, B)$ mixed complex | $b^2 = 0$, $bB + Bb = 0$, $d_{\mathrm{dR}}^2 = 0$, SNF rank/torsion | $\mathrm{Tor}_1^{\mathbb{Z}[C_2]} \cong \mathbb{Z}/2\mathbb{Z}$, $\Omega^1_{\mathbb{Z}[x]/(x^2)/\mathbb{Z}} \cong \mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$, Goodwillie $HP_*$ invariance, char-2 Cartier |
| `cas_group` | Schreier–Sims stabilizer chain & Todd–Coxeter coset enumeration | Bijection of Schreier generators, subgroup closure, commutator words, coset table axioms | Simplicity & order of icosahedral $A_5$ ($|A_5| = |[A_5, A_5]| = 60$, $\langle r, s \mid r^2, s^3, (rs)^5 \rangle \cong A_5$) |
| `cas_hilbert` | Buchberger Gröbner basis, S-polynomial reductions, Hilbert–Serre polynomial | Ideal membership cofactors, zero S-pair remainders, exact degree hilbert counts | $\mathbb{P}^2$, elliptic cubic ($p_a = 1$) vs. twisted cubic in $\mathbb{P}^3$ ($p_a = 0$), $\mathrm{Bl}_{(0,0)}\mathbb{A}^2$, Fano $\#\mathbb{P}^2(\mathbb{F}_2) = 7$ |
| `cas_lefschetz`, `cas_theta`, `cas_stepanov`, `cas_smith`, `cas_resultant`, `cas_gauss` | Frobenius trace & Lagrange 4-square decomposition, cyclotomic Weil seesaw, Sylvester resultant, finite Fourier | $4p - a_p^2 = \sum_{j=1}^4 s_j^2 \ge 0$, $|G(\chi_p)|^2 = p$, Bézout resultant identity, $(\mathcal{G}_\psi \circ \mathcal{G}_\psi^*)(v) = q v$ | Elliptic Hasse–Weil bounds ($p = 2, 3, 5, 7$), Rallis seesaw, Stepanov auxiliary polynomials, DVR cokernel colengths |

Every CAS tactic has paired negative controls (`NC-10b`, `NC-13b`, `NC-14b`,
`NC-15b`, `NC-16b`, `NC-17b`, `NC-18b`, `NC-19c`, `NC-20c`, `NC-21c`, `NC-22a/b`)
confirming that forged determinants ($\det U = 2$), incomplete non-Gröbner bases,
singular cubics, understated $|A_5|$ orders, or Weil-bound violations ($a_p^2 > 4p$)
are deterministically rejected by `checkTerm`.

# 6. Synthesis of the Four-Volume Monograph Library and Arithmetic Spine

Across four monograph volumes, `431` checked evidence claims, and `166`
kernel-checked literate `.en` blocks, the `endash` library (`22,217` `0`-axiom
declarations) spans four interconnected volumes cross-referenced against canonical
mathematical sources (Lurie *Higher Algebra*, *Kerodon*, *The Stacks
Project*, EGA, SGA, Cisinski, Lean *Mathlib*, Grayson *Symmetry*, *AxiomMath/Weil*,
the Lean RH/GRH repositories, and Sheridan / Hyland *Higher Computability & Effective Topos*):

1. **Volume 0 — Foundations (`1.3.0-endash`, Chapters 1–33, `208/217` checked claims, `9` explicit research boundaries).**
   Develops the directed calculus, list induction and the comparison via
   $\mathsf{ListCat}(C)$, finite combinatorics (`Fintype1`, Pigeonhole, Pascal,
   homomorphic permutation sign $\mathrm{sgn}$ and $|A_n| \cdot 2 = n!$),
   Grayson univalent loop-group symmetry $(BG, \mathrm{sh}_G)$ with Orbit–Stabilizer,
   Lagrange, and Burnside, the Structure Identity Principle (Theorem 15.3) and
   `CommRing1` univalence $(R \cong S) \simeq (R = S)$, Karoubi idempotent and
   Rezk completions, Twisted Arrow categories, Kan extensions, **Grothendieck
   fibrations $\int_{\mathcal{C}} P$ with straightening–unstraightening**,
   directed join $A \star B$, Crans–Gray tensor adjunction & synthetic 3D Gray
   cube $\mathbf{I}^{\otimes 3}$ ([CransGrayTensorCubes.en](./stdlib/en/HigherCategory/CransGrayTensorCubes.en)),
   Ara–Guetta lax arrow/comma & `Nat`-iterated Gray cube $\omega$-categories
   ([GrayCommaAndSlices.en](./stdlib/en/HigherCategory/GrayCommaAndSlices.en)),
   full simplicial `DeltaCat1` degeneracies &
   `PathOut` Street-oriental lax $\omega$-functors ([SimplicialLaxNerve.en](./stdlib/en/HigherCategory/SimplicialLaxNerve.en)),
   internalized slice-action lax functors & Bénabou's `LaxFunctor2 Terminal2Cat C ≃ MonadIn2Cat C`
   ([LaxFunctor.en](./stdlib/en/HigherCategory/LaxFunctor.en), [MonadLaxBridge.en](./stdlib/en/HigherCategory/MonadLaxBridge.en)),
   directed `SkewCat` & Bénabou `Bicat` $(a \circ -)$ Cayley–Yoneda self-representation,
   general `Bicat` morphisms, modifications, propositional `IsAdjEquivBicat`, &
   global `YonedaStrict2Cat B` biequivalence ([SkewCategory.en](./stdlib/en/HigherCategory/SkewCategory.en),
   [Bicategory.en](./stdlib/en/HigherCategory/Bicategory.en), [SpanBicategory.en](./stdlib/en/HigherCategory/SpanBicategory.en),
   [BicategoryCoherenceCore.en](./stdlib/en/HigherCategory/BicategoryCoherenceCore.en)),
   all-$n$ Rezk Complete Segal $(\infty, 1)$-spaces & thin 2-complicial $(\infty, 2)$
   nerves ([SegalSpaces.en](./stdlib/en/HigherCategory/SegalSpaces.en),
   [AllNSegalAndComplicial.en](./stdlib/en/HigherCategory/AllNSegalAndComplicial.en)),
   [relative dependent Hom, the skew laws and Cayley counterexamples](./stdlib/en/HigherCategory/HomdSlicesAndSkewSharpness.en),
   [the nine facets of the path associahedron](./stdlib/en/HigherCategory/PathAssociahedron.en),
   [span transfer](./stdlib/en/HigherCategory/NativeWeakPathAndSpanPseudoCat.en),
   [ordered interchange and affine pullback](./stdlib/en/HigherCategory/GrayDiagonalAndDiamondUnification.en),
   [coherent transformations and the CaTT interpretation](./stdlib/en/HigherCategory/WeakTransformationsAndCaTTComparison.en),
   cover completion with set-valued output, the six-term snake
   for abelian groups and the exactness calculation for a supplied window.
2. **Volume I — Synthetic & Computational Higher Algebra (`1.1.0-endash`, Chapters 1–28, `95/96` checked claims, `49/49` HA entries with checked owners).**
   Formalizes pointed spaces, wedge/smash products ($\Sigma_* X_* \simeq_* S^1_* \wedge X_*$),
   $\Omega$-spectra and calculations with their specified mapping
   spaces. In the stable example, the two adjacent zero composites
   give containment of the image in the kernel. A reverse inclusion
   requires a further hypothesis. The heart construction
   (`HA 1.2.1.11`, `heartToAbelianCat` in
   [TStructureHeart.en](./stdlib/en/HigherAlgebra/TStructureHeart.en))
   takes biproduct closure, kernels, cokernels and normality in
   `HeartBBDData`. Other examples include bounded Dold–Kan, Day convolution
   $F \circledast G$, relative tensor products $M \otimes_A N$, split-coequalizer
   Barr–Beck monadicity, symmetric monoidal dualizability and Dennis traces,
   Kähler differentials $\Omega^1_{B/A}$ and Hensel étale square-zero lifting
   rigidity (`@ha[7.5.1.1]`), Morita equivalence $\mathrm{Mod}_R \simeq \mathrm{Mod}_{M_2(R)}$
   and Azumaya separability, free loop spaces $\mathcal{L}X \simeq \Sigma_{x:X}(x=x)$,
   closed monoidal six-functor recollement and Verdier shriek–star duality
   $\mathbb{D}_Y(f_! F) \cong f_* \mathbb{D}_X(F)$, Harder–Narasimhan concavity
   and Bost's Slope Vanishing Inequality, inductive $m$-step Rallis seesaw
   duality, DVR Smith cokernel colength bounds (`dvr_colength_le_val_of_smith`),
   general finite-group Fourier–Gauss inversion, Bishop regular `CauchyReal1`
   with choice-free tightness `real_eq_of_not_lt_and_not_gt` and forward-Taylor
   paired Dirichlet $\eta(s)$ (`not_isNontrivialZetaZero_three_quarters`),
   **choice-free spherical Behrend 3-AP-free sets (`exists_spherical_behrend_three_term_free`
   in [BehrendSparsityAndColengthDvd.en](./stdlib/en/HigherAlgebra/BehrendSparsityAndColengthDvd.en))**,
   and Hilbert–Schmidt dispersion with Wolsey submodular greedy covering.
3. **Volume II — Synthetic & Computational Algebraic Geometry (`0.8.0-endash`, Chapters 1–26 + Appendices B & C, `90/90` checked claims, `55/55` AG entries with checked owners).**
   Develops functor-of-points $\mathrm{Spec}(A)$, Zariski `QCoh` and faithfully
   flat `fppf` Amitsur descent (paired with a `0`-axiom Classical Prime-Stalk
   Dictionary in Appendix B), glued vector bundles and
   **$\deg : \mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} (\mathbb{Z}, +)$**,
   the Euler exact sequence $0 \to \Omega^1_{\mathbb{P}^1/R} \to \mathcal{O}(-1)^{\oplus 2} \to \mathcal{O}_{\mathbb{P}^1} \to 0$,
   $\omega_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$, Riemann–Roch, and Serre
   duality, synthetic tangent bundles $TX = X^{\mathbb{D}}$ with vector-field Lie
   brackets, $(\mathrm{rk}, c_1) : K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} \mathbb{Z}^2$,
   $\lambda$-rings, Adams operations $\psi^k([\mathcal{O}(n)]) = [\mathcal{O}(kn)]$,
   and **Grothendieck–Riemann–Roch (`grr_projective_line`)**, 2-typical Joyal
   $\delta$-rings and Witt vectors $W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$,
   higher infinitesimal jets $\mathbb{D}_m$ and characteristic-free Hasse–Schmidt
   derivatives, universal odd-$\mathbb{F}_q$ Weierstrass Stepanov bounds, and two
   bounds with different geometric assumptions.
   - **Sharp Genus-1 Hasse Curve Bound ([SharpGenus1HasseCurveRH.en](./stdlib/en/AlgebraicGeometry/SharpGenus1HasseCurveRH.en)):**
     Derives $\mathbb{Z}$-bilinearity of the endomorphism degree pairing from the
     Jordan–von Neumann parallelogram law on nonsingular Kummer models and proves
     **`sharp_genus1_hasse_trace_sq_le_four_q` ($t^2 \le 4q$)** plus odd-trace
     sharpening $t^2 + 3 \le 4q$ (attained with equality on $\mathbb{F}_3$).
   - **Short Sign-Only Deligne Frobenius Weil Bound ([DeligneSignOnlyWeilBound.en](./stdlib/en/AlgebraicGeometry/DeligneSignOnlyWeilBound.en)):**
     Formalizes the 2026 sign-only tensor-power / tridiagonal path-sum / Gysin
     induction argument (`arXiv:2611.00789v1`), proving
     `deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`
     ($|\alpha|^2 = q^w$ on smooth proper varieties) with `0` kernel axioms
     modulo a single explicitly typed pre-1993 geometric record
     `Pre1993EtaleAndWeakLefschetzAssumptions` (Grothendieck–Lefschetz trace,
     Künneth, Poincaré duality, and Weak Lefschetz).

4. **Volume III — Synthetic & Higher Computability Theory
   (`1.0.0-endash`, Chapters 1–18).** A completed run supplies
   a finite trace. Tracking in an assembly can instead give a
   propositional truncation of the existence of a program. The
   transport calculation distinguishes a program with a loop bit
   from one that is given the same name for two different Boolean
   transports. A further obstruction concerns a proposed coding
   family that agrees with every test family at some index of its
   own. Applying that contradiction to other notions of classifier
   requires a construction of the indicated coding property.

### What the higher algebra comparisons establish

A map of families over a connected delooping assigns a map in each fibre.
Over the circle, the identity and the constant map agree at the basepoint.
A path between them would contract the generating loop
(`familyMaps_varying_ne_constant`). The family classified by `uaBoolFlip`
gives a second test. Its base fibre is inhabited, yet a section would be a
fixed point of Boolean negation (`circleBoolTwist_no_global_section`).

The one-object presentation uses a functor on a product as its tensor.
A monoidal map includes a natural tensorator. An icon includes a natural
transformation. On the Boolean group under XOR, preservation of composition
rules out AND as the tensor on arrows. Naturality at the nonzero arrow
rules out an icon from the identity to the zero map.

The split spine presentation carries functors and natural transformations
at every arity. The equivalences `mapEquiv` and `iconEquiv` retain the
comparison paths. Composition agrees on arrows with their endpoints and
on components of transformations by induction on the arity. For
$C_2 \to BC_2$, the cocycles $0$ and $xy$ distinguish two monoidal
structures on one functor, even though their spine functions agree
degreewise. The associator $xyz$ satisfies the pentagon and admits no
trivialization over the identity. The comparison covers the specified
monoidal laws and split spines. A full coherent simplicial diagram would
require more operators and laws.

Concatenation on `List X` satisfies the pentagon and triangle before
truncation. Volume I, Chapter 8 proves that word extensions with their
empty-word and cons paths form a space equivalent to the generator maps,
even for a space-valued target. With a right unit, the equivalence evaluates
on singleton words. The homomorphism equivalence for the usual
binary laws takes a set monoid as target. Truncation recovers the set
construction. For pointed finite sets the verified factorization is inert
followed by active, unique up to the commuting pointed isomorphism.
The Segal equivalence is proved for powers of a space. The prespectrum
pairing adds a chosen left suspension assembly and a pointwise homotopy.
A fully coherent two-sided smash product remains open.

## 6.1 Epistemic Hygiene: The Four-Status Arithmetic Concordance

To ensure strict scientific transparency when formalizing contemporary arithmetic
reductions (Appendix C of Volume II and [ConstructiveZetaSpine.en](./stdlib/en/AlgebraicGeometry/ConstructiveZetaSpine.en)),
`endash book check` enforces a machine-audited **four-status schema** across all
`39 / 39` items of [`rh-spine-map.json`](./books/catalogs/rh-spine-map.json) (`v2`):

- **`proved-0-axioms-universal` (`28` items)**: Proved for
  all arguments satisfying the displayed hypotheses
  (including `exists_dyadic_pageN`, `lte_unit_int_odd_prime`,
  `gaussOp_dual_comp_general_finite_group`, `stepanov_count`,
  `mem_gaussFiltration_sub_defect_div_three`, `sum_vonMangoldt_div_le`,
  `eventually_primeRemainder_le_rpow`, `log_product_formula`, `star_inequality`,
  `sharp_genus1_hasse_trace_sq_le_four_q`, `exists_spherical_behrend_three_term_free`,
  `enough_forms_of_hs_dispersion`, and `long_forms_height_closure`).
- **`proved-0-axioms-certified-instances` (`5` items)**: Unconditionally proved
  for explicit finite primes/ranks via LCF CAS certificates (`by cas_smith`,
  `by cas_resultant`, `by cas_gauss`, `by cas_theta`, `by cas_stepanov`), with
  exact finite scope recorded in `certifiedScope`.
- **`classical-literature-boundary` (`3` items)**: Pre-2026 classical analytic or
  étale-cohomological theorems (e.g. Dirichlet $L$-function Euler-product /
  Mellin bridge and pre-1993 étale/Weak-Lefschetz inputs) isolated as explicit
  hypothesis records rather than postulated global axioms.
- **`bridge-hypothesis-boundary` (`3` items)**: Explicit 2026 bridge hypotheses
  (`SernauDirichletGRHBridge1` in `sernau_dirichlet_grh_spine_from_literature_and_star_bridge`),
  with a model in `sernau_bridge_toy_model_inhabited` under a
  positive multiplier and the stated primality condition. The
  model uses specific terms, including zero remainders.
  The omission examples (`NC-24c` and `NC-25c`) test the
  dependence of the implications on their hypotheses.

Thus a critical-strip conclusion still takes the corresponding
literature and bridge data. In the Dirichlet calculation the
polar witness and the comparison data remain visible. A concrete
example inhabiting a record at different parameters cannot
discharge those inputs. Neither statement proves an unconditional
Riemann Hypothesis or Dirichlet GRH.

# 7. Research Boundaries, Related Work, and Conclusion

## 7.1 Relation To Simplicial Type Theory

A comparison of proof methods should keep the objects being
compared fixed. For an ordinary set-valued functor the Hom
calculation in Section 4.4 specializes to a familiar formula.
For space-valued diagrams, however, a function defined just on the
object type of a directed base does not include its directed
action. A transformation from the representable is the relevant
domain. The question then becomes how its paths are related to
compatible higher transformations.

The formalizations in `rzk` motivate this question. The
calculation here uses movement and successive Homs instead
of introducing a general extension solver for simplices. It
does not exhibit an interpretation of the type theory of `rzk`,
derive every permitted extension or identify the categories of
models. The earlier `emdash` work in a logical framework and
the present direct checker also have different conversion rules.
A formula proved in one requires a checked term in the other.

## 7.2 Explicit Metatheoretic and Mathematical Boundaries

1. **External Metatheory.** The kernel and release gates use 361 active test files
   (353 kernel, 8 release). The archive has 24 additional historical files.
   A mechanized metatheory for the entire combined calculus,
   including strong normalization, confluence and semantic soundness,
   remains open.
2. **Directed and weak structures.** The strict calculus includes
   whole signed Hom, off-diagonal action, multi-stage currying,
   `compGray` and `flipGray`. A judgment permitting fixed whiskering
   need not admit Cartesian joint application. Restriction of the
   Gray diagonal gives a local functor. Repeating an incoming lift
   can require a face pointing against the available cylinder.
   `GrayAction.reverse` uses a chosen equivalence for this step.
   The noninvertible case needs explicit evidence in the required
   direction.

   Three comparisons have different mathematical content. Identity
   elimination compares the two bracketings of paths internally.
   The span model has type `SpanPseudoCat : CellContext.Base.{1}`. Its representation lands in `CatNatural 1`.
   The witness for the linear representation is
   `spanTransferEmbed : Transfer.Representation.{1,1} spanLayer SliceCatGrpd0`.
   For two arbitrary spans, `spanTargetPair` constructs an inverse
   tree on the whole comparison. Both cancellations compute by
   reflexivity. For the unit we have the two whole maps and both
   cancellations at each object. `spanTargetUnit` takes the two
   additional paths at the whole transformations. The third construction,
   the Yoneda biequivalence for bicategories, uses its own dimensional
   assumptions.

   `WeakFunCat` supplies types of coherent squares and operations on
   their underlying data. `CoherentWeakFunCat` proves closure of the
   coherent subtype for strict targets. Postcomposition of a directed
   square needs an oppositely oriented comparison on one side.
   The ordered example would require $7\leq5$ without this restriction.
   The library also checks the single-sided Boolean Cayley example
   and the clock comparison from zero to one. These applications and
   the independent CaTT interpretation leave a general directed
   saturation theorem open. These particular libraries have
   separate hypotheses from the native `WCoherent` Hom. The
   general comparison between such presentations, a rule for
   arbitrary weak column introduction and a model for the full
   weak calculus remain open.
3. **General Scheme Gluing and Higher `Proj`.** Volume II proves affine `QCoh`
   and `fppf` descent together with glued invariants of $\mathbb{P}^1_R$
   ($\Gamma \simeq R$, $\mathrm{Pic} \simeq \mathbb{Z}$, $K_0 \simeq \mathbb{Z}^2$,
   GRR) and LCF-certified Hilbert–Serre polynomials for projective varieties;
   general atlas-glued arbitrary-dimension schemes and $\mathbb{P}^n_R = \mathrm{Proj}\,R[x_0,\dots,x_n]$
   cohomology for symbolic $n$ remain clean next extensions.

## 7.3 Conclusion

The dependent Hom used for the first change of variable can
itself be the input of a further change. Restricting a coherent
transformation has the same property. These two facts explain
why a finite signature can support a calculation with no fixed
dimension bound.

The Yoneda example identifies a limit on what the calculation
alone can establish. The return on a lax section can be directed.
Changing the domain to the coherent Hom gives the reversible data
for the categorical result. Passing to identity types raises a
separate question about how paths in the transformation category
are recognized. Keeping that question explicit lets the first
two arguments stand without a global extensionality postulate.

# References

1. Levent Alpoge. *Preprint on multi-scale arithmetic windows and L-function
   zero-free reductions*, 2026 (analyzed via the four-status epistemic boundary
   in Volume II Appendix C).
2. Felix A. Behrend. "On sets of integers which contain no three terms in
   arithmetical progression." *Proceedings of the National Academy of Sciences*
   32(12):331–332, 1946.
3. Alexander Beilinson, Joseph Bernstein, and Pierre Deligne. *Faisceaux
   pervers*. Astérisque 100, Société Mathématique de France, 1982.
4. Marc Bezem, Ulrik Buchholtz, Pierre Cagne, Bjørn Ian Dundas, and Daniel R.
   Grayson. *Symmetry*. Ongoing open-access book, 2025.
5. Errett Bishop. *Foundations of Constructive Analysis*. McGraw-Hill, 1967.
6. Denis-Charles Cisinski. *Higher Categories and Homotopical Algebra* /
   *Synthetic Category Theory*. Cambridge University Press, 2019–2024.
7. Thierry Coquand and András Kovacs. "Glued normalization by evaluation for
   dependent type theory." Technical notes on glued conversion with unfolding
   heights, 2019–2023.
8. Pierre Deligne. "La conjecture de Weil : I & II." *Publications Mathématiques
   de l'IHÉS* 43:273–307 (1974) and 52:137–252 (1980); see also the 2026 short
   sign-only Frobenius eigenvalue reduction (`arXiv:2611.00789v1`).
9. Kosta Došen. *Cut Elimination in Categories*. Trends in Logic 6, Kluwer
   Academic Publishers, 1999.
10. Alexander Grothendieck and Jean Dieudonné. *Éléments de géométrie
    algébrique* (EGA I–IV) and *Séminaire de Géométrie Algébrique du Bois Marie*
    (SGA 1–7). IHÉS / Springer, 1960–1973.
11. Jean-Louis Loday. *Cyclic Homology*, 2nd ed. Grundlehren der mathematischen
    Wissenschaften 301, Springer, 1998.
12. Jacob Lurie. *Higher Algebra* (2017) and *Kerodon* ([kerodon.net](https://kerodon.net)).
13. Emily Riehl and Michael Shulman. "A type theory for synthetic
    $\infty$-categories." *Higher Structures* 1(1):147–224, 2017.
14. Lukas Sernau. *Constructive/Lean formalization components for Dirichlet GRH
    correlation, RootLemma, and twisted lattices* (`lsernau/grh-lean`), 2026.
15. Henry J. S. Smith. "On systems of linear indeterminate equations and
    congruences." *Philosophical Transactions of the Royal Society of London*
    151:293–326, 1861.
16. The Stacks Project Authors. *The Stacks Project*. [stacks.math.columbia.edu](https://stacks.math.columbia.edu).
17. The Univalent Foundations Program. *Homotopy Type Theory: Univalent
    Foundations of Mathematics*. Institute for Advanced Study, 2013.
18. Laurence A. Wolsey. "An analysis of the greedy algorithm for the submodular
    set covering problem." *Combinatorica* 2(4):385–393, 1982.
19. J. Martin E. Hyland. "The effective topos." In *The L.E.J. Brouwer Centenary
    Symposium*, Studies in Logic and the Foundations of Mathematics 110:165–216,
    North-Holland, 1982.
20. Conor Sheridan. *Higher Computability Theory: Coherent Search and
    Realizability* and *EffectiveTopos* (Lean 4 formalization), 2026.
21. The emdash and endash contributors. *Functorial Type Theory: Univalent
    Foundations for Mathematics* (Volume 0, DOI `10.5281/zenodo.21544186`),
    *Volume I: Synthetic & Computational Higher Algebra*, *Volume II:
    Synthetic & Computational Algebraic Geometry*, and *Volume III:
    Synthetic & Higher Computability Theory*, 2026.
    [github.com/hotdocx/endash](https://github.com/hotdocx/endash) ·
    [github.com/hotdocx/emdash](https://github.com/hotdocx/emdash).
