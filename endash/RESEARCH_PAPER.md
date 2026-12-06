---
title: "Functorial Type Theory Without the Profunctor Ladder: Direct Glued Normalization-by-Evaluation, Certified Algebra, and Machine-Checked Geometry in endash"
authors: "The emdash and endash contributors"
edition: "research paper"
editionVersion: "1.1.0"
publicationDate: "2026-12-06"
status: "research article"
---

> **Research-article status.** This paper presents the foundational type theory,
> direct normalization-by-evaluation kernel, LCF-certified computer-algebra
> bridge, and four-volume machine-checked formalization of **`endash`** (`v0.1.4`).
> Every formal theorem cited as checked in this article is verified with **zero
> postulated axioms** (`printAxioms === []`) across `8,281` declarations by the
> standalone `endash` kernel (`19,346 LOC` TypeScript Trusted Computing Base).
> Global metatheorems for the combined calculus (external normalization,
> confluence, and categorical model completeness) and explicit classical/analytic
> hypotheses in the arithmetic-geometry spine remain separate research boundaries
> documented in Sections 6 and 7.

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

Dependent type theory makes variable substitution computational; category theory
makes covariance, contravariance, naturality, and transport along non-invertible
arrows explicit. **Functorial Type Theory** unifies both disciplines inside a
single foundational language in which variables range over objects and morphisms
of categories, dependent families carry functorial transport, and naturality is
an internal operation that computes by cut elimination rather than an external
proof obligation. Earlier logical-framework realizations (`emdash` v3.2 in
Lambdapi) demonstrated that synthetic arrow induction, directed higher inductive
types, and sieve-based geometry compute effectively, but paid two structural
costs: reliance on an external logical-framework rewrite engine (`1,156` rewrite
rules and `210` unification hints) and a ~3,000-line profunctor/`Q`-valued
identity ladder mediating dependent hom-categories and iterated dualities.

We introduce **`endash`**, a standalone direct proof-assistant kernel,
Lean-compatible `.en` surface elaborator, and LCF-certified computer-algebra
platform that eliminates both the external logical-framework detour and the
`Q`-valued profunctor ladder. Its `19,346`-line TypeScript Trusted Computing Base
implements a bidirectional **Normalization-by-Evaluation (NbE)** checker governed
by six structural invariants: (1) stratification between strict $\omega$-categories
$\mathsf{StrictCat}(u)$ and Gray meta-categories $\mathsf{GrayCat}(u)$, preventing
Godement interchange collapse on lax transformations; (2) canonical
eventually-constant bitstream dualities $\mathcal{D} \cong \mathbb{Z}_2^\omega$
represented without normalization passes as `{ diff: bigint, tail: boolean }` and
closed in $O(1)$ bitwise operations under hom-shifting and dependent-family base
shifting; (3) bunched modal contexts separating Cartesian product bunches (`,`)
from ordered Gray telescopes (`;`); (4) generic functorial neutral variables
$\mathbf{x} :^f A$ deciding $\omega$-functor conversion in $O(1)$ steps without
collapsing terminal-object categories; (5) substitution-stable Kosta Došen
morphism spines paired with `Q`-free coinductive transformations $\mathsf{Transf}^\pm$
and 2-periodic polarized Grothendieck constructions $\Sigma^\pm(K, E)$ in which
open-family associativity and directed Yoneda $\beta$-laws hold judgmentally by
`refl`; and (6) topological-height **Glued NbE** (`v-glued`) with speculative
$O(1)$ same-head congruence, height-ordered fallback forcing, lazy memoized
$\Sigma$-neutrals, and native `BigInt` numerals.

Outside this small kernel, an untrusted `.en` elaborator and `19` exact `BigInt`
computer-algebra engines synthesize unimodular Smith Normal Form, Gröbner,
projective-resolution, Schreier–Sims, Todd–Coxeter, Frobenius-trace, finite
Fourier–Gauss, and higher-PCA / machine-trace / Blum–Swan witnesses, reifying every certificate into explicit Core proof
terms checked with zero axioms. Together, these components verify **`8,281`
axiom-free declarations** across `98` modules and `11` showcases, supporting a
four-volume machine-checked monograph series spanning univalent foundations,
Grothendieck sheafification, Lurie-style synthetic *Higher Algebra* (including
the Abelian Heart Theorem), constructive scheme theory ($\mathrm{Pic}(\mathbb{P}^1_R) \cong \mathbb{Z}$,
Grothendieck–Riemann–Roch), the sharp genus-1 Hasse curve bound ($t^2 \le 4q$),
the short sign-only Deligne Frobenius Weil bound (`arXiv:2611.00789v1`) modulo
isolated pre-1993 étale/Weak-Lefschetz hypotheses, choice-free spherical Behrend
sets, a four-status epistemic audit of the constructive Dirichlet GRH spine, and
synthetic & higher computability theory (oriented Mealy transducers, coherent search,
higher PCAs, Hyland's Effective Topos $\mathcal{E}\mathrm{ff}$, Boolean `ua(xor)`,
Internal Church's Thesis, and the Cantor–Russell Full-Witness No-Classifier Theorem).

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
2. **A `Q`-Free Polarized Dependent Calculus (§2.5–§2.6).** We replace the entire
   ~3,000-line profunctor/`Q`-ladder with coinductive lax/oplax transformations
   $\mathsf{Transf}^\pm$ obeying a strict Leibniz spine law together with a
   **2-periodic polarized Grothendieck construction $\Sigma^\pm(K, E)$**. Under
   this presentation, both open-family $\Sigma^\pm$ associativity and directed
   Yoneda (`PathOut`) induction $\beta$-rules hold **judgmentally by `refl`**.
3. **Topological-Height Glued NbE at 7,700-Declaration Scale (§3).** Scaling
   zero-axiom constructive algebra and real analysis (Cauchy reals, rational
   Taylor series, and 20-field algebraic structures) inside an intensional kernel
   without `Classical.choice` stresses naive NbE unfolding. Assigning each global
   definition its topological dependency height $h(d)$ and evaluating definitions
   to lazy glued nodes (`v-glued`) with $O(1)$ speculative same-head congruence
   and height-ordered fallback forcing yields a **$10.4\times$ cold build speedup**,
   a **$14.3\times$ `.ensnap` re-verification speedup**, and a **$2.42\times$
   shared-DAG snapshot compaction** while preserving 100% definitional
   completeness (`0` axioms, `+298 LOC` TCB delta).
4. **Worked Synthetic Directed, Groupoidal, and Geometric Bridges (§4).** We walk
   through three machine-checked pillars side-by-side: the directed equivalence
   $\mathrm{Hom}_{\mathsf{WalkingEnd}}(\mathsf{base}, \mathsf{base}) \simeq \mathbb{N}$
   (with $\neg\mathrm{IsIso}(\mathsf{loop})$), the groupoidal equivalence
   $\Omega(S^1) \simeq \mathbb{Z}$ linked to $\mathsf{WalkingEnd}$ via the
   universal groupoidification adjunction $\mathsf{Groupoidify} \dashv \mathsf{Path}$,
   and the Yoneda-reindexed `Sheafify` higher inductive type proving Grothendieck's
   Locality Theorem and $\Gamma(\mathbb{P}^1_R, \mathcal{O}) \simeq R \not\simeq \mathbb{F}_2[t]$
   with zero axioms.
5. **LCF-Certified Proof–CAS Synthesis & Three-Volume Formalization (§5–§6).**
   Eighteen untrusted `BigInt` computer-algebra modules synthesize witnesses
   outside the TCB and reify them into kernel-checked certificates (`by cas_snf`,
   `by cas_spectral_seq`, `by cas_group`, `by cas_hilbert`, `by cas_derham`,
   `by cas_lefschetz`, `by cas_theta`, `by cas_smith`, `by cas_gauss`, etc.),
   culminating in `7,721` `0`-axiom declarations across Volumes 0, I, and II—from
   Lurie's Abelian Heart Theorem (`HA 1.2.1.11`) and Grothendieck–Riemann–Roch on
   $\mathbb{P}^1$ to the sharp genus-1 Hasse bound ($t^2 \le 4q$), the
   `2611.00789v1` sign-only Deligne Frobenius Weil bound modulo pre-1993
   geometry, spherical Behrend sets, and a machine-enforced four-status epistemic
   taxonomy of the constructive Dirichlet GRH spine.

# 2. The Six-Safeguard Direct Functorial Calculus

The trusted core of `endash` resides in eight TypeScript modules (`duality.ts`,
`ast.ts`, `value.ts`, `context.ts`, `kernel_ops.ts`, `stdlib_types.ts`, `eval.ts`,
`check.ts`) totaling `17,430 LOC` with zero external runtime dependencies, zero
metavariables, and zero unification hints. Every term checked by `checkTerm` or
`inferTerm` is fully explicit. We present its core judgments and the six
invariants that keep normalization finite, confluent on its structural profiles,
and non-collapsing.

## 2.1 Universe Stratification: $\mathsf{Grpd}(u)$, $\mathsf{StrictCat}(u)$, and $\mathsf{GrayCat}(u)$

For every cumulative predicative level $u \in \mathbb{N}$ ($u \le u + 1$), `endash`
provides three universe sorts:

$$
\mathsf{Grpd}(u) : \mathsf{Grpd}(u + 1),
\qquad
\mathsf{StrictCat}(u) \le \mathsf{GrayCat}(u).
$$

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

## 2.2 Canonical Bitstream Dualities $\mathcal{D} \cong \mathbb{Z}_2^\omega$ (`duality.ts`)

An $\omega$-category admits independent arrow reversals at each positive dimension
$d \ge 1$. In finite expressions generated by dimension-1 opposite $T = (-)^{\mathrm{op}}$
and total all-dimension opposite $O = (-)^{\mathrm{tot\text{-}op}}$, every reversal
profile $\sigma : \mathbb{N}_{\ge 1} \to \{0, 1\}$ is *eventually constant*.

Rather than introducing syntactic wrapper types `Op_cat(C)`, `TotalOp_cat(C)`,
`CoAt2_cat(C)`, `CoAbove2_cat(C)` equipped with dozens of involution and
distribution rewrite rules, `endash` represents $\mathcal{D}$ directly in a
bijective, canonical **difference-from-tail** encoding:

```ts
export interface Duality {
  readonly diff: bigint; // non-negative bitmask: bit (d - 1) is 1 iff σ(d) != tail
  readonly tail: boolean; // eventual reversal value σ(d) for all sufficiently large d
}
```

Because `BigInt` suppresses leading zero bits automatically, **every element of
the group $\mathcal{D}$ has a unique normal representation with zero canonicalization
passes**:

$$
\sigma(d) \;=\; \mathsf{tail} \;\oplus\; \bigl((\mathsf{diff} \gg (d - 1)) \mathbin{\&} 1\bigr)
\qquad (d \ge 1).
$$

All five fundamental operations of $\omega$-categorical duality reduce to single
bitwise instructions:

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
via group multiplication in $O(1)$ time.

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

## 2.4 Generic Functorial Variables $\mathbf{x} :^f A$ and $O(1)$-Step $\omega$-Conversion

How should an NbE kernel decide judgmental equality $F \equiv G : \mathsf{Functor}(A, B)$
between two functors of arbitrary $\omega$-categories when a functor has an
infinite tower of higher cell actions ($F_0$ on objects, $F_1$ on 1-cells, $F_2$
on 2-cells, $\dots$)?

`endash` solves this via **generic functorial neutral variables**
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

Converting $F \equiv G : \mathsf{Functor}(A, B)$ therefore allocates *one* fresh
$\mathbf{x} = \mathsf{VFunVar}(\ell, A)$ and checks $\mathsf{convObj}(B, F(\mathbf{x}), G(\mathbf{x}))$
in a single step! Crucially, on the one-object category $\mathsf{WalkingEnd}$
($\mathrm{Obj}(\mathsf{WalkingEnd}) \equiv \mathsf{Unit}$, generated by a
non-identity endomorphism $\mathsf{loop}$), evaluating $\mathrm{id}_{\mathsf{WalkingEnd}}(\mathbf{x})$
produces $\mathbf{x}$ whereas $\mathsf{Const}(\mathsf{base})(\mathbf{x})$ produces
$\mathsf{base}$—distinguishing $\mathrm{id}_{\mathsf{WalkingEnd}} \not\equiv \mathsf{Const}(\mathsf{base})$
immediately without inspecting `loop` (**`NC-3`**)!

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

## 2.6 The 2-Periodic Polarized Grothendieck Construction $\Sigma^\pm(K, E)$

The decisive simplification over `emdash` v3.2's profunctor ladder is `endash`'s
**`Q`-free 2-periodic Grothendieck construction**. A covariant family over $K$ is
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

# 3. Topological-Height Glued NbE and Controlled Unfolding at Scale

Pure eager Normalization-by-Evaluation works effortlessly on small foundational
calculi (`< 1,000` declarations), where unfolding every transparent global `def`
during evaluation costs milliseconds. When scaling `endash` to constructive real
analysis (`ExactRat1`, Bishop regular `CauchyReal1`, forward-Taylor complex
Dirichlet $\eta(s)$) and deep algebraic hierarchies (`CommRing1`, 20-field
homological/lattice bundles, and `7,721` `0`-axiom declarations), three severe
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
- **Speculative $O(1)$ Congruence + Sound Fallback Forcing.** When converting two
  glued values $u = \mathsf{VGlued}(d_1, h_1, \vec{v}_1, \tau_1)$ and
  $w = \mathsf{VGlued}(d_2, h_2, \vec{v}_2, \tau_2)$:
  1. If $d_1 = d_2$ and $|\vec{v}_1| = |\vec{v}_2|$, the converter first attempts
     pairwise conversion $\vec{v}_1 \equiv \vec{v}_2$. If every argument converts,
     `conv` returns `true` **immediately in $O(1)$ head steps without forcing
     $\tau_1$ or $\tau_2$**!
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
dramatic, measured end-to-end improvements across the 58-module `.en` library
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
   of postulated axioms in $O(1)$ set operations (`#print axioms`). All `7,721`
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

Now consider the contextual directed HIT **$\mathsf{WalkingEnd} : \mathsf{StrictCat}(0)$**,
generated by one object $\mathsf{base}$, one non-invertible endomorphism
$\mathsf{loop} : \mathrm{Hom}(\mathsf{base}, \mathsf{base})$, discrete 1-categorical
hom-sets, and contextual displayed elimination
$\mathsf{walking\_ind}^{\mathrm{d}}(R, D, u, \sigma) : \mathsf{Functord}(R, D)$
computing judgmentally on $\mathsf{base}$ and $\lambda(\mathsf{loop}) \equiv \sigma$.

Define the spiral family $\mathsf{Code} : \mathsf{WalkingEnd} \to \mathsf{Cat}_{\mathrm{cart}}(0)$
sending $\mathsf{base} \mapsto \mathsf{Disc}(\mathbb{N})$ and $\mathsf{loop} \mapsto \mathrm{succ}$,
with `encode(p) := Code[p](0)` and `power(n) := loop^n`. How do we construct the
displayed decode map from the representable family $\mathrm{Rep}(\mathsf{base}) = \mathrm{Hom}(\mathsf{base}, -)$
without manual coherence proofs? Because `power` intertwines $\mathrm{succ}$ with
postcomposition $(\mathsf{loop} \circ -)$ *judgmentally* on Došen spines:

$$
\mathsf{power}(\mathrm{succ}\,n) \;\equiv\; \mathsf{loop} \circ \mathsf{power}(n),
$$

the spiral transformation $\sigma : (\mathsf{loop} \circ -) \circ \mathsf{power} \Rightarrow \mathsf{power} \circ \mathrm{succ}$
is literally **`idTransf`**, a 1-token identity certificate! Instantiating
$\mathsf{walking\_ind}^{\mathrm{d}}$ with that 1-token spiral produces both round-trips:

- `encode(power n) = n` by 2-line `Nat` induction (step holds by `rfl`);
- `power(encode p) = p` by extracting the Leibniz normalization cell
  `walkingNormCell(base, p)` into discrete $\mathrm{Hom}(\mathsf{base}, \mathsf{base})$,
  which evaluates **judgmentally to `id`** on every closed loop power $\mathsf{loop}^k$!

Conversely, mapping $\mathsf{WalkingEnd}$ into the monoid $(\mathbb{N}, +, 0)$
sending $\mathsf{loop} \mapsto 1$ reduces $\mathsf{loop} \circ r = \mathrm{id}$ to
$1 + \mathrm{encode}(r) = 0$ in $\mathbb{N}$, proving $\neg\mathrm{IsIso}(\mathsf{loop})$
into $\mathsf{Empty}$ (**`NC-6`**).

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
$\eta_C(g \circ f) \equiv \eta_C(g) \bullet \eta_C(f)$ judgmentally. Unlike
`emdash` v3.2 (where source functoriality of `Groupoidify` remained open),
`endash` proves full source functoriality and packages the universal left
adjoint **`Groupoidify ⊣ Path`**, recovering both
$\mathsf{Groupoidify}(\mathsf{WalkingEnd}) \simeq S^1$ (group-completing
$\mathbb{N}$ to $\mathbb{Z}$) and $\mathsf{Groupoidify}(\mathsf{WalkingArrow}) \simeq \mathsf{Unit}$
(contracting the directed interval $\mathbf{I} = \{0 \to 1\}$) with `0` axioms!

## 4.3 Yoneda-Reindexed `Sheafify` HIT, Locality Theorem, and $\mathbb{P}^1_R$

In Grothendieck topos theory, constructing the sheafification reflector
$a_J : \mathsf{Psh}(\mathcal{K}) \to \mathsf{Sh}(\mathcal{K}, J)$ constructively
without Lawvere–Tierney impredicative resizing or classical choice requires an
inductive-recursive or higher-inductive cover completion. `endash` internalizes
a **Yoneda-reindexed `Sheafify` HIT** (`sheaf-ret`, `sheaf-glue`, `sheaf-is-set`,
`sheaf-pullback`, `sheaf-silent`, `sheaf-rec`) directly in `StrictCat`:

- Given a cover $S \in J(U_0)$, a matching family $m$ on $S$, and any probe
  $p : V \to U_0$, `sheaf-glue(U_0, V, p, S, cov, m)` glues the pulled-back
  matching family directly at stage $V$, making functoriality in $V$ structural!
- From these constructors, `src/stdlib/sites_and_sheafification.ts` proves
  **Locality Theorem 20.1** (`Sheaf.sheafify_is_sheaf`), the universal reflection
  adjunction $a_J \dashv \iota$, idempotence $a_J(a_J P) \simeq a_J P$, and finite
  product preservation $a_J(P \times Q) \simeq a_J P \times a_J Q$ in `1.06 s`
  with **`0` postulated axioms** (discharging five upstream Lambdapi axioms), while
  verifying non-collapse $(a_J\,\mathsf{Empty})(U) \to \mathsf{Empty}$ on
  non-empty covers vs. collapse $(a_J\,\mathsf{Empty})(D(0)) \simeq \mathsf{Unit}$
  on the empty Zariski cover (**`NC-11b`**).

Building on principal invertibility sieves $D_R(f)$ and two-chart Laurent gluing
$(R[t], R[u], R[t, t^{-1}], u = t^{-1})$, [SheafSchemeShowcase.en](./stdlib/en/SheafSchemeShowcase.en)
proves global regular sections $\Gamma(\mathbb{P}^1_R, \mathcal{O}) \simeq R$ for
every h-set commutative ring $R$ and refutes $\mathbb{P}^1_{\mathbb{F}_2} \simeq \mathbb{A}^1_{\mathbb{F}_2}$
constructively into $\mathsf{Empty}$ (since $|\Gamma(\mathbb{P}^1_{\mathbb{F}_2}, \mathcal{O})| = 2$
whereas $\mathbb{F}_2[t]$ is infinite).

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
| `cas_snf`, `cas_homology`, `cas_cech_p1` | Exact `BigInt` / $k[x]$ Hermite & Smith Normal Form, cycle/boundary lifts | $U A V = D$, $U U^{-1} = I$, $V V^{-1} = I$, $d_i \mid d_{i+1}$, $d_0 \circ d_1 = 0$ | Nonsplit 6-term Snake Lemma over $\mathbb{Z}$, $H^i(\mathbb{P}^1_k, \mathcal{O}(n))$ ($n = -2..2$ over $\mathbb{F}_2, \mathbb{Q}$) |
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

# 6. Synthesis of the Three-Volume Monograph Library and Arithmetic Spine

Across `118` monograph sections, `376` evidence-registered claims, and `128`
kernel-checked literate `.en` blocks, the `endash` library (`7,721` `0`-axiom
declarations) spans three interconnected volumes cross-referenced against ten
canonical mathematical sources (Lurie *Higher Algebra*, *Kerodon*, *The Stacks
Project*, EGA, SGA, Cisinski, Lean *Mathlib*, Grayson *Symmetry*, *AxiomMath/Weil*,
and the Lean RH/GRH repositories):

1. **Volume 0 — Foundations (`1.3.0-endash`, Chapters 1–33, `194/203` checked claims, `9` explicit research boundaries).**
   Establishes the direct calculus, Lean `Init.Data.List` subsumption via
   $\mathsf{ListCat}(C)$, finite combinatorics (`Fintype1`, Pigeonhole, Pascal,
   homomorphic permutation sign $\mathrm{sgn}$ and $|A_n| \cdot 2 = n!$),
   Grayson univalent loop-group symmetry $(BG, \mathrm{sh}_G)$ with Orbit–Stabilizer,
   Lagrange, and Burnside, the Structure Identity Principle (Theorem 15.3) and
   `CommRing1` univalence $(R \cong S) \simeq (R = S)$, Karoubi idempotent and
   Rezk completions, Twisted Arrow categories, Kan extensions, **Grothendieck
   fibrations $\int_{\mathcal{C}} P$ with straightening–unstraightening**,
   directed join $A \star B$, Yoneda-reindexed `Sheafify`, and `AbelianCat`
   6-term Snake / Long Exact Sequence homology.
2. **Volume I — Synthetic & Computational Higher Algebra (`1.1.0-endash`, Chapters 1–28, `92/92` checked claims, `49/49` HA items proved).**
   Formalizes pointed spaces, wedge/smash products ($\Sigma_* X_* \simeq_* S^1_* \wedge X_*$),
   $\Omega$-spectra $\mathsf{Sp}$ and generalized cohomology, synthetic stable
   $(\infty,1)$-categories with Verdier triangulated $h\mathcal{C}$, and
   **Beilinson–Bernstein–Deligne / Lurie's Abelian Heart Theorem (`HA 1.2.1.11`,
   `heartToAbelianCat` in [TStructureHeart.en](./stdlib/en/HigherAlgebra/TStructureHeart.en))**,
   which directly inhabits Volume 0's `AbelianCat` so every t-structure heart
   automatically inherits `Coim ≃ Im`, the Snake Lemma, and the Long Exact
   Sequence! Subsequent chapters establish bounded Dold–Kan, Day convolution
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
3. **Volume II — Synthetic & Computational Algebraic Geometry (`0.8.0-endash`, Chapters 1–26 + Appendices B & C, `90/90` checked claims, `55/55` AG items proved).**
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
   landmark unconditional Weil-bound formalizations:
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

## 6.1 Epistemic Hygiene: The Four-Status Arithmetic Concordance

To ensure strict scientific transparency when formalizing contemporary arithmetic
reductions (Appendix C of Volume II and [ConstructiveZetaSpine.en](./stdlib/en/AlgebraicGeometry/ConstructiveZetaSpine.en)),
`endash book check` enforces a machine-audited **four-status schema** across all
`39 / 39` items of [`rh-spine-map.json`](./books/catalogs/rh-spine-map.json) (`v2`):

- **`proved-0-axioms-universal` (`28` items)**: Unconditionally proved in full
  mathematical generality with `0` axioms, `0` `Classical.choice`, and `0` `LEM`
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
  verified non-vacuous by the universal `0`-axiom inhabitation theorem
  `sernau_bridge_toy_model_inhabited` and four semantic ablation countermodels
  (`NC-24c` / `NC-25c`).

Thus `endash` **does not claim an unconditional kernel proof of the classical
Riemann Hypothesis or Dirichlet GRH**; instead, it makes every constructive
algebraic, combinatorial, and diophantine engine 100% axiom-free and makes every
remaining analytic/cohomological input machine-inspectable in the type signature.

# 7. Research Boundaries, Related Work, and Conclusion

## 7.1 Comparison with Related Proof Systems

| System | Groupoidal HoTT / Univalence | Native Directed Categories & Lax Cells | Axiom-Free Constructive Canonicity | Integrated LCF CAS Tactics |
| --- | --- | --- | --- | --- |
| **Lean 4 / Mathlib** | Analytic quotients (`Quot.sound`, `Classical.choice`) | Analytic library (`CategoryTheory.*`) | Classical axioms pervasive | External / tactic ring/linarith |
| **Cubical Agda / Arend** | Native cubical intervals & univalence | Analytic encodings over cubical types | Yes (computational univalence) | Limited |
| **`rzk` (Riehl–Shulman)** | Simplicial topos layer | Directed simplices via tope logic | Axiomatic Segal/Rezk assumptions | No |
| **`emdash` v3.2 (Lambdapi)** | Circle, `Groupoidify` target UMP | Native via 1,156 LF rules + `Q`-ladder | External OCaml rewrite oracle | TypeScript v3.2 bridge |
| **`endash` (`v0.1.4`)** | Native `Grpd(u)`, `ua`/`coe`, `Trunc`, `WType`, HITs | Native `StrictCat`/`GrayCat`, `Q`-free $\Sigma^\pm$, ω-transfors, Glued NbE | **`8,281` decls with `0` axioms** (`19,346 LOC` TCB) | **`17` LCF `BigInt` CAS tactics** |

## 7.2 Explicit Metatheoretic and Mathematical Boundaries

1. **External Metatheory.** While `endash`'s `19,346 LOC` kernel is tested by
   `338` positive and negative soundness checks (`NC-1` through `NC-31`), a
   mechanized proof of strong normalization, confluence, and categorical model
   soundness for the full combined `Grpd` + `StrictCat` + `GrayCat` + HIT
   calculus in an external metatheory (such as Rocq, Agda, or Lean) remains open
   future work.
2. **Higher Weak $\omega$-Categories.** `StrictCat(u)` and `GrayCat(u)` capture
   strict $\omega$-categories and unilateral sesqui-/Gray interchange; full
   weak Crans–Gray tensor monoidality and weak unitors (Simpson's conjecture)
   are deliberately outside `StrictCat`/`GrayCat`.
3. **General Scheme Gluing and Higher `Proj`.** Volume II proves affine `QCoh`
   and `fppf` descent together with glued invariants of $\mathbb{P}^1_R$
   ($\Gamma \simeq R$, $\mathrm{Pic} \simeq \mathbb{Z}$, $K_0 \simeq \mathbb{Z}^2$,
   GRR) and LCF-certified Hilbert–Serre polynomials for projective varieties;
   general atlas-glued arbitrary-dimension schemes and $\mathbb{P}^n_R = \mathrm{Proj}\,R[x_0,\dots,x_n]$
   cohomology for symbolic $n$ remain clean next extensions.

## 7.3 Conclusion

Collapsing the external logical-framework and profunctor ladder did not require
sacrificing mathematical reach; on the contrary, it made large-scale synthetic
and computational mathematics practical inside a single compact checker. By
combining `StrictCat`/`GrayCat` stratification, canonical bitstream dualities,
bunched modal contexts, generic functorial neutral variables, 2-periodic
`Q`-free $\Sigma^\pm$, topological-height Glued NbE, and LCF-reified `BigInt`
computer algebra, `endash` unites univalent foundations, Grothendieck topoi,
Lurie-style *Higher Algebra*, and certified arithmetic geometry in one
executable, zero-axiom architecture.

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
