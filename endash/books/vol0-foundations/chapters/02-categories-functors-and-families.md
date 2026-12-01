<a id="chapter-2"></a>

# 2. Categories, Functors, And Directed Families

An ordinary type family varies with a term in `Grpd(u)` and transports along
invertible equality paths. A directed family varies with an object of a
category $K : \mathsf{StrictCat}(u)$ and acts along directed arrows $p : k \to_K l$
that need not be invertible. In `endash`, this directed action is built directly
into the normalization-by-evaluation (NbE) kernel via bunched modal contexts,
compact bitstream dualities, generic functorial variables, coinductive
transformations, and 2-periodic dependent sums—eliminating the auxiliary
`Q`-coefficient ladder required by earlier Dedukti/rewrite-rule prototypes.

For classical category-theoretic background, see [Mac Lane](#ref-mac-lane) and
[Došen](#ref-dosen-cut-elimination); for higher-categorical context, see
[Kelly](#ref-kelly), [Bénabou](#ref-benabou), and [GPT 5.6 Codex](#ref-gpt-codex).

<a id="chapter-2-1"></a>

## 2.1 Categories With Iterated Homs And Bitstream Dualities

For a category $A : \mathsf{StrictCat}(u)$ (or $\mathsf{GrayCat}(u)$), write
$\operatorname{Obj}(A) : \mathsf{Grpd}(u)$ for its classifier of objects. For
$x, y : \operatorname{Obj}(A)$, the hom-classifier

$$
\operatorname{Hom}_A(x,y) : \mathsf{StrictCat}(u)
$$

is itself a category, not merely a set: its objects are 1-arrows $f : x \to y$,
its 1-arrows are directed 2-cells $\alpha : f \Rightarrow g$, and iterating
$\operatorname{Hom}$ exposes $n$-cells at arbitrary finite depth. Composition
is written $g \circ f : x \to z$ (“first $f$, then $g$”).

An $\omega$-category admits independent arrow reversals at every positive cell
dimension. Rather than proliferating separate syntactic constructors and manual
rewrite rules for each combination of opposites, `endash` represents **every**
dimensional duality uniformly as an infinite periodic bitstream
(`src/duality.ts`):

$$
d = \{ \mathsf{diff} : \mathsf{bigint},\; \mathsf{tail} : 0 \mid 1 \}.
$$

Bit $k \ge 0$ of $d$ specifies whether dimension $k + 1$ is reversed (`1`) or
preserved (`0`), with `tail` giving the periodic bit for all sufficiently high
dimensions:

| Mathematical symbol | Reversed dimensions | Bitstream `{ diff, tail }` | Kernel constructor |
| --- | --- | --- | --- |
| $\mathrm{id}$ | none | `{ diff: 0n, tail: 0 }` | `ID_DUALITY` |
| $T(C) = C^{\mathrm{op}}$ | dimension $1$ only | `{ diff: 1n, tail: 0 }` | `OP_DUALITY` (`op`) |
| $C_2(C) = C^{\mathrm{co}}$ | dimension $2$ only | `{ diff: 2n, tail: 0 }` | `CO_DUALITY` (`co`) |
| $R(C) = \mathsf{CoAbove2}(C)$ | dimensions $2, 3, \ldots$ | `{ diff: 1n, tail: 1 }` | `CO_ABOVE2_DUALITY` |
| $O(C) = \mathsf{TotalOp}(C)$ | all dimensions $\ge 1$ | `{ diff: 0n, tail: 1 }` | `TOTAL_OP_DUALITY` (`totalOp`) |

Duality composition is exact bitwise XOR (`composeDuality(d1, d2)`), so every
involution ($T(T(C)) \equiv C$, $O(O(C)) \equiv C$, $R(T(C)) \equiv O(C)$)
holds **judgmentally by `refl`** in $O(1)$ time, and shifting into
$\operatorname{Hom}_{d(C)}(x, y)$ simply right-shifts the bitstream (`shiftDuality(d)`)
while swapping $(x, y)$ iff bit $0$ is set!

<!-- evidence:CAT-ITERATED-HOMS -->

> **Formal status — checked.** Evidence `CAT-ITERATED-HOMS` covers categories,
> object classifiers, iterated hom-categories, and exact bitstream duality
> computation (`WalkingEnd.Cat`, `WalkingArrow.Cat`, `JoinSpectra.opCat1`).

<a id="chapter-2-2"></a>

## 2.2 The Equality-Local Category `Path(A)`

Every groupoid $A : \mathsf{Grpd}(u)$ embeds into $\mathsf{StrictCat}(u)$ via
its path category $\mathsf{Path}(A)$, with

$$
\operatorname{Obj}(\mathsf{Path}(A)) \equiv A,
\qquad
\operatorname{Hom}_{\mathsf{Path}(A)}(x, y) \equiv \mathsf{Path}(x =_A y).
$$

Identity is $\mathsf{refl}_x$ and composition is path concatenation. Every
ordinary function $f : A \to B$ lifts functorially to
$\mathsf{Path}(f) : \mathsf{Path}(A) \to \mathsf{Path}(B)$ via `eqAp`. Crucially,
this inclusion never collapses direction: in `WalkingEnd`, `WalkingEnd.loop_not_isIso`
proves $\neg\,\mathsf{IsIso}(\ell)$, and in `WalkingArrow`,
$\operatorname{Hom}(1, 0) \simeq \mathsf{Empty}$ while $\operatorname{Hom}(0, 1) \simeq \mathsf{Unit}$.

<!-- evidence:CAT-PATH-CATEGORY -->

> **Formal status — checked.** Evidence `CAT-PATH-CATEGORY` covers `Path`
> embedding, path-functor action, and strict non-collapse of directed homs into
> groupoidal paths (`WalkingArrow.hom10_empty`, `SIP.PathCat1`).

<a id="chapter-2-3"></a>

## 2.3 Bunched Contexts And Generic Functorial Variables

In `endash`, functors are introduced directly by **functorial lambda abstraction**
$\lambda^f x : A.\, t$ inside **bunched modal contexts** (`src/context.ts`):

- a **comma** ($\Gamma, x : A$) adds an independent Cartesian sibling in the
  same variance zone, permitting exchange, weakening, and diagonal contraction;
- a **semicolon** ($\Gamma ; x :^f A$) advances across a directed dependency or
  variance boundary, enforcing variance discipline automatically during type
  checking!

A functor $F : A \to B$ in `StrictCat(u)` acts on objects ($F[x]$) and on whole
hom-categories ($F_1[x, y] : \operatorname{Hom}_A(x, y) \to \operatorname{Hom}_B(F[x], F[y])$),
satisfying the strict functor laws

$$
F[\mathrm{id}_x] \equiv \mathrm{id}_{F[x]},
\qquad
F[g \circ f] \equiv F[g] \circ F[f]
$$

natively in the NbE evaluator via generic functorial spine normalization.

<!-- evidence:CAT-FUNCTOR-CALCULUS -->

> **Formal status — checked.** Evidence `CAT-FUNCTOR-CALCULUS` covers object
> action, iterated hom-functor action, functor composition, and generic
> identity/composition laws (`Adjunction`, `StrictCat.toCat1`).

<a id="chapter-2-4"></a>

## 2.4 Coinductive Transformations `Transf(±)` And Naturality

For parallel functors $F, G : A \to B$, `endash` provides polarity-indexed
transformation categories $\mathsf{Transf}^+(F, G)$ (conventional lax) and
$\mathsf{Transf}^-(F, G)$ (oplax), alongside strict Cartesian transformations in
$\mathsf{Cart}(A, B)$. An inhabitant $\eta : \mathsf{Transf}^+(F, G)$ exposes:

1. its diagonal point component $\eta_x : F[x] \to_B G[x]$ (`tapp0`); and
2. its Došen off-diagonal arrow action $\eta[f] : F[x] \to_B G[y]$ (`tapp1`)
   for $f : x \to_A y$, together with retained naturality cells comparing
   $G[f] \circ \eta_x \Rightarrow \eta_y \circ F[f]$.

In `StrictCat`, 2-endomorphisms of the identity satisfy strict middle-four
interchange (`EckmannHilton.strictCat_middle_four`), whereas in `GrayCat` left
and right whiskering over the walking square remain genuinely distinct
(`GrayInterchanger.whiskering_ne`).

<!-- evidence:CAT-TRANSFOR-CALCULUS -->

> **Formal status — checked.** Evidence `CAT-TRANSFOR-CALCULUS` covers point
> components, Došen off-diagonal `tapp1` cuts, strict naturality in `Cart`, and
> retained lax naturality in `GrayCat` (`Adjunction.dosen_cut_right`,
> `GrayInterchanger.whiskering_ne`).

<a id="chapter-2-5"></a>

## 2.5 Directed Families Over $\mathsf{Cat}_{\mathrm{cart}}$

Public functor categories $\operatorname{Hom}_{\mathsf{Cat}}(A, B) = \mathsf{Functor}(A, B)$
have strict functors as objects and lax transformations as 1-arrows. Admitted
directed families over $K$ instead target the **Cartesian coefficient category**
$\mathsf{Cat}_{\mathrm{cart}}$, whose mapping homs $\mathsf{Cart}(A, B)$ select
strict transformations:

$$
E : K \longrightarrow \mathsf{Cat}_{\mathrm{cart}}.
$$

Each object $k : K$ determines a fibre category $E[k]$, and each directed base
arrow $p : k \to_K l$ induces a covariant reindexing functor

$$
E[p] : E[k] \longrightarrow E[l]
$$

without requiring $p$ to be invertible. A displayed map $\Phi : E \Rightarrow D$
supplies fibre functors $\Phi[k] : E[k] \to D[k]$ and directed transport
comparison cells $D[p](\Phi[k](u)) \to \Phi[l](E[p](u))$.

<!-- evidence:CAT-DIRECTED-FAMILIES -->

> **Formal status — checked.** Evidence `CAT-DIRECTED-FAMILIES` covers
> $\mathsf{Cat}_{\mathrm{cart}}$-valued families, fibre evaluation, covariant
> arrow transport, and displayed functoriality (`LCCC.Fam`, `WalkingEnd.encode`).

<a id="chapter-2-6"></a>

## 2.6 2-Periodic Totals `Sigma(±)` And Sections `Pi`

Given $E : K \to \mathsf{Cat}_{\mathrm{cart}}$, `endash` forms **2-periodic
Grothendieck totals** $\Sigma^+_K E$ (covariant/lax total) and $\Sigma^-_K E$
(contravariant/oplax total), as well as the coherent section category
$\Pi_K E$. An object of $\Sigma^+_K E$ is a pair $(k, u)$ with $u : E[k]$, and
a 1-arrow $(k, u) \to (l, v)$ is a pair $(p, \alpha)$ with $p : k \to_K l$ and
$\alpha : E[p](u) \to_{E[l]} v$, including the canonical directed transport
arrow $(p, \mathrm{id}_{E[p](u)}) : (k, u) \to (l, E[p](u))$.

<!-- evidence:CAT-SIGMA-PI -->

> **Formal status — checked.** Evidence `CAT-SIGMA-PI` covers 2-periodic
> `Sigma(±)` totals, canonical transport arrows, and `Pi` section evaluation
> (`LCCC.sigma_pullback_equiv`, `LCCC.pullback_pi_equiv`).

### 2.6.1 Fibrewise Contexts

Independent sibling declarations $k : K ; b : B[k], c : C[k]$ separated by `,`
in a bunched context lower transparently through the fibrewise product family
$P(B, C)[k] := B[k] \times C[k]$ with componentwise projections, pairing,
exchange, and diagonal contraction—while forbidding ill-typed exchange across a
`;` dependency edge.

<!-- evidence:CAT-FIBREWISE-CONTEXT -->

> **Formal status — checked.** Evidence `CAT-FIBREWISE-CONTEXT` covers
> fibrewise product contexts, projections, pairing, and derived swap/diagonal
> maps (`CartesianAdj.binary_product_hom_equiv`).

### 2.6.2 Base Change And Evaluation

Pulling a family $D : K \to \mathsf{Cat}_{\mathrm{cart}}$ back along $F : A \to K$
yields $(F^* D)[a] \equiv D[F[a]]$ by direct functorial substitution, together
with totalization $\mathsf{Tot}(F, D) : \Sigma_A (F^* D) \to \Sigma_K D$ and
constant-domain displayed evaluation $\mathsf{Eval}_d$.

<!-- evidence:CAT-BASE-CHANGE-TOTALIZATION -->
<!-- evidence:CAT-DISPLAYED-EVALUATION -->

> **Formal status — checked.** Evidence `CAT-BASE-CHANGE-TOTALIZATION` and
> `CAT-DISPLAYED-EVALUATION` cover pullback base change, totalization, and
> Cartesian evaluation (`LCCC.sigma_pullback_equiv`, `LCCC.frobenius_equiv`).

<a id="chapter-2-7"></a>

## 2.7 Representables And Variance

Fixing $x : K$, the covariant representable family
$\mathsf{Rep}_x[k] := \operatorname{Hom}_K(x, k)$ acts on $p : k \to l$ by
postcomposition ($q \mapsto p \circ q$), while varying the source along
$r : x \to y$ acts contravariantly by precomposition ($q \mapsto q \circ r$).
In `endash`, bunched variance tracking and bitstream dualities keep covariant
lower-star ($p_*$) and contravariant upper-star ($r^*$) distinct throughout
elaboration and NbE evaluation.

<!-- evidence:CAT-REPRESENTABLE -->

> **Formal status — checked.** Evidence `CAT-REPRESENTABLE` covers covariant
> representables, contravariant source reindexing, and Yoneda object
> equivalences (`SIP.idToIso1`, `Simplicial.simplex2_unpack_beta`).

<a id="chapter-2-7-1"></a>

### 2.7.1 Direct `Q`-Free Dependent Hom (`homd` / `homdc`) And The Hom Of A Total

Let $E : K \to \mathsf{Cat}_{\mathrm{cart}}$, and fix $(x, u)$ and $(y, v)$ in
$\Sigma^+_K E$. Over a base arrow $f : x \to_K y$, the directed dependent hom
has fibre value

$$
\operatorname{Hom}^d_E(u, v)[f] := \operatorname{Hom}_{E[y]}(E[f](u), v).
$$

As $f$ varies across 2-cells in $\operatorname{Hom}_K(x, y)$, $E[f](u)$ sits in
the contravariant domain slot of $\operatorname{Hom}_{E[y]}(-, v)$, so
$\operatorname{Hom}^d_E(u, v)$ is a contravariant family on dimension 1 of
$I = \operatorname{Hom}_K(x, y)$:

$$
\operatorname{Hom}^d_E(u, v) : T(I) \longrightarrow \mathsf{Cat}_{\mathrm{cart}}.
$$

In the archival v3.2 rewrite prototype, making this construction vary
simultaneously in $x, u, y, v, f$ required introducing an auxiliary presheaf
coefficient category $Q$ (`Homd_coeff_cat`) and a six-rung projection ladder.
In **`endash`'s direct `Q`-free kernel**, dependent hom (`homd`, plus the
mixed-variance cubical/bimodule dependent hom `homdc`) is a **first-class
kernel operation** (`src/kernel_ops.ts`, `src/eval.ts`) whose variance is
computed directly from the bitstream dualities $T = \mathsf{op}$,
$R = \mathsf{coAbove2}$, and $O = \mathsf{totalOp}$:

$$
\operatorname{Hom}_{\Sigma^+_K E}((x, u), (y, v))
\equiv
O\!\left(\sum^-_{f : O(I)} O_{\mathrm{fib}}\bigl(\operatorname{Hom}^d_E(u, v)\bigr)[f]\right).
$$

Because 2-periodic $\Sigma^{\pm}$ and bitstream dualities alternate signs
cleanly at every hom iteration, NbE evaluates $\operatorname{Hom}_{\Sigma^+_K E}$
at arbitrary finite cell depth with **zero `Q`-wrapper overhead**, recovering
$(f, \alpha : E[f](u) \to v)$ on 1-arrows while preserving exact higher-cell
directions over general $\omega$-categories!

<!-- evidence:CAT-DEPENDENT-HOM -->
<!-- evidence:CAT-SIGMA-HOM -->

> **Formal status — checked.** Evidence `CAT-DEPENDENT-HOM` and `CAT-SIGMA-HOM`
> cover `endash`'s direct `Q`-free `homd` / `homdc` operations and 2-periodic
> `Sigma(±)` hom-category reductions (`Cubical.homdc_representable_beta`,
> `Simplicial.tetrahedron_all_four_faces`).

<a id="chapter-2-8"></a>

## 2.8 The Interfaces Needed By The Main Proof

Chapter 8 uses five clean pieces of this kernel architecture:

1. `Code : W -> Cat_cart` transports `0 : Nat` forward along any based arrow
   $p : * \to x$ via successor;
2. `Rep_*` transports based arrows forward by postcomposition;
3. `power : Path(Nat) -> Hom_W(*, *)` embeds natural numbers functorially as
   loop powers $\ell^n$;
4. the contextual decoder $\mathsf{decode} : \mathsf{Code} \Rightarrow \mathsf{Rep}_*$
   produces the directed normalization 2-cell $p \Rightarrow \ell^{\mathsf{encode}(p)}$;
   and
5. 1-categorical discreteness of $\operatorname{Hom}_W(*, *)$ turns that
   directed 2-cell into propositional equality, establishing
   $\operatorname{Hom}_W(*, *) \simeq \mathbb{N}$ with `0` axioms.
