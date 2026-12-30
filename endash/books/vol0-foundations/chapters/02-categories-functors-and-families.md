<a id="chapter-2"></a>

# 2. Categories, Functors, And Directed Families

Moving an input $x$ to $y$ along a path transports every dependent
term. A directed arrow $p:x\to y$ asks for more information. To
act on $p$ the family must have directed action. Fixing a family
of strict categories gives one calculation we will use throughout
this volume. A movement starting at $u$ over $x$ and ending at
$v$ over $y$ consists of $p$ together with an arrow $E(p)u\to v$.
The two parts can themselves change.

We first take a strict base with computational composition. Section
2.7.2 uses the analogous construction with a lax diagram over a
weak base. There we specify the kind of classifier and keep its
comparisons explicit.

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

In the strict fragment, a functor can be introduced by **functorial lambda abstraction**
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

> **Formal status — checked.** `CAT-REPRESENTABLE`.
> The fixed-source family has postcomposition as its action.
> Precomposition changes the represented source. See
> `Transfor.rays` and `BasedComparison.whole`. The hypotheses
> for Yoneda equivalences are discussed in Chapter 13.

<a id="chapter-2-7-1"></a>

### 2.7.1 A Hom Over A Movement

Let $E : K \to \mathsf{Cat}_{\mathrm{cart}}$, let $x,y$ be objects
of $K$, and choose $u$ in $E[x]$ and $v$ in $E[y]$. A movement
$p : x \to y$ tells us how to compare $u$ and $v$ in a single fibre.
The notation `Hom E p u v` computes

$$
\operatorname{Hom}^d_E(u,v)[p]
  \equiv \operatorname{Hom}_{E[y]}(E[p](u),v).
$$

Taking $p$ to be an identity recovers the ordinary Hom in that fibre.
Keeping $p$ free gives a whole functor on the opposite of
$I=\operatorname{Hom}_K(x,y)$. Indeed, a cell $q \Rightarrow p$
gives a map $E[q](u)\to E[p](u)$. Precomposing by this map
takes a morphism over $p$ to one over $q$. When $E$ is a family
on the opposite base, `HomContra` moves $v$ toward $x$ instead,
and the remaining index is covariant.

The total makes this movement available to the next binder.

$$
\operatorname{Hom}_{\Sigma^+_K E}((x,u),(y,v))
  \equiv \Sigma^-_{I}\operatorname{Hom}^d_E(u,v).
$$

An object of this category is a pair $(p,\alpha)$ with
$\alpha:E[p](u)\to v$. A further family on the total receives
the **pair**. Holding $p$ fixed while varying $\alpha$ can change
the next fibre. Each further Hom uses the same signed rule.

```en
import HigherCategory.DependentHom
namespace Vol0.Ch2.Movement

def act (K : StrictCat 0) (E : Functor K (CatCart 0)) :=
  fun^m (x : K; u : E.map0 x) : E.map0 x => u

theorem over (K : StrictCat 0) (E : Functor K (CatCart 0))
    (x y : Obj K) (p : Hom K x y) (u : Obj (E.map0 x))
    (v : Obj (E.map0 y)) (a : Hom E p u v) :
  act K E x y p u v a = a := rfl

end Vol0.Ch2.Movement
#print axioms Homd.total
```

Here the two scoped binders each contribute a source, a target
and a movement. The enclosing $K,E$ are ordinary parameters.
They can vary along paths. To move along a directed arrow in $K$
the body must check with the corresponding action. An assignment
of objects alone would supply no such operation.

For a lax displayed map $F:D\Rightarrow E$, `Homd.root F` keeps all
five arguments open. After $x,u$, the section `Homd.row F x u`
still acts on a change of $y$. At $y$ its Cartesian observation is a
functor on $D[y]$. At $v$ the remaining functor on $I^{\mathrm{op}}$
sends $p$ to $\operatorname{Hom}_{E[y]}(E[p]u,F[y]v)$.
`Homd.along` retains the comparison before choosing either $v$ or
$p$. Evaluating it at the two identities recovers the original
laxity. The identity root uses a represented section in Core. The
general restriction and these observations are library terms.
One can also weaken the observation into the earlier presheaf
coefficient $Q$. Computing the local Hom needs no such step.

<!-- evidence:CAT-DEPENDENT-HOM -->
<!-- evidence:CAT-SIGMA-HOM -->

> **Formal status — checked.** The earlier cubical evaluation
> `Cubical.homdc_representable_beta` remains available. In the
> displayed construction `Homd.direct` gives the fibre calculation,
> `Homd.total` identifies the signed total, and `Homd.recovered`
> extracts the comparison. `Homd.contraFamily` checks the other
> sign. These results concern the represented construction.

### 2.7.2 A Surface Over One Arrow

There are two ways to raise the dimension. First keep $p$ fixed and
take two arrows $r,s:E[p]u\to v$. A surface from $r$ to $s$ is an
object of

$$
 \operatorname{Hom}_{\operatorname{Hom}_{E[y]}(E[p]u,v)}(r,s).
$$

There is a single base arrow here. In a strict total its base
two-cell is $1_p$. Alternatively let the base change by
$\theta:p\Rightarrow q$ and take $t:E[q]u\to v$. Now the triangle
comparison has source $r$ and target $t\circ E[\theta]_u$. This
change of target is the reason for the opposite in the arrow index.

The same question can be asked over a weak base when $D$ is a lax
diagram into the strict classifier of strict categories. Fix just
$x,y$. Start with the local action of $D$ on $A(x,y)$. To a functor
$h:D(x)\to D(y)$ assign the family
$(u,v)\mapsto D(y)(hu,v)$. Varying $h$ changes the source of the Hom,
so the last family has the opposite action in that variable. Together
these operations give a single map, the root of the displayed
calculation. One can supply $p$ first or fix $u,v$ first. Either
order leaves an action before the last input is supplied.

```en
import HigherCategory.NativeHomd
open NativeHomd

def surfaceAt (A : WeakCat 0) (D : NativeHomd.Family A)
    (x : WObj A) (u : Obj (fibre A D x))
    (y : WObj A) (v : Obj (fibre A D y)) (p : WObj (WHom A x y))
    (r s : Obj (dependent A D x u y v p)) : StrictCat 0 :=
  Hom (dependent A D x u y v p) r s

#check NativeHomd.root
#check NativeHomd.atU
#check NativeHomd.atV
#print axioms NativeHomd.order
```

<!-- evidence:WEAK-BASE-DEPENDENT-HOM -->

> **Formal status — checked.** `WEAK-BASE-DEPENDENT-HOM`.
> `NativeHomd.order` and `NativeHomd.beta` compute both readings.
> `WeakAt.second` and `WeakAt.third` compute the next two restrictions.
> The strict formula for $t\circ E[\theta]_u$ above uses the strict
> family. For a lax diagram the further columns use its actual
> comparisons. The statement keeps the two endpoints and the
> diagram fixed. A further point can be supplied by the next Hom.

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
