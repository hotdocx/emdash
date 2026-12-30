<a id="chapter-11"></a>

# 11. Functors, Transfors, And Functor Categories

Chapter 9 studied transfors as a calculus of cuts. We now make their
categorical organization explicit. Functors are objects of a functor
category, transfors are arrows between those objects, and higher transfors
are obtained by iterating the same hom construction.

This is another spiral rather than a repetition. Ordinary 1-category theory
starts from object functions, hom functions, and pointwise naturality
squares. The native calculus packages all of these as iterable categorical
action. A point component is the identity-boundary case of an off-diagonal
action, and a naturality square is the visible boundary of a computation.

## 11.1 Functors Act At Every Retained Dimension

For ordinary precategories $\mathcal A$ and $\mathcal B$, a functor
$F:\mathcal A\to\mathcal B$ consists of an object function and functions

$$
F_{a,b}:
\operatorname{Hom}_{\mathcal A}(a,b)
\longrightarrow
\operatorname{Hom}_{\mathcal B}(Fa,Fb)
$$

that preserve identities and composition. In the set-valued-hom
specialization, these are ordinary functions between hom sets.

A strict functor in Endash retains more structure. Its action on a pair of
objects is itself a functor

$$
F_{x,y}:
\operatorname{Hom}_{A}(x,y)
\longrightarrow
\operatorname{Hom}_{B}(Fx,Fy).
$$

Evaluating that functor at an arrow $f:x\to y$ gives $F[f]$. Keeping the full
hom functor visible also keeps its action on 2-cells between arrows, and then
on higher cells by iteration.

<!-- evidence:CAT-FUNCTOR-CALCULUS -->

> **Formal status — checked.** `CAT-FUNCTOR-CALCULUS`.
> In the strict fragment `F.map0` acts on objects, `homFun F x y`
> is a whole functor on the Hom and `F.map1 x y f` is its value
> at $f$. The same rule gives its next local action.

For a strict functor, preservation of composition is a conversion,

$$
 F[g]\circ F[f]\equiv F[g\circ f].
$$

The evaluator can combine adjacent images of a neutral functor.
For a concrete functor it can distribute the action over the two inputs.
Writing the equation as a conversion leaves room for both strategies.
[Chapter 28](#chapter-28) returns to the case where the compositor
is a cell with higher structure.

## 11.2 From Natural Transformations To Transfors

For ordinary functors $F,G:\mathcal A\to\mathcal B$, a natural transformation
$\eta:F\Rightarrow G$ is usually presented by arrows

$$
\eta_x:Fx\longrightarrow Gx
$$

such that every $f:x\to y$ satisfies

$$
G[f]\circ\eta_x=\eta_y\circ F[f].
$$

The native transfor retains the common interior of this square. For every
pair $x,y$ it supplies an off-diagonal functor

$$
\eta_{x,y}:
\operatorname{Hom}_{A}(x,y)
\longrightarrow
\operatorname{Hom}_{B}(Fx,Gy).
$$

We write $\eta[f]:Fx\to Gy$ for its value at $f$. The point component is
recovered at the identity:

$$
\eta[\mathrm{id}_x]\rightsquigarrow\eta_x.
$$

<!-- evidence:TRANSF-POINT-OFFDIAGONAL -->

> **Formal status — checked.** `TRANSF-POINT-OFFDIAGONAL`.
> `Transfor.residual` retains the entire functor.
> `Transfor.offDiagonal` computes its value. `Transfor.atIdentity`
> gives the point component.

This presentation does not add exotic data to an ordinary natural
transformation. In the one-dimensional specialization, naturality determines
the off-diagonal value in either familiar way:

$$
\eta[f]
=G[f]\circ\eta_x
=\eta_y\circ F[f].
$$

In the native higher setting, however, retaining $\eta_{x,y}$ as a functor
also retains its action on cells between possible $f$'s. Point components
alone would hide that action and force it to be reconstructed later.

## 11.3 Profiled Naturality And Family Cuts

Take composable arrows

$$
h:w\to x,\qquad f:x\to y,\qquad g:y\to z.
$$

Write $R(f)=\eta_y F[f]$ and $L(f)=G[f]\eta_x$.
The conventional lax reading defines $\eta[f]$ by $R(f)$.
Consequently the precomposition cut computes,

$$
 \eta[f]\,F[h]\equiv\eta[fh].
$$

On the other side we obtain an arrow. Whiskering the comparison
$L(g)\Rightarrow R(g)$ on the right by $F[f]$ gives

$$
 G[g]\,\eta[f]\Longrightarrow \eta[gf].
$$

The alternative expression $L$ also has a computation,
$G[g]\,L(f)\equiv L(gf)$. Naming that expression instead does
not reverse the comparison. For an oplax transformation the
actual comparison points from $R$ to $L$. This is a change of
direction, independent of the choice of which side to name.

The Cartesian profile supports joint application and strict
naturality. For an unknown Cartesian transformation one can
use the naturality **path** on the other leg. Installing two
competing rules that absorb either neighbour of a neutral
transformation would let the answer depend on which neighbour
was reduced first. This is particularly visible at an identity
where interchange brings two composites to the same boundary.

<!-- evidence:TRANSF-STRICT-NATURALITY -->

> **Formal status — checked.** `TRANSF-STRICT-NATURALITY`.
> `OffDiagonal.nativeFusion` and `OffDiagonal.otherFusion`
> compute in their own rows. The observation `OffDiagonal.recover`
> recovers the original directed comparison. In the Cartesian
> setting the strict naturality operation can compute on a
> concrete presentation. The other cut on a free lax transformation
> is deliberately refused.

## 11.4 The Functor Category

When $A,B$ are strict, several categories share the strict functors
$A\to B$ as objects. In the ordinary ordered category `FunCatLax A B`
the arrows are lax transformations. The identity is the identity
transformation and the product is vertical composition. A further
Hom takes two parallel transformations and retains the two functors
at their boundary. Repetition gives modifications and higher cells.

The Cartesian mapping category `FunCatCart A B` allows joint
Cartesian application. The path-natural category `FunCatNatural`
records a naturality path with its two laws. Agreement of the three
object types does not identify the three Homs.

<!-- evidence:CAT-TRANSFOR-CALCULUS -->

> **Formal status — checked.** `CAT-TRANSFOR-CALCULUS`.
> `Transfor.onModification` and `Transfor.nextHom` retain the
> original endpoints when passing from transformations to their
> higher Homs.

In the ordinary set-valued-hom specialization, the same construction gives a
precategory of functors and natural transformations. Equality between natural
transformations is pointwise because the codomain homs are sets. A natural
transformation is a natural isomorphism exactly when each component is an
isomorphism.

The native formulation is intentionally stronger at the interface. It does
not force all higher transfor structure to be proposition-valued merely
because the first components resemble ordinary natural transformations.

## 11.5 Whiskering And Horizontal Composition

Functor composition acts on transfors in two one-sided ways. If
$\eta:F\Rightarrow G$ and $K:B\to C$, post-whiskering gives

$$
K\eta:KF\Rightarrow KG.
$$

If $H:X\to A$, pre-whiskering gives

$$
\eta H:FH\Rightarrow GH.
$$

These are the transfor-level actions of the same postcomposition and
precomposition functors studied in Chapter 9. They are not independent
definitions of naturality.

Now take

$$
\alpha:F\Rightarrow G:A\to B,
\qquad
\beta:H\Rightarrow K:B\to C.
$$

Their horizontal composite can be read at an object $a$ in either of the
ordinary forms

$$
\beta_{Ga}\circ H[\alpha_a],
\qquad
K[\alpha_a]\circ\beta_{Fa}.
$$

Strict naturality of $\beta$ identifies the two. For a general lax $\beta$,
its naturality cell instead compares the second expression to the first.
The native horizontal owner retains one off-diagonal composite and its higher
action. The explicit Cartesian functor-composition interface uses
$\operatorname{Cart}(A,B)$ in its inputs, while ordinary one-sided whiskering
continues to admit lax transformations. These interfaces do not identify the
two routes through an arbitrary lax square.

<!-- evidence:TRANSF-HORIZONTAL-CALCULUS -->

> **Formal status — checked.** `TRANSF-HORIZONTAL-CALCULUS`.
> The two whiskerings are available. The comparison between the
> two orders need not be an identity. `Transfor.compositeCylinder`
> checks the action of a composite at the next level.

## 11.6 Interchange And Controlled Coherence

Vertical and horizontal composition satisfy interchange. Schematically, for
a composable four-cell grid,

$$
(\beta_2\circ\beta_1)\ast(\alpha_2\circ\alpha_1)
=
(\beta_2\ast\alpha_2)\circ(\beta_1\ast\alpha_1).
$$

In an ordinary functor precategory this is an equality of natural
transformations, proved componentwise using associativity and naturality. In
the native calculus, product-composition action retains the comparison.
The representable four-cell equality requires the actual composition and
transformation profiles recorded by the profiled interchange theorem. It is
not an unrestricted equality for arbitrary ambient lax data.

The equality mode matters. Functor composition has associativity and unit
comparisons, and ordinary category theory packages their familiar pentagon
and triangle coherences. Emdash does not install unrestricted reassociation
in both directions as runtime computation. Instead:

- a semantic owner absorbs a neighboring cut when it has a selected normal
  form;
- proof-time comparison is used when two presentations should elaborate
  together but neither should replace the other globally;
- propositional equality records a theorem without changing runtime normal
  forms;
- higher transfors retain coherence data that is not truncated away.

This is the categorical version of controlling associativity. Parentheses may
be suppressed in mathematical prose when the intended composite is
unambiguous, but the formal presentation must still select an owner and an
equality mode.

## 11.7 The Ordinary Functor-Category Theorem

Let $\mathcal A$ be an ordinary precategory and $\mathcal B$ an ordinary
univalent category. Then the functor precategory
$[\mathcal A,\mathcal B]$ is a univalent category. The reason is
pointwise but not merely syntactic:

1. an identity $F=G$ gives a natural isomorphism by identity induction;
2. a natural isomorphism gives pointwise isomorphisms $Fx\cong Gx$;
3. univalence of $\mathcal B$ turns those into pointwise identities;
4. function extensionality assembles equality of object functions;
5. the functor laws and naturality data are propositions at this height, so
   the assembled equality determines the whole functor.

The same analysis shows that identity between ordinary functors agrees with
natural isomorphism.

<!-- evidence:UCAT-FUNCTOR-CATEGORY -->

> **Formal status — checked (`CategoryTheory.YonedaFundamental`).** Evidence
> `UCAT-FUNCTOR-CATEGORY` (@stacks[001C], @cisinski[6.2],
> @mathlib[CategoryTheory.Functor.Category]). `CategoryTheory.FunctorCat1`
> organizes ordinary functors and natural transformations into a `0`-axiom
> 1-category in which `pointwise_iso_of_natTrans_iso` and
> `natTrans_iso_of_pointwise_iso` prove that a natural transformation is
> invertible in $[\mathcal{A}, \mathcal{B}]$ if and only if each component
> $\eta_x : Fx \to Gx$ is an isomorphism in $\mathcal{B}$.

## 11.8 Weak And Lax Maps

The distinction between maps and their transformations is particularly
useful when the source and target have weak composition. Suppose
$A:\mathsf{WeakCat}_i$ and $B:\mathsf{WeakCat}_j$. A lax functor has
an empty and a binary comparison with directions

$$
 1_{Fx}\longrightarrow F(1_x),\qquad
 F(g)F(f)\longrightarrow F(gf).
$$

Their higher comparisons are part of the action. A weak functor
also supplies coherent reversibility of these structural cells.
Neither description forces the unit to be an identity by conversion.

| Category | Objects | Arrows in the ordinary direction |
| --- | --- | --- |
| `LaxMap A B` | Lax maps | Lax transformations |
| `WeakMap A B` | Weak maps | Lax transformations |
| `WCoherent A B` | Weak maps | Transformations with coherently reversible mixed comparisons |

An arrow in the last row can have noninvertible components. Every
entry has its own higher Homs. The first two mapping categories
have level $\max(i,j)$. The last has level $\max(i,j+1)$.
The first two also admit the other choices of direction on
transformations. Changing the direction on a square and changing
the map's structural grade are independent decisions.

When both endpoints are promotions of strict functors, an included
strict-fragment transformation has the original computations. A new
variable between those endpoints is a fresh input to the larger
calculus. Its higher observations can remain unevaluated. Confusing
these two cases would erase data on specialization.

<!-- evidence:WEAK-MAPPING-PROFILES -->

> **Formal status — checked.** `WEAK-MAPPING-PROFILES`.
> `Coherent.maps` and `Coherent.hom` identify the object type
> and the classifier Hom. Examples of the two ordinary rows
> are `ChangingRows.WeakEnds.first` and `ChangingRows.LaxEnds.second`.
> The local coherent comparison is explained in [Chapter 28](#chapter-28).

## 11.9 The Native Functor-Category Boundary

A native analogue cannot be obtained by deleting the word *set* from the
ordinary proof. One must choose the relevant sameness of functors—object
identity, ordinary isomorphism in a mapping category, pointwise native
omega-equivalence, or a higher adjoint equivalence—and then prove that the
comparison respects:

- point components;
- off-diagonal arrow action;
- cells between source arrows;
- vertical and horizontal composition;
- every further retained hom level.

Pointwise object formulas are therefore necessary but insufficient. The
active code has the functor category, the full transfor calculus, and selected
object-path and ordinary-isomorphism lifts. It does not yet combine them into
a general univalence theorem for native functor categories.

> **Formal status — research boundary.** Closure of a chosen
> category-univalence condition under formation of coherent mapping
> categories requires a theorem about the whole action. The
> [space-valued example](#higher-yoneda) proves groupoidality and
> identifies exactly the local univalence hypothesis it still uses.
