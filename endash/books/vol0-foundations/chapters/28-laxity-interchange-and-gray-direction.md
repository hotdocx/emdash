<a id="chapter-28"></a>

# 28. Laxity, Interchange, And The Gray Direction

Functoriality is often printed as an equation:

$$
F(g)\circ F(f)=F(g\circ f).
\tag{28.1}
$$

Equation (28.1) is a conversion in the strict fragment. A transformation
between strict functors can have a noninvertible naturality cell.
A lax functor between weak categories can have a noninvertible
compositor as well. These are two independent choices. We begin
with the first, where the displayed comparison has particularly simple
endpoints. We will then repeat the calculation in a dependent Hom
for the second.

The geometric test is the walking square. Let
$I=\mathsf{WalkingArrow}$ and consider a selected tensor-shaped category
$I\otimes_R I$. Its four vertices and four boundary arrows are derived from
coevaluation. The two routes from the source corner to the opposite corner
need not be equal. A directed **interchanger** compares them. Recovering that
cell from whole laxity, and retaining one further action, is the checked
centre of the chapter.

## 28.1 Whole Laxity Before Components

Let $F,G:A\to B$ be functors and let
$\epsilon:F\Rightarrow G$ be a transformation. The off-diagonal action of
$\epsilon$ does more than assign a component at each object. Given an arrow
$f:X\to Y$, it supplies a cell

$$
\epsilon[f]:F(X)\longrightarrow G(Y)
\tag{28.2}
$$

in the appropriate internal hom. Now compose on the target side with an arrow
$g:Y\to Z$. There are two whole functors, varying in $f$, whose readable
values are

$$
G(g)\circ\epsilon[f]
\qquad\text{and}\qquad
\epsilon[g\circ f].
\tag{28.3}
$$

More explicitly, after $X$, $g$, and the transformation have been fixed, the
two expressions in (28.3) are the object actions of functors

$$
\operatorname{Hom}_A(X,Y)
\longrightarrow
\operatorname{Hom}_B(FX,GZ).
$$

The comparison between them is therefore allowed to vary over the *whole*
hom category. This is the categorical content hidden by the familiar
pointwise naturality equation: the input arrow is still an object of an
internal hom and may itself have higher arrows.

The internal displayed action supplies a whole transformation from the first
functor to the second. Its component is the post/left laxity cell

$$
\lambda^{\mathrm{post}}_{\epsilon,g,f}:
G(g)\circ\epsilon[f]
\Longrightarrow
\epsilon[g\circ f].
\tag{28.4}
$$

There is a target-internalized mirror producing the pre/right comparison.
These are not two unrelated naturality squares. Both are ordinary
specializations of a displayed transformation acting in a dependent hom. The
displayed owner first retains transport in the source and target fibres; the
ordinary surfaces appear only after the relevant families are specialized to
representables.

The pre/right mirror fixes the target side and varies an arrow entering the
source. Its readable comparison has the complementary form

$$
\epsilon[f]\circ F(h)
\Longrightarrow
\epsilon[f\circ h].
$$

Post/left and pre/right are views of one off-diagonal action. Under the
conventional lax default, the pre/right view computes strictly. The post/left
view can remain noninvertible. This explicit asymmetry determines the
orientation of the Gray interchanger.

This order of construction matters. If one wrote only the component (28.4),
the variable $f$ and its higher arrows would already have been capped. By
retaining the whole transformation first, the ordinary hom action may be
applied again. The next level acts on a cell between $f_0$ and $f_1$ and
returns a cell between the corresponding laxity boundaries. Iteration, not a
manually appended coherence record, supplies the higher observation.

Take the identity transformation of a **strict** $F$. In the
resulting two-variable calculation the boundary of the cell is

$$
 \phi^F_{g,f}:F(g)\circ F(f)\Longrightarrow F(g\circ f).
 \tag{28.5}
$$

It computes to the identity. On an arbitrary transformation the
same calculation specializes to the original naturality cell when
we put $f=1$. Setting $g=1$ instead gives the identity on the
off-diagonal action.

<!-- evidence:FUNCTORD-WHOLE-LAXITY -->

> **Formal status — checked.** `Transfor.recover`,
> `Transfor.rightUnit` and `Transfor.compositor` give the three
> computations in `FUNCTORD-WHOLE-LAXITY`. They concern strict
> functor endpoints.

### What A Lax Map Does To A Triangle

Fix $f:x\to y$, $g:y\to z$ and $h:x\to z$ in a weak category
$A$. The possible fillings form a category $A(x,z)(gf,h)$.
A lax map $F:A\to B$ acts on this **entire category**. Denote
the structural compositor of $F$ by $\mu$. The operation is
the composite of the local action and precomposition by $\mu$,

$$
 A(x,z)(gf,h)
 \longrightarrow B(Fx,Fz)(F(gf),Fh)
 \longrightarrow B(Fx,Fz)(Fg\,Ff,Fh).
$$

On a filling $\alpha$ we obtain $F_{x,z}(\alpha)\,\mu_{g,f}$.
Take $h=gf$ and $\alpha=1_{gf}$. Why can we distinguish this
canonical image from the compositor? The local map $F_{x,z}$
has a unit of its own. Starting at $\mu_{g,f}$, insert the left
unit and then whisker the unit of $F_{x,z}$ by $\mu_{g,f}$. The
result is a directed **three-cell** from the compositor to the
canonical image. The gap disappears by computation for an actual
strict promotion. This explains why simply writing the two
expressions as synonyms would lose information.

<!-- evidence:LAX-TRIANGLE-ACTION -->

> **Formal status — checked.** `LAX-TRIANGLE-ACTION`.
> `FillingAction.whole` is a lax map before $\alpha$ is supplied.
> `FillingAction.fromPair` gives the directed comparison and
> `FillingAction.strict` the strict calculation. Its local map
> at any two fillings is again a map. Varying the earlier boundary
> at the same time requires the corresponding dependent action.

## 28.2 Strict Functors And Profiled Transformation Homs

A property of an extracted cell should refer to that existing cell, not
manufacture another witness beside it. For $c:x\to y$, write

$$
\mathsf{IsStrictCell}(c)
  \;\equiv\;
  \sum_{p:x=y}\bigl(c=\operatorname{pathToHom}(p)\bigr).
$$

This is an internal property: it supplies an endpoint path and identifies the
cell with its equality-induced arrow. Applied to the whole compositor
$\Phi^F_{X,g}$, it gives

$$
\mathsf{IsStrictFunctor}(F)
  \;\equiv\;
  \prod_{X,Y,Z,g}\mathsf{IsStrictCell}(\Phi^F_{X,g}).
\tag{28.6}
$$

For a strict map both the endpoint path and the identification
of the cell can be reflexive at the computed compositor. A witness
of (28.6) in the internal language does not change the reduction
law of a free map.

Transformations retain a separate profile interface. The selected internal
hom

$$
\mathsf{GrayHom}_{\mathrm{lax}}(A,B)
\tag{28.7}
$$

has ordinary public functors as objects and classified conventional lax
transformations as its next Hom:

$$
\begin{aligned}
\operatorname{Obj}(\mathsf{GrayHom}_{\mathrm{lax}}(A,B))
  &=\mathsf{Functor}(A,B),\\
\operatorname{Hom}_{\mathsf{GrayHom}_{\mathrm{lax}}(A,B)}(F,G)
  &=\mathsf{LaxTransfor}_{\mathrm{cat}}(F,G).
\end{aligned}
\tag{28.8}
$$

In Endash the ordinary strict-endpoint instance of (28.7) is
`FunCatLax A B`. Every arrow has the conventional right-hand action.
Its structural comparison points from $G(f)\eta_x$ to $\eta_y F(f)$.
The opposite head fixes the other action and reverses the comparison.
A second sign determines the higher profile after restriction. In
particular, exchanging two ordered inputs in an arbitrary abstraction
is inadmissible.

<!-- evidence:GRAY-COMPUTATIONAL-PROFILE -->

> **Formal status — checked.** `GRAY-COMPUTATIONAL-PROFILE`.
> The four head computations are given in
> `HigherCategory.OffDiagonalConventions`. Both named rows can
> be retained whichever one is used for the native action.

### Two Independent Inputs Of Coherent Evaluation

For weak maps $F,G:A\to B$ let $t:F\Rightarrow G$ be coherent.
The two rows still make sense on $A(x,y)$, with target $B(Fx,Gy)$.
The comparison from one row to the other is itself a coherent
transformation on that Hom. Projecting the comparison and applying
it to $f$ gives the ordinary square. Supplying a further pair
$f,g$ restricts at the actual earlier inputs. Varying $t$ instead
asks for the comparison at another transformation pair. The two
problems need different boundaries.

One concise way to form coherent evaluation is by abstraction.
In the following formula $F$ varies in the coherent mapping category.

```en
import HigherCategory.Weakening
import Yoneda.CoherentRestriction

def evaluateAt (A B : WeakCat 0) (x : WObj A) :=
  fun^w (F : WCoherent A B) => WeakMap.apply A B F x

#check Weakening.changes
#check AllMixed.down
#print axioms AllMixed.every
```

Here `fun^w` uses the action in the body. With a fixed map it acts
on the argument. With a fixed argument it evaluates a changing map.
With two independent variables it can transpose a coherent family.
It does not infer an action for an arbitrary function on object
types. When the indexing variable is absent, the coherent family
of constant diagrams supplies weakening, including the action on
a change of the constant.

<!-- evidence:WEAK-MAPPING-PROFILES -->

> **Formal status — checked.** `WEAK-MAPPING-PROFILES`.
> `WLocalComparison` restricts one coherent transformation.
> `AllMixed.down` checks its ordinary projection and `AllMixed.every`
> iterates across a supplied input. The projection
> and the mixed comparisons tell us nothing about invertibility
> of an arbitrary pure component.

## 28.3 One Selected Right Closure

The first tensor interface used here is characterized through one right
closure. The native nerve continuation below adds a separate selected
biclosed interface. For categories $A,B,C$, the right-closure boundary is

$$
\mathsf{GrayHom}_{\mathrm{lax}}(A\otimes_R B,C)
\simeq_{\omega}
\mathsf{GrayHom}_{\mathrm{lax}}
  \bigl(A,\mathsf{GrayHom}_{\mathrm{lax}}(B,C)\bigr).
\tag{28.9}
$$

The tensor head $A\otimes_R B$ is stable and distinct from the Cartesian
product. Curry and uncurry in (28.9) are whole public functors between the
two profile categories, hence strict by default. Their composites are compared
with the appropriate identity functors by whole beta and eta paths, and the
resulting fixed-forward equivalence retains hom action.

Equation (28.9) is an equivalence of profiled mapping *categories*. On the
left, objects are functors out of the selected tensor and arrows are
classified lax transformations. On the right, an outer functor selects, at
each object of $A$, an inner functor $B\to C$; its arrows have the classified lax behaviour of (28.8). Curry and
uncurry transport not only objects but this transformation tower.

The adjective *right* fixes which variable is moved into the internal hom. A
mirror closure would instead expose the opposite orientation and its
corresponding lax or oplax convention. Equation (28.9) by itself establishes
one direction; it does not derive the additional closure used later.

Coevaluation is not another primitive:

$$
\operatorname{coev}_{A,B}:
A\longrightarrow
\mathsf{GrayHom}_{\mathrm{lax}}(B,A\otimes_R B)
\tag{28.10}
$$

is curry applied to the identity functor on $A\otimes_R B$. Dually,
evaluation is uncurry applied to the identity functor of the internal hom.
These two maps give introduction and elimination for the selected tensor
boundary.

The introduction/elimination reading is concrete. Coevaluation builds a
generic tensor point by currying the identity, while evaluation consumes a
profiled inner map by uncurrying the identity. Their whole beta/eta paths are
the computational boundary through which the walking-square observations are
derived. The square is not added beside the closure.

<!-- evidence:GRAY-RIGHT-CLOSURE -->

> **Formal status — checked.** Evidence `GRAY-RIGHT-CLOSURE`. Whole strict curry
> and uncurry package the right-closure equivalence (28.9), with whole beta/eta
> and hom action. Coevaluation and evaluation are derived at identity
> functors. The tensor remains distinct from the Cartesian product and the beta
> comparison is equality evidence, not a competing object-level runtime fold.

There is a complementary combinatorial route to Gray products. In
[Hadzihasanovic](#ref-hadzihasanovic), Gray products are constructed on
directed cell complexes and oriented cubes are studied as shapes in their own
right. That perspective supplies an important model-independent picture of
the square and its higher-dimensional successors. The emdash result has a
different boundary: it begins with one profiled internal hom and selects the
right closure (28.9). It does not construct the tensor combinatorially or
prove agreement with Hadzihasanovic's Gray product.

## 28.4 The Walking Square From Coevaluation

Take $I=\mathsf{WalkingArrow}$, the join-derived directed interval of
Chapter 27, and form

$$
\mathsf{Square}_R:=I\otimes_R I.
\tag{28.11}
$$

Evaluating coevaluation at the two outer endpoints produces two strict inner
functors $I\to\mathsf{Square}_R$. Evaluating those functors at the two inner
endpoints gives four vertices
$v_{00},v_{01},v_{10},v_{11}$. Their arrow actions on the walking generator
give the horizontal edges $a_0,a_1$. The outer generator acts through
coevaluation as one whole transformation between the inner functors; its two
components give the vertical edges $b_0,b_1$:

$$
\begin{array}{ccc}
v_{00}&\xrightarrow{\ a_0\ }&v_{01}\\
{\scriptstyle b_0}\big\downarrow&&\big\downarrow{\scriptstyle b_1}\\
v_{10}&\xrightarrow{\ a_1\ }&v_{11}.
\end{array}
\tag{28.12}
$$

The first index in $v_{ij}$ records the outer endpoint and the second records
the inner endpoint. Thus $a_0$ and $a_1$ are the inner generator evaluated in
the two outer fibres. The arrows $b_0$ and $b_1$ are not obtained by applying
two unrelated maps: they are the two object components of the *same* outer
transformation. This shared owner is precisely what supplies a naturality
comparison between the two boundary routes.

Every displayed object and arrow in (28.12) is therefore an observation of
coevaluation and the existing walking generator. None is postulated as a
standalone tensor constructor. The four vertex normal forms remain pairwise
distinct, and the selected square does not convert to $I\times I$.

The two routes around the boundary are

$$
a_1\circ b_0
\qquad\text{and}\qquad
b_1\circ a_0.
\tag{28.13}
$$

In a Cartesian product these would be forced to commute by the relevant
strict interchange. Here their difference is the feature being measured.

## 28.5 The Oriented Interchanger

Let $\epsilon$ be the whole outer transformation generated by coevaluation,
and let $g$ be the inner walking arrow. The post/left laxity action from
Section 28.1 has readable direction

$$
G(g)\circ\epsilon[-]
\Longrightarrow
\epsilon[g\circ -].
\tag{28.14}
$$

Evaluate this whole transformation at the identity of the outer source
endpoint. Its component is the square's interchanger:

$$
\chi:
a_1\circ b_0
\Longrightarrow
b_1\circ a_0.
\tag{28.15}
$$

The formal source and target are owned by the stable transport functors of the
internal action; (28.13) gives their readable composite presentations under
the selected graph/profile comparisons. The direction (28.15), rather than
the choice of a terminology convention in isolation, is why the internal hom
is named $\mathsf{GrayHom}_{\mathrm{lax}}$.

The cell $\chi$ is not an independently declared filler. The whole
post/left transformation exists first; $\chi$ is its identity component. Nor
does the component end the construction. The transformation's next hom action
is retained as a functor, and evaluating that next owner at its identity
recovers $\chi$. This confirms that the square has not capped the common
action calculus one dimension too early.

The retained action can accept a higher arrow of the input hom and return a
higher cell between interchanger boundaries. In a larger cubical consumer it
is the route by which higher comparison data can be observed. Theorem 28.1
checks this owner and its identity observation. The later native nerve
construction supplies whole cubical levels and their face comparisons under
additional structural interfaces; it is not obtained merely by relabelling
this one observation as a cubical coherence theorem.

Finally, the interchanger is not collapsed to an identity term. Its
post/left provenance also remains distinct from the pre/right mirror. If the
same cell were realized in a path-valued target, symmetry would provide an
inverse as in Chapter 25. Inside the directed square, no such inversion is
assumed.

<!-- evidence:GRAY-WALKING-INTERCHANGER -->

> **Formal status — checked.** **Theorem 28.1 (the walking-square
> interchanger).** Evidence `GRAY-WALKING-INTERCHANGER`. The four vertices and
> two coordinate arrow families are derived from right coevaluation. The
> oriented nonidentity interchanger is the identity component of the existing
> whole post/left laxity transformation, remains distinct from its pre/right
> mirror, and retains one next hom action. No square filler, endpoint rewrite,
> or unification rule is added independently.

## 28.6 What This Does And Does Not Call Gray

The low-dimensional picture agrees with the characteristic reason for using a
Gray rather than Cartesian tensor: currying a strict map produces strict
inner functors while allowing transformation-level laxity, and $I\otimes_R I$
exposes a directed interchanger instead of forcing a commuting square. This is
enough to test the architecture of profiles, closure, and extracted laxity.

Terminology in the literature can exchange *lax* and *oplax* when tensor
variance or diagrammatic composition conventions are reversed. The invariant
statement here is the displayed direction (28.14): postcomposition by the
target action points toward the action on the composite. That typed direction,
not the name alone, is the comparison surface for any later mirror closure or
literature equivalence.

It is not enough to assert a full Crans–Gray monoidal structure. Such a claim
would require at least:

- a model and comparison for the selected closure profiles and orientations;
- the required tensor parameter action and its complete coherence;
- associativity and unit data, with their higher coherences;
- compatibility of curry, uncurry, evaluation, and coevaluation with those
  actions; and
- a comparison with an established combinatorial or globular construction in
  the dimensions being claimed.

The native nerve continuation now supplies the needed second closure and
whole interaction laws as an explicit biclosed core interface. It uses the
selected `Functor_oplax_cat` mapping profile; that profile is not silently
identified with the earlier `GrayHom_lax`. Together with native-arrow eta
and the profiled whole inverse core, it supports whole native/geometric cube
comparisons in arbitrary internal dimension, including zero. The face-indexed
families retain their coordinate order and Cartesian coefficient variation.

<!-- evidence:NATIVE-NERVE-FACE-COMPARISON -->

> **Formal status — checked relative to the selected core interfaces.**
> Evidence `NATIVE-NERVE-FACE-COMPARISON`. The whole semicubical comparison
> has actual encoder/decoder data, both inverse laws and face/index-Hom
> compatibility. The second closure is a declared structural interface, not
> a theorem derived from (28.9). Chapter 29 states the common indexed result
> and its coefficient boundary.

The notation $\otimes_R$ continues to record the chosen order and bracketing.
The installed biclosed interface and nerve comparison do not establish the
full monoidal and model-comparison obligations listed above, tensor symmetry,
or the missing degeneracy extension.

The ordered calculus above uses strict functors and possibly
noninvertible crossings. A weak category also has a structural
comparison between the two orders of moving independent factors.
That comparison is coherently reversible. A general Gray crossing
need not have this property. Neither observation warrants exchanging
two dependent variables or cancelling the naturality cell of an
arbitrary lax transformation.

### Local Action Of The Diagonal

The distinction is visible in a single calculation. Fix a functor
H from A to the lax mapping category from A to B, with A and B
strict. The diagonal D sends x to H[x][x]. For p from x to y,
first move the inner argument of H[x] along p. Then evaluate the
outer change H[p] at y. Both changes are now arrows in B.
At fixed x,y these two assignments on p are functors. Pair them
and use the joint composition of B. This gives a functor on the
**whole Hom**, as checked by `GrayAction.whole`. Its further Hom
is the action in `GrayAction.next`.

When p is followed by q, one must compare D[q] after D[p] with
D[qp]. This asks for a crossing between different arguments of H.
The diagonal's compositor gives that directed cell. Changing p
produces a further comparison whose direction matters for lifting
the diagonal to a slice. `GrayAction.required` gives the requested
direction, and `GrayAction.reverse` constructs it when the original
cylinder is an equivalence. The local functor calculation alone
does not reverse a cell.

To extract the compositor, send the triangle with third edge qp
and identity filling through the incoming slice action. Read the
second component. `Moving.comparison` compares it with the
component of the stored comparison, and `Moving.carryAt` computes
the image of a general filling by following this compositor with
the local image of the filling. On a promoted strict functor the
first step is an identity by `Moving.atStrict`. On the diagonal
`Moving.atGray` retains the crossing.

## 28.7 Which Comparisons Can Be Reversed?

The fourth spiral began by placing equality inside the directed language.
Product paths showed groupoidal closure without a category-head rewrite. The
Circle turned reversible motion into the Integer line. Groupoidification then
freely realized arbitrary directed cells as paths. The Gray square now returns
to a target where the comparison cell is directed and worth keeping.

These movements are not separate foundations. They are different readings of
one iterable calculus:

$$
\begin{array}{c|c}
\text{target or profile}&\text{behaviour of the comparison cell}\\ \hline
\text{arbitrary directed target}&\text{lax, possibly noninvertible}\\
\text{path-valued target}&\text{pseudo, invertible by symmetry}\\
\text{strict property package}&\text{equal to an equality-induced cell}.
\end{array}
\tag{28.16}
$$

The path target, strict property, and arbitrary directed target select
different behaviours of the retained witness. The general post/left transformation cell remains observable. Strictness of
public functors does not make every transformation cell an identity.

The three rows of (28.16) should be read as operations on one owner, not as
three parallel theories. The arbitrary directed cell is primary. A
path-valued target changes its hom into equality and thereby supplies an
inverse. A strict package retains an endpoint path and identifies the same
cell with the arrow induced by that path. A stable classified view supplies
its specified judgmental computation, while raw evidence remains a path.
Neither specialization requires the whole naturality owner or its next
action to be redeclared. For the identity transformation of a public functor,
strictness already follows from the default laws.

This suggests a discipline for extending the higher theory. First locate the
whole internal action before introducing a pointwise coherence name. Second
select the target or property profile that gives the desired invertibility or
strictness. Third derive the geometric consumer—such as the walking square—
from evaluation, coevaluation, and existing generators. Finally check both a
non-collapse boundary and one further hom action. A pointwise cell without its
owner is too easy to postulate; an owner without a concrete consumer is too
easy to misorient.

The mirror Gray closure can follow the same discipline. Its construction
must specify the complementary transformation convention and its whole
action; the current pre/right leg is strict and cannot supply a second
nonidentity cell merely by reversing (28.15). Comparing the two closures will then be a theorem
about their whole curry and evaluation structures. Likewise, a future
associator for the tensor should be derived at the mapping-category level
before its components are named. This keeps higher coherence attached to the
operations that generate it.

The walking square is therefore valuable even though it is small. It tests
all of the architectural seams at once: strict functors versus lax transfors,
profiled homs versus duplicated hierarchies, closure versus an opaque tensor,
whole transformations versus square axioms, and directed cells versus paths.
Passing that test does not finish Gray theory, but it gives the unfinished
theory a computational spine.

## 28.8 From Ordered Actions To Library Models

The next examples have different sources of structure. The bicategory
models use explicit low-dimensional operations. The ordered and
Cartesian mapping categories supply operations of the strict kernel.
The native weak calculus has its own mapping categories and
structural comparisons. A proof for one interpretation transfers
only along a specified comparison.

1. **`FunCatLax` ($[A, B]_{\mathrm{lax}}$) versus `LaxFunctor2` and `LaxFunctorBicat`.**
   The surface aliases `FunCatLax A B` (`GrayHom A B`, backward-compatible with
   `FunctorLax A B`), `FunCatOplax A B` (`GrayHomOplax A B`), and `FunCatCart A B`
   name the functor $\omega$-categories $[A, B]_m$: their objects are **strict**
   $\omega$-functors, while their 1-cells are lax, oplax, or strict
   $\omega$-transformations. By contrast, `HigherCategory.LaxFunctor2`,
   `HigherCategory.NormalLaxFunctor2`, `HigherCategory.OplaxFunctor2`,
   `HigherCategory.PseudoFunctor2`, and the weak-to-weak bicategorical counterparts
   `HigherCategory.LaxFunctorBicat` and `HigherCategory.PseudoFunctorBicat` classify
   genuinely **non-strict functors** carrying a directed or invertible compositor
   $\mu^F_{g, f} : F(g) \circ F(f) \Rightarrow F(g \circ f)$ and unitor
   $\eta^F_x : \mathrm{id}_{F(x)} \Rightarrow F(\mathrm{id}_x)$.
2. **Arbitrary `k`-stage `;` Gray currying, two-sided biclosed Crans–Gray `compGray` + `flipGray` + `precompGray`, and synthetic 3D Gray cubes.**
   In Kernel `v2.4.0`, multi-stage functorial abstraction
   `fun^f (x₁ : A₁; …; x_k : A_k) : D => e` into `FunCatLax` (`grayFunOplax` into
   `FunCatOplax`, and `grayFunRight` into the hereditary Crans–Gray right internal Hom
   `FunCatGrayOplax`) lowers to generalized `lam-gray-fun`, evaluating both left-associated
   `(((H.map0 x₁).map0 x₂) … .map0 x_k)` and right-associated
   `(K.map0 x₁).map0 ((H.map0 x₂).map0 x₃)` across ordered Gray stages at all
   $\omega$-dimensions while statically rejecting stage transpositions with
   `STAGE_EXCHANGE_FORBIDDEN` and same-stage lax diagonals with `LAX_DIAGONAL_FORBIDDEN`.
   Equipping the kernel with **two-sided Crans–Gray biclosed transpose**
   `flipGray X Y Z : Functor X (FunCatLax Y Z) -> Functor Y (FunCatGrayOplax X Z)`
   (inverse `unflipGray X Y Z` with `rfl` round-trips, `HigherCategory.nativeFlipGray_equiv`),
   curried postcomposition `compGray A B D`, and **curried Gray precomposition**
   `precompGray A B D : Functor (FunCatLax A B) (FunCatGrayOplax (FunCatLax B D) (FunCatLax A D))`,
   two genuinely non-strict lax transformations $(\beta, \alpha)$ produce distinct horizontal
   composites (`HigherCategory.laxOverLaxHorizPath1_ne_Path2`,
   `HigherCategory.precompGrayHoriz_lhs_ne_rhs`) connected by opposite-polarity emergent
   Gray interchanger modifications `HigherCategory.laxOverLaxChi` (in `FunCatLax`) and
   `HigherCategory.precompGrayChi` (in `FunCatGrayOplax`) extracted from `.laxity`. In
   `HigherCategory.CransGrayTensorCubes`, `HigherCategory.cubicalGrayMap2_equiv_curried`
   and `HigherCategory.cubicalGrayMap3_equiv_curried` match 2- and 3-variable cubical
   Gray maps (including the 3D Zamolodchikov hexagon law) to curried `FunCatLax` towers,
   and `HigherCategory.syntheticGray3Cube` constructs a concrete 3-stage Gray cube
   $\mathbf{I}^{\otimes 3}$ whose two hexagonal 2-cell composites are distinct
   (`HigherCategory.gray3HexPath1_ne_HexPath2`) yet connected by a directed 3-cell
   filler (`HigherCategory.gray3HexFiller3`).
3. **Two-sided Ara–Guetta lax arrow, Gray $n$-cube, and lax comma $\omega$-categories.**
   In `HigherCategory.GrayCommaAndSlices` and `HigherCategory.BiclosedGrayAndComplicialBicat`,
   `HigherCategory.LaxArrowCat` ($[\mathbf{I}, C]_{\mathrm{lax}}$) and
   `HigherCategory.OplaxArrowCat` receive both 1-line Crans–Gray covariant postcomposition
   `HigherCategory.arLaxGrayMap` (`compGray WalkingArrow C D`) and contravariant domain
   reindexing `HigherCategory.reindexGrayDomain` (`precompGray J K C`), iterate recursively into
   all-$n$ Gray $n$-cube $\omega$-categories `HigherCategory.GrayCubeOmegaCat` satisfying
   cubical face-degeneracy cancellation across all $n, i : \mathsf{Nat}$
   (`HigherCategory.cubeFaceEval_degen_cancel`), and extend to Ara–Guetta lax comma and
   lax coslice squares separating non-commuting 2-cell triangles from empty strict coslices
   (`HigherCategory.walking2Cell_strictCoslice_botToTop_empty`).
4. **Internalized slice action, Bénabou monads, $(a \circ -)$ self-representation, `IsProp` adjoint equivalences, and global `YonedaStrict2Cat` biequivalence.**
   At the functor level (`HigherCategory.LaxFunctor`, `HigherCategory.MonadLaxBridge`),
   `HigherCategory.normalLax_equiv_internalizedSliceAction` proves
   `NormalLaxFunctor2 A B ≃ InternalizedSliceLaxAction2 A B`, while Bénabou's Monad Theorem
   `HigherCategory.benabou_laxFunctor_terminal_equiv_monad` establishes
   `LaxFunctor2 Terminal2Cat C ≃ MonadIn2Cat C` (separated from normal lax functors by
   `HigherCategory.optionTerminalLax_not_normal`). The index for each
   cell of the terminal two-category is the object of the strict
   terminal category. Its judgmental uniqueness lets evaluation at
   the point keep the dependent component unchanged. Ordinary Unit
   in the computational calculus instead has a contraction by
   path induction. At the category level
   (`HigherCategory.SkewCategory`, `HigherCategory.Bicategory`,
   `HigherCategory.SpanBicategory`, `HigherCategory.BicategoryCoherenceCore`),
   postcomposition $a \mapsto (a \circ -)$ defines the Cayley–Yoneda self-representation
   $R_w = \mathrm{Hom}_B(w, -) : B \leadsto \mathsf{Cat}_1$
   (`HigherCategory.cayleyYonedaSelfRep`, `HigherCategory.cayleyYonedaPseudoSelfRep`)
   extracting $\alpha_{a, b, c}$ and $\lambda_c$ by `rfl`
   (`HigherCategory.skewCat_strictAssoc_equiv_selfRep_strictComp`), while directed
   `HigherCategory.NatDoublingSkewCat` refutes `IsBicat -> Empty`
   (`HigherCategory.natDoublingSkew_not_bicat`). Finally, `HigherCategory.BicategoryCoherenceCore`
   formalizes general non-icon `HigherCategory.LaxTransfBicat` /
   `HigherCategory.PseudoTransfBicat` and `HigherCategory.ModifBicat`, proves that internal
   bicategorical adjoint equivalences form a mere proposition
   (`HigherCategory.adjEquivCounit_isProp`, `HigherCategory.isAdjEquivBicat_isProp`,
   separated from incoherent raw equivalences by `HigherCategory.boolXor_rawEquiv_not_isProp`),
   packages coherent precomposition-pseudonatural representations into the strict 2-category
   `HigherCategory.YonedaStrict2Cat` (`HigherCategory.yonedaStrict2Cat_assoc1_onAction_rfl`,
   `HigherCategory.yonedaStrict2Cat_unit_onAction_rfl`), and constructs the **Global
   Bicategorical Strictification / Biequivalence** `HigherCategory.yonedaGlobalBiequiv`
   instantiated on `HigherCategory.SmallSpanBicat` (`HigherCategory.smallSpanGlobalBiequiv`
   versus `HigherCategory.smallSpanBool_id_comp_id_ne_id`).
5. **Kernel `v2.5.0` `DispSigma` Lax/Gray Grothendieck totalization and `CaTT` `WType` globular weak $(\infty, \omega)$ pasting schemes with genuine weak unitors (`HigherCategory.SyntheticDisplayedAndChevalleyFibrations`, `HigherCategory.CaTTGlobularWeakOmega`).**
   Kernel `v2.5.0` generalizes polarized Grothendieck totalization from `Cat_cart` to
   Gray-enriched families $E : \mathrm{CoAt2}(K) \to \mathsf{Cat}_{\mathrm{lax}}(u)$ via
   `DispSigma K E` and `DispSigmaContra K H` (`0` new `Value` tags, keeping
   `isStrict = false` to preserve `NC-1`), so projection and Cartesian/opCartesian
   transport compute by `rfl` (`HigherCategory.dispSigma_fst_transport_rfl`) while
   2-cell whiskering $(\theta_B, \theta_F) \triangleleft (p, \alpha)$ extracts forward
   family laxity $E[\theta_B].\mathrm{laxity}(\alpha)$ without collapsing non-commuting
   Gray squares (`HigherCategory.dispSigma_whisker_strict_collapse_empty`). Beyond
   strict-unit Gray categories, `HigherCategory.CaTTGlobularWeakOmega` internalizes
   Dean–Finster–Markakis–Reutter–Vicary inductive dyadic Batanin pasting trees
   (`HigherCategory.BataninTree`, `HigherCategory.compileBataninTree`,
   `HigherCategory.isPsContext`) and unbounded `WType` Finster–Mimram `CaTT` coherence
   terms (`HigherCategory.CattTerm`), paired with browser-pure LCF `by cas_pasting`
   synthesis of binary composition, associators, Mac Lane pentagon
   (`HigherCategory.cattPentagon3SynthCert`), middle-four interchange
   (`HigherCategory.cattInterchange3SynthCert`), and **genuine Simpson weak unitors**
   $\mathrm{id}_1 \circ \mathrm{id}_1 \Rightarrow_1 \mathrm{id}_1$
   (`HigherCategory.cattWeakUnit1SynthCert`, `HigherCategory.cattWeakUnitSelf2SynthCert`,
   `HigherCategory.cattEckmannHiltonWeakUnit3SynthCert`), proving syntactic weak-unit
   non-collapse (`HigherCategory.catt_weakUnit_free_noncollapse`) alongside sound
   realization into `StrictCat 0` (`HigherCategory.realizeStrictCat_weakUnit1_sound`)
   and `CatLax 1` (`HigherCategory.realizeCatLax1_hcomp2_gray_order_noncollapse`).
6. **Kernel `v2.6.0` native `CommaCat` universal squares, `cattTermEq_sound` syntactic completeness, all-dimensional `BataninTree` pasting contractibility, and fundamental weak $\omega$-groupoid models $\Pi_\omega(X)$ (`HigherCategory.NativeCommaAndChevalleyAdjunctions`, `HigherCategory.CaTTSemanticModelsAndPiOmega`).**
   Kernel `v2.6.0` internalizes native comma $\omega$-categories `CommaCat F G`,
   `OplaxCommaCat F G`, and `CartCommaCat F G` (`0` new `Value` tags), from whose
   `commaArrow` functor the emergent universal comma transformation
   `HigherCategory.commaSquareTransf` extracts `.atObj` and `.laxity` judgmentally
   by `rfl` (`HigherCategory.commaUniversalEquiv`). On the globular weak
   $(\infty, \omega)$ side, `HigherCategory.CaTTSemanticModelsAndPiOmega` proves
   Polish-prefix `WType` decoder inversion and syntactic completeness
   `HigherCategory.cattTermEq_sound`, proves all-dimensional cellular pasting
   contractibility `HigherCategory.piOmegaPasting_isContr` across every
   `T : BataninTree` and every dimension $d \in \mathbb{N}$ via the Lumsdaine /
   Van den Berg–Garner suspension shift $X \mapsto (x_0 =_X x_1)$, and interprets
   all Simpson weak unitors, associators, Mac Lane pentagon 3-cells, and
   2-loop Eckmann–Hilton commutativity inside $\Pi_\omega(X)$ for arbitrary HoTT
   spaces—proving `HigherCategory.piOmegaCircle_loop_ne_id1` on $\Pi_\omega(S^1)$
   and non-abelian 1-loop composition
   `HigherCategory.piOmegaFigureEight_loops_not_comm` alongside 2-loop
   commutativity `HigherCategory.piOmegaFigureEight_eckmannHilton2` on
   $\Pi_\omega(S^1 \vee S^1)$!
7. **Ordered action, skew composition and comparison witnesses.**
   `StrictCat` supports joint composition. `GrayCat` retains a
   directed crossing. `HigherCategory.diagGrayLax_compositor_assoc`
   checks the diagonal's associativity using the ordered action.
   A single coordinate restriction gives a whole local Hom functor.
   It does not reverse a directed crossing.

   In `HigherCategory.HomdSlicesAndSkewSharpness`, whole and relative
   dependent Hom keep the preceding movement available. The two
   signed totals give the strict slice constructions. A general
   ambient must supply the corresponding lifts and comparisons.
   The five skew laws remain separate. In the Boolean example the
   left Cayley action has the stated pointwise composition and unit
   properties while the right unitor has no inverse at one object
   (`HigherCategory.boolRightProj_unilateralCayley_fails_rightIso`).

   `HigherCategory.SpanPseudoCat` is a library model with span
   Homs. Its unitors and associator use equivalence witnesses.
   `HigherCategory.spanMap` has target `CatNatural 1`. For a
   composable pair of spans, `HigherCategory.spanTargetPair` gives
   a recursive witness on the comparison of whole functors. The
   unit cancels at each component. `HigherCategory.spanTargetUnit`
   takes explicit paths of transformations for the two composites. The
   computation on the carrier of a composite of two identities
   retains the middle point and equality. `Ambient.paths` gives a
   second example with path composition by identity elimination.
   `HigherCategory.evalCatt1InWeakPath_subst` checks the effect of
   substitution on the independent globular interpretation.

<!-- evidence:GRAY-CURRYING-AND-CAYLEY-YONEDA-SELF-REP -->

```en
import HigherCategory.MonadLaxBridge
import HigherCategory.CransGrayTensorCubes
import HigherCategory.GrayCommaAndSlices
import HigherCategory.BicategoryCoherenceCore
import HigherCategory.BiclosedGrayAndComplicialBicat

namespace Vol0.Ch28.NonStrictHierarchy

open HigherCategory

def stagedGray3Cube :
    Functor WalkingArrow (FunCatLax WalkingArrow (FunCatLax WalkingArrow (CatCart 0))) :=
  syntheticGray3Cube

def biclosedFlipGrayEquiv (X Y Z : StrictCat 0) :
    Functor X (FunCatLax Y Z) ≃ᵢ Functor Y (FunCatGrayOplax X Z) :=
  nativeFlipGray_equiv X Y Z

def araGuettaLaxArrowGrayMap (C D : StrictCat 0) :
    Functor (FunCatLax C D) (FunCatLax (LaxArrowCat C) (LaxArrowCat D)) :=
  arLaxGrayMap C D

def araGuettaDomainReindex (J K C : StrictCat 0) :
    Functor (FunCatLax J K) (FunCatGrayOplax (FunCatLax K C) (FunCatLax J C)) :=
  reindexGrayDomain J K C

theorem cayleyYoneda_extracts_assoc_rfl
    (B : SkewCat) (w x y z : skObj B)
    (a : skHom1 B y z) (b : skHom1 B x y) (c : skHom1 B w x) :
    (lskCompositor B (cayleyYonedaSelfRep B w).fst x y z a b).fst c =
      skAssoc B w x y z a b c :=
  rfl

def benabou_monad_bridge (C : Strict2Cat) :
    LaxFunctor2 Terminal2Cat C ≃ᵢ MonadIn2Cat C :=
  benabou_laxFunctor_terminal_equiv_monad C

theorem bicat_adjEquiv_prop
    (B : Bicat) (hUnivHom : IsLocallyUnivalentBicat B)
    (x y : skObj B.fst) (f : skHom1 B.fst x y) :
    IsProp (IsAdjEquivBicat B x y f) :=
  isAdjEquivBicat_isProp B hUnivHom x y f

def smallSpan_global_strictification :
    BiequivBicat SmallSpanBicat (strict2CatToBicat (YonedaCoherentStrict2Cat SmallSpanBicat)) :=
  smallSpanGlobalBiequiv

theorem smallSpanBool_unit_non_strict :
    skComp1 SmallSpanSkewCat BoolSmallSet BoolSmallSet BoolSmallSet
      (skId1 SmallSpanSkewCat BoolSmallSet)
      (skId1 SmallSpanSkewCat BoolSmallSet) =
    skId1 SmallSpanSkewCat BoolSmallSet -> Empty :=
  smallSpanBool_id_comp_id_ne_id

end Vol0.Ch28.NonStrictHierarchy
```

The result is deliberately asymmetric. Groupoidal realization explains how
directed coherence may become invertible; the Gray direction explains why it
should not have been erased beforehand.

The classifier accepts `CatLax 0 : GrayCat 1`. The crossing
between the two constant functors can have `WalkingArrow.seg` as
its component, so a chosen inverse cannot be inferred. The functor
category `FunCatLax WalkingArrow WalkingArrow` itself is strict.

Given a target with the specified pasting operations, `WeakFunCat`
packages types of coherent transformations and operations on their
underlying data. For a strict target, `CoherentWeakFunCat`
also proves closure of the coherent subtype. In particular,
`vcompWeakLaxTransf_compPrism` supplies the six-step prism for composition.
Universe polymorphism lets the target be `GrpdCat 0` at level one. [Chapter 29](#chapter-29) now uses the
same retained action recursively: a dependent arrow between dependent arrows
becomes a simplex with another dimension. [Chapter 30](#chapter-30) returns to
universal structure and keeps the same higher action through products,
pullback base change, and dependent products. The appendices then give the
ledger of exact notation, evidence, provenance, computation, and remaining
research boundaries of the volume.
