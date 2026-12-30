<a id="chapter-9"></a>

# 9. Transfors And The Calculus Of Cuts

Composition is indispensable, but a syntax made only of nested composites
quickly forgets why a particular reassociation matters. Functorial type theory
therefore gives important cuts a name and a computational owner. A functor
acts on an arrow; postcomposition and precomposition act on represented homs;
a transfor acts off the diagonal; and a universal construction eliminates a
map through the object it represents. Each operation controls its own
reassociation.

This point of view is inspired by the categorical proof theory of
[Došen's *Cut Elimination in Categories*](#ref-dosen-cut-elimination).
We use that work only as a conceptual reference. The presentation below is
newly written for emdash, whose iterated homs and directed families require a
different formal architecture.

The gain is not merely prettier notation. A selected cut can compute while
retaining the functor or transfor that acts on the next hom. An unrestricted
associativity rewrite would erase that information, create competing normal
forms, or loop by repeatedly changing brackets. Controlled cut elimination
instead answers three questions at once: what is being eliminated, where its
normal form lives, and which higher action survives.

## 9.1 Four Levels Of Cuts

We shall use four levels throughout the rest of the book.

1. An **arrow cut** composes one chosen arrow on the left or right. Its
   owners are the lower-star postcomposition and upper-star precomposition
   actions.
2. A **family cut** composes next to an arrow that varies naturally. Its
   owner is the off-diagonal action of a transfor.
3. A **structural cut** eliminates data introduced by a product, dependent
   total, curry, or related type former. Its owner is the corresponding
   projection or eliminator.
4. A **universal cut** factors through a chosen representing object. Its
   owner is an adjunction, representability comparison, or another explicit
   universal-property interface.

These levels are not four unrelated collections of rewrite rules. They form a
progression. Arrow cuts explain local composition; family cuts explain
naturality; structural cuts explain computation for categorical type formers;
and universal cuts explain why constructions such as adjoints, Yoneda maps,
and weighted limits compute.

We also keep four equality modes distinct. Judgmental NbE evaluation selects a
semantic normal form. Elaboration-time unification solves implicit arguments
and typeclass instances in `.en` while emitting explicit Core terms. A
propositional equality is an internal witness in `Eq(A, x, y)`. A mathematical
equality in free-form theory states the intended theorem while naming the
interface still needed to check it. The symbol $\rightsquigarrow$ below is
reserved for an actual selected runtime reduction; an ordinary equality sign
does not silently make that claim.

In the terminology of
[Appendix G.4](#appendix-formal-presentation-g4), each named cut is an
elimination followed by a computation rule. Its formation and introduction
data determine which composite is well typed; its full functor or transfor
owner supplies higher action; and any eta or uniqueness principle is stated
separately. This is why a pointwise naturality equation cannot replace
`tapp1_func`, and why a universal comparison needs both beta and eta rather
than one attractive factorization formula.

## 9.2 Arrow Cuts

Composition is written $g\circ f$: first $f$, then $g$. The two star actions
record which side of a represented hom is moving.

If $g:w\to x$ and $u:x\to y$, then

$$
u_*(g):=u\circ g:w\to y
$$

is **postcomposition** by $u$. If $u:x\to y$ and $h:y\to z$, then

$$
u^*(h):=h\circ u:x\to z
$$

is **precomposition** by $u$. Lower star is covariant in the moving target;
upper star is contravariant in the moving source. They are different
operations, not typographic variants.

The implemented forms are slightly more general. For $K:A\to B$ and
$p:x\to y$ in $A$, postcomposition uses $K[p]$ on a hom ending at $Kx$,
while precomposition uses $K[p]$ on a hom beginning at $Ky$. Retaining $K$
is what lets the action iterate on higher cells.

### 9.2.1 Example 1: Postcomposition Accumulates

Let

$$
g:w\to x,\qquad u:x\to y,\qquad v:y\to z.
$$

Two consecutive lower-star cuts reduce to one:

$$
v_*(u_*(g))\rightsquigarrow(v\circ u)_*(g).
$$

Both sides are arrows $w\to z$. The selected normal form retains a single
postcomposition action whose moving arrow is $v\circ u$; it does not expand
to a raw threefold composite. The generic owner is
`hom_postcomp_fapp0`, and the displayed equality mode is runtime reduction.
Before capping at $g$, `hom_postcomp_func` remains a functor between
hom-categories, so its action on 2-cells between possible values of $g$ is
still available.

For a strict functor $K$, preservation of composition likewise identifies
consecutive action by $K[p]$ and $K[q]$ with action by $K[q\circ p]$.
The whole represented-hom owners retain this computation before the final
arrow argument is supplied; no extra strict-functor wrapper is required.

### 9.2.2 Example 2: Precomposition Reverses The Action Order

Let

$$
u:w\to x,\qquad v:x\to y,\qquad h:y\to z.
$$

The corresponding upper-star reduction is

$$
u^*(v^*(h))\rightsquigarrow(v\circ u)^*(h).
$$

Both sides are arrows $w\to z$. The selected normal form is one
precomposition action along $v\circ u$. The generic owner is
`hom_precomp_along_fapp0`, and this is again runtime reduction. Its uncapped
form `hom_precomp_along_func` remains a functor on the represented hom, with
the next hom-action intact.

The order is worth reading twice. Starting with $h$, we first precompose by
$v$ and then by $u$, but the accumulated base arrow is $v\circ u$. Thus

$$
u^*\circ v^*=(v\circ u)^*.
$$

That reversal is contravariance, not a special exception to associativity.

<!-- evidence:CAT-HOM-CUTS -->

> **Formal status — checked.** Evidence `CAT-HOM-CUTS`. The full and capped
> lower-star and upper-star actions have identity, consecutive-action, and
> adjacent raw-cut computations under the strict public functor contract.
> Ordinary-composition readings remain
> proof-time comparisons where selecting a second runtime normal form would
> be harmful.

### 9.2.3 Associativity And The Normal Form

In a free Hom of a strict category the evaluator reads a composite
as a typed sequence of arrows. Concatenating three sequences yields
the same sequence in either bracketing. No global search for the next
associativity rewrite is needed. The other strict presentations use
their own operations, for example the two projections of a product.
A weak composite, by contrast, carries its brackets. Changing them
uses an associator whose source and target are part of its type.

## 9.3 Family Cuts

Let $F,G:A\to B$ and let $\eta:F\Rightarrow G$. A point component
$\eta_x:Fx\to Gx$ is only the diagonal of a more useful operation. For every
$x,y:A$ there is an off-diagonal functor

$$
\eta_{x,y}:\operatorname{Hom}_A(x,y)\longrightarrow
           \operatorname{Hom}_B(Fx,Gy).
$$

For $f:x\to y$, write its value as $\eta[f]:Fx\to Gy$. Setting
$f=\mathrm{id}_x$ recovers $\eta_x$; retaining the whole functor retains its
action on 2-cells between arrows $f$.

<!-- evidence:TRANSF-POINT-OFFDIAGONAL -->

> **Formal status — checked.** `TRANSF-POINT-OFFDIAGONAL`.
> `Transfor.residual` gives the action before the arrow is chosen.
> `Transfor.atIdentity` gives its component.

### 9.3.1 Two Naturality Cuts

Let $h:w\to x$, $f:x\to y$, $g:y\to z$. Begin with a lax
transformation between strict functors. Endash takes the right-hand
row $\eta[f]\equiv\eta_y\circ F[f]$. Thus

$$
 \eta[f]\circ F[h] \equiv \eta[f\circ h].
$$

For the other neighbour take the naturality comparison at $g$ and
whisker it on the right by $F[f]$. This gives

$$
 G[g]\circ\eta[f]\ \Longrightarrow\ \eta[g\circ f].
$$

Putting $f=1$ recovers naturality at $g$. Putting $g=1$ instead
gives the identity on the chosen action. To see both operations
on the whole Hom, leave $f$ free and then vary it along a surface.
At no stage is a reverse to the directed comparison required.

For a Cartesian transformation there is also a path expressing the
other naturality law. A concrete presentation may compute that path
to reflexivity. A free variable retains its specified naturality
evidence. Keeping a single orientation for the cut prevents a neutral
transformation from absorbing two adjacent factors in competing ways.

<!-- evidence:TRANSF-STRICT-NATURALITY -->

> **Formal status — checked.** `TRANSF-STRICT-NATURALITY`.
> The two substitutions are `Transfor.recover` and
> `Transfor.rightUnit`. The Cartesian and path-natural profiles
> have different conditions on the joint action. See
> [Chapter 11](#chapter-11) for the distinction.

## 9.4 Structural Cuts

A structural cut applies an eliminator to data whose introduction form is
known. Product projections are the simplest case, but they already reveal an
important distinction between the general categorical theory and the
currently checked category-of-categories instance.

### 9.4.1 Example 4: The Product/Projection Benchmark In A General Category

Let $K$ be a category equipped with chosen binary products. Take objects

$$
A_0,A_1,B_0,B_1,C:\operatorname{Obj}(K)
$$

and arrows

$$
h:A_0\to A_1,\qquad
k:B_0\to B_1,\qquad
g:A_1\to C.
$$

Write $h\times k:A_0\times B_0\to A_1\times B_1$ for the induced product
arrow, and distinguish the two projections by

$$
\pi_1^1:A_1\times B_1\to A_1,
\qquad
\pi_1^0:A_0\times B_0\to A_0.
$$

Upper-star precomposition in $K$ gives

$$
(\pi_1^1)^*(g):A_1\times B_1\to C.
$$

The Došen-style product cut is the equation

$$
(\pi_1^1)^*(g)\circ(h\times k)
=
(\pi_1^0)^*(g\circ h),
$$

with both sides in $\operatorname{Hom}_K(A_0\times B_0,C)$. Its intended
computational orientation is left to right. The calculation combines two
controlled steps:

$$
\pi_1^1\circ(h\times k)=h\circ\pi_1^0
$$

by product projection, followed by upper-star accumulation. The arrow $k$
disappears because the first projection observes only the first component.

The source is a composite out of $A_0\times B_0$ and the target is a single
upper-star cut with the same source and codomain. The selected normal form is
$(\pi_1^0)^*(g\circ h)$. The active chosen-product interface now supplies the
required whole product functor, whole projections, stable antecedential
projection operations, and a derived product map. Its direct Došen naturality,
beta, distribution, and eta rules retain higher action rather than stopping at
the displayed 1-arrow equation.

The generic action $P[h,k]$ is proof-time comparable with the triangular map
formed from the two antecedential projections. Thus the readable equation
above is supported by one selected product calculus, while runtime keeps its
owner-aligned smaller cuts visible.

<!-- evidence:TRIANGULAR-BINARY-PRODUCTS -->

> **Formal status — checked.** Evidence `TRIANGULAR-BINARY-PRODUCTS`. For a
> supplied `BinaryProducts(K,P)` structure, the whole product, projection, and
> pairing owners compute the general beta/distribution/eta calculus and retain
> higher action. Existence of such a structure is selected data; no claim is
> made that every category has binary products.

### 9.4.2 The Checked Cat-Specialized Legs

Set $K=\mathsf{Cat}$. Then $A_i,B_i,C$ are categories and $h,k,g$ are
functors. The active product-valued-functor representation exposes projection
by a Sigma observation. Its checked structural reduction is

$$
\mathsf{fst}(h\times k)\rightsquigarrow h\circ\pi_1^0.
$$

The checked, owner-aligned upper-star cut is

$$
(\pi_1^0)^*(h^*(g))
\rightsquigarrow
(h\circ\pi_1^0)^*(g),
$$

and $h^*(g)$ is proof-time comparable with the readable composite
$g\circ h$. Both owner-aligned sides retain the upper-star precomposition
head and therefore its higher action on transfors between possible functors
$g$.

The literal $\mathsf{Cat}$ instance of the general equation is not currently
one runtime reduction. A focused typed audit found both sides well formed,
checked the two owner-aligned legs, and found that neither runtime conversion
nor typed reflexivity joins the raw composite
$\pi_1^1\circ(h\times k)$ directly to the selected observation
$\mathsf{fst}(h\times k)$. Packaging that narrow projection/composition
comparison would suffice. Installing a broad product eta rewrite would be a
much stronger and unsafe response.

<!-- evidence:CUT-PRODUCT-PROJECTION -->

> **Formal status — checked (`Cat.Adjunction`, `CategoryTheory.IdempotentsWeightedEnds`).**
> Evidence `CUT-PRODUCT-PROJECTION` (@stacks[001B], @mathlib[CategoryTheory.Products.Basic]).
> Alongside the owner-aligned Došen projection and upper-star precomposition
> reductions, `CategoryTheory.cut_product_projection_fst_eq` packages the literal
> raw functor-composite equality $(G \circ \pi_1) \circ (H \times K) = (G \circ H) \circ \pi_1'$
> with `0` axioms without installing an unsafe global product-$\eta$ rewrite.

### 9.4.3 Example 5: Product Beta Is Elimination After Introduction

In a category $K$ with selected `BinaryProducts(K,P)`, arrows $p:X\to A$ and
$q:X\to B$ have a pairing
$\langle p,q\rangle:X\to A\times B$. The characteristic structural cuts are

$$
\pi_1\circ\langle p,q\rangle=p,
\qquad
\pi_2\circ\langle p,q\rangle=q.
$$

The source and target of the first equation lie in
$\operatorname{Hom}_K(X,A)$, and those of the second lie in
$\operatorname{Hom}_K(X,B)$. Their selected normal forms are $p$ and $q$.
More generally, postcomposing either projection with $h$ gives the checked
triangular beta rules from (30.7), and pairing distributes through
precomposition. The whole pairing functor retains arrows between possible
legs.

<!-- evidence:TRIANGULAR-BINARY-PRODUCTS -->

> **Formal status — checked.** Evidence `TRIANGULAR-BINARY-PRODUCTS`. The
> general selected product interface computes projection after pairing,
> pairing distribution, and eta. Chapter 30 develops this whole interface and
> its terminal and indexed continuations.

The active category-of-categories specialization is nevertheless concrete.
For arrows $p:a\to a'$ in $A$ and $q:b\to b'$ in $B$, the pair $(p,q)$ is an
arrow $(a,b)\to(a',b')$ in the product category. The projection functors
compute:

$$
\pi_1[p,q]\rightsquigarrow p,
\qquad
\pi_2[p,q]\rightsquigarrow q.
$$

Here the selected normal forms are the component arrows themselves. The
specialized owners are the capped hom-actions of
`Product_projL_func` and `Product_projR_func`, and the equality mode is
runtime reduction. Before capping, each full hom-action remains a projection
functor from a product of hom-categories, so higher component cells remain
available.

<!-- evidence:CAT-PRODUCT-CALCULUS -->

> **Formal status — checked.** Evidence `CAT-PRODUCT-CALCULUS`. Product
> categories, product maps, projection functors, and their object and hom
> projections have focused componentwise computations. This is evidence for
> the desired general architecture, not an assertion that arbitrary
> object-level products in every $K$ are already implemented.

### 9.4.4 Fibred Structural Cuts

The same introduction/elimination pattern appears in a dependent categorical
context. Let $B,C:K\vdash\mathsf{Cat}_{\mathrm{cart}}$ be independent families over one base,
and let $P(B,C)$ be their fibrewise product. For displayed functors

$$
\Phi:E\Longrightarrow B,
\qquad
\Psi:E\Longrightarrow C,
$$

pairing introduces a map
$\mathsf{pair}_d(\Phi,\Psi):E\Longrightarrow P(B,C)$, while the two displayed
projections eliminate it. Their structural cuts are whole displayed-functor
reductions:

$$
\mathsf{projL}_d\circ\mathsf{pair}_d(\Phi,\Psi)
\rightsquigarrow\Phi,
\qquad
\mathsf{projR}_d\circ\mathsf{pair}_d(\Phi,\Psi)
\rightsquigarrow\Psi.
$$

These equations say more than pointwise product beta. At an object $k:K$,
pairing is the ordinary product pairing in the fibre. Over a base arrow
$p:k\to l$, its action is the pair of the two displayed actions over the
same $p$. Its canonical internalized cell at a fibre object $u$ is likewise
componentwise:

$$
\mathsf{cell}\bigl(\mathsf{pair}_d(\Phi,\Psi),p,u\bigr)
=
\bigl(
  \mathsf{cell}(\Phi,p,u),
  \mathsf{cell}(\Psi,p,u)
\bigr).
$$

Thus the elimination cuts remain valid while object action, base-arrow
action, and the selected next-cell observation stay internally functorial.
This is the structural calculus of independent siblings
$k:K,b:B[k],c:C[k]$; it does not exchange a variable with another whose
classifier depends on it.

<!-- evidence:CAT-FIBREWISE-CONTEXT -->

> **Formal status — checked.** Evidence `CAT-FIBREWISE-CONTEXT` covers the
> fixed-base displayed projections and pairing, both whole
> projection-after-pairing reductions, and their componentwise fibre,
> base-arrow, internalized-cell, and selected higher observations. The
> arbitrary-$K$ chosen-object-product interface of Examples 4 and 5 remains a
> separate mathematical development.

## 9.5 Universal Cuts

A universal property turns a family of maps into a chosen object together
with inverse ways of introducing and eliminating a factorization. Its
computation laws are higher-level cut elimination. Adjunction triangles are
the first example; representability, co-Yoneda, and weighted limits continue
the same line.

### 9.5.1 Example 6 — The Two Adjunction Triangles

Let $F:R\to L$ be left adjoint to $G:L\to R$, with unit
$\eta:\mathrm{id}_R\Rightarrow GF$ and counit
$\varepsilon:FG\Rightarrow\mathrm{id}_L$.
For $g:X\to X'$ in $R$ and $f:FX'\to Y$ in $L$, the first cut is

$$
 \varepsilon[f]\circ F[\eta[g]]=f\circ F[g].
$$

For $f:X\to GY'$ in $R$ and $g:Y'\to Y$ in $L$ the other is

$$
 G[\varepsilon[g]]\circ\eta[f]=G[g]\circ f.
$$

Naturality moves the outside factors past the unit or counit.
The indicated adjunction supplies the two component triangles.
A proof can eliminate either detour without a new conversion rule.

<!-- evidence:ADJ-TRIANGLE-CUTS -->

> **Formal status — checked.** `ADJ-TRIANGLE-CUTS`.
> `Adjunction.dosen_cut_left` and `Adjunction.dosen_cut_right`
> are paths at this chosen adjunction. [Chapter 12](#chapter-12)
> explains the two arguments.

### 9.5.2 Example 7: The Shaped Co-Yoneda Beta Cut

For a profunctor $P:A\rightsquigarrow B$, the right and left unit maps have
the forms

$$
P\otimes_B U_B\Longrightarrow P,
\qquad
U_A\otimes_A P\Longrightarrow P.
$$

If $p$ is a shaped element and $\mathrm{id}$ is the matching identity-shaped
hom element, their component cuts reduce as

$$
\varepsilon^R_P(p\otimes\mathrm{id})\rightsquigarrow p,
\qquad
\varepsilon^L_P(\mathrm{id}\otimes p)\rightsquigarrow p.
$$

For these formulas the premise is a shaped tensor with the
indicated maps and unit computations. The formula explains what
an identity-shaped input buys. It does not construct a coend for
arbitrary categories.

<!-- evidence:PROF-COYONEDA -->

> **Formal status — mathematical development.** `PROF-COYONEDA`
> points to the related checked weighted constructions. The
> hypotheses on the shaped tensor are separate from the
> [coherent Yoneda theorem](#higher-yoneda).

### 9.5.3 Example 8: Weighted-Limit Beta And Eta

A computational weighted-limit witness is a comparison between the weighted
cone profunctor and the representable hom profunctor at the proposed limit.
After reindexing along a probe $M:I\to B$, it supplies operations

$$
\mathsf{push}(r):R\Longrightarrow\operatorname{Hom}(M,L),
\qquad
\mathsf{pull}(s):R\Longrightarrow\operatorname{Cone}_W(M,F).
$$

Given this representation, its two inverse laws compare
$\mathsf{pull}(\mathsf{push}(r))$ with $r$ and
$\mathsf{push}(\mathsf{pull}(s))$ with $s$. The comparison
needs to act on the probes if we want to reindex the result.

<!-- evidence:PROF-COMPARISON-BETA-ETA -->

> **Formal status — mathematical development.** The two cuts
> are schematic. `PROF-COMPARISON-BETA-ETA` records the
> corresponding checked constructions of cones and limits.
> [Chapter 16](#chapter-16) gives their hypotheses.

### 9.5.4 Example 9: A Right Adjoint Preserves The Weighted Limit

Suppose $L_{\!a}:A\to B$ is left adjoint to $R_{\!a}:B\to A$, and a
comparison certifies $L:J'\to B$ as the $W$-weighted limit of $F:J\to B$.
Three universal cuts compose: move a cone across the adjunction, use the
given representation, and move the representing hom back. The output is a
comparison certifying $R_{\!a}L$ as the weighted limit of $R_{\!a}F$.

The source is the supplied weighted-limit comparison together with the
adjunction; the target is the transported comparison in $A$. The selected
normal form is the composite of the two adjunction-mate comparisons and the
reindexed limit comparison. Its owner is
`right_adjoint_preserves_weighted_limit_cov_comp`. This is a checked
construction, not a rewrite asserting that arbitrary limit syntax commutes
with every right adjoint. The resulting comparison retains its push/pull
beta-eta action on every probe and profunctor map.

<!-- evidence:WEIGHTED-LIMIT-PRESERVATION -->

> **Formal status — checked.** Evidence
> `WEIGHTED-LIMIT-PRESERVATION`. The theorem is developed in Chapter 16
> after weights, cones, and mate comparison have been introduced.

### 9.5.5 Example 10: The Weighted-Colimit Dual

A $W$-weighted colimit in $B$ is represented by the corresponding weighted
limit in $B^{\mathrm{op}}$. Applying the preceding theorem to the opposite
adjunction gives the dual statement: a left adjoint preserves the selected
weighted colimit.

The source is a weighted-colimit comparison and an adjunction; the target is
the transported comparison after the left adjoint. The selected normal form
is the opposite of the right-adjoint preservation composite, with double
opposites and reversed composition reduced by the generic duality owners. The
construction is checked under
`left_adjoint_preserves_weighted_colimit_con`. Its output is still a full
comparison with push/pull behavior after passing to opposites, not merely an
equality of chosen objects.

<!-- evidence:WEIGHTED-COLIMIT-PRESERVATION -->

> **Formal status — checked.** Evidence
> `WEIGHTED-COLIMIT-PRESERVATION`. Chapter 17 develops the variance and
> opposite-category calculation in full.

## 9.6 What Cut Elimination Preserves

The ten examples have a common shape:

$$
\text{introduction or action}
\quad+\quad
\text{matching elimination}
\quad\longrightarrow\quad
\text{one semantic owner}.
$$

Their normal forms are deliberately not all raw composites. Lower star keeps
postcomposition visible; upper star keeps precomposition visible; `tapp1`
keeps the varying arrow family visible; product projection keeps a structural
component visible; and a universal comparison keeps its inverse operations
visible. This is what makes the calculus iterable.

In particular, a capped equation is not the whole meaning of a construction.
The full `hom_postcomp_func`, `hom_precomp_along_func`, and
`tapp1_func` operations act on the next hom. Product projection has a full
hom-functor. Profunctor comparison can be reindexed and composed. A good
reduction removes the cut without discarding the object that
higher-dimensional consumers need.

## 9.7 Directed Family Transfors And Lax Comparison

Strict cut elimination should not be confused with strictness of every
directed comparison. Let $E,D:K\to\mathsf{Cat}_{\mathrm{cart}}$ be directed families and let

$$
\Phi:E\Longrightarrow D
$$

be a natural family morphism. At each $k:K$ it has a fibre functor
$\Phi_k:E[k]\to D[k]$. A transfor $\epsilon:\Phi\Rightarrow\Psi$ has a
fibrewise transfor and point components at objects of each fibre.

<!-- evidence:TRANSFD-FIBRE-COMPONENTS -->

> **Formal status — checked.** `TRANSFD-FIBRE-COMPONENTS`.
> In the represented case a change between transformations acts
> on the same off-diagonal Hom. `Transfor.onModification`
> exposes the corresponding action.

When the base moves along $p:x\to y$, the two relevant transports do not have
to be equal. Starting with $u:E[x]$, the internal displayed hom action gives
a directed cell

$$
\chi^\Phi_{p,u}:
D[p](\Phi_xu)\longrightarrow\Phi_y(E[p]u)
$$

in $D[y]$. This is the displayed laxity cell. It has a direction and need not
be invertible. Generic action retains this comparison and its higher action;
stricter computation needs its own profile or qualified constructor instance.

<!-- evidence:FUNCTORD-DISPLAYED-LAXITY -->

> **Formal status — checked.** `FUNCTORD-DISPLAYED-LAXITY`.
> `Directed.transportComparison` reads the fibre coordinate on
> the canonical transport. Its endpoints use the two orders of
> moving and applying the displayed map.

For a fibre arrow $\alpha:E[p](u)\to v$, the capped displayed action has the
readable form

$$
\Phi_y[\alpha]\circ\chi^\Phi_{p,u}:
D[p](\Phi_xu)\longrightarrow\Phi_yv.
$$

This composite is the computed second projection of the action
on the total. Keeping the map on the total gives an input for
another Hom even after the first projection has been read.

## 9.8 Total Categories And The WalkingEnd Decoder

The family morphism induces a functor on total categories,

$$
\Sigma\Phi:\sum_{k:K}E[k]\longrightarrow\sum_{k:K}D[k].
$$

An arrow in the source has the form $(p,\alpha):(x,u)\to(y,v)$, where
$\alpha:E[p](u)\to v$. Its image is

$$
(p,\Phi^d[p,u,v,\alpha]).
$$

Thus the base arrow is retained and the fibre arrow is exactly the capped
displayed hom action. The laxity cell is the special case in which
$v=E[p](u)$ and $\alpha$ is the identity.

<!-- evidence:FUNCTORD-SIGMA-ACTION -->

> **Formal status — checked.** `FUNCTORD-SIGMA-ACTION`.
> `Directed.projection` computes the first projection on the
> whole functor. `Directed.action` gives the second projection
> on the supplied pair of base and fibre arrows.

For the contextual WalkingEnd decoder

$$
\mathsf{decode}^d:\mathsf{Code}\Longrightarrow\mathsf{Rep}_*,
$$

the generator comparison is the spiral. Evaluated at a base arrow $p:*\to x$
and zero, its endpoints reduce to

$$
p
\qquad\text{and}\qquad
\mathsf{decode}_x(\mathsf{encode}_x(p)).
$$

The generic laxity component is therefore the directed normalization cell of
Chapter 8. Replacing it by a commuting equality at the outset would erase the
content of normalization. Equality is extracted only later, using
discreteness of the target hom-category.

## 9.9 The Packaging Boundary

A formula for a single arrow and a map of its entire Hom carry
different information. For instance $F[p]$ determines one input to
the calculation of laxity. The map on the Hom additionally acts on
a comparison $p\Rightarrow q$. Passing to the Hom again retains
that earlier pair. The action of a displayed map has to make these
steps with the dependent boundaries in place.

<!-- evidence:FUNCTORD-WHOLE-LAXITY -->

> **Formal status — checked.** `FUNCTORD-WHOLE-LAXITY`.
> `Transfor.compositor` specializes the action at the identity
> transformation of a strict functor. `Transfor.cylinder` and
> `Transfor.nextCylinder` read the next changes. The directed
> compositor of a general lax functor is discussed separately
> in [Chapter 28](#chapter-28).
