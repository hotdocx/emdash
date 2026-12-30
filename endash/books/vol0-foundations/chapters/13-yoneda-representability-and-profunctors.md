<a id="chapter-13"></a>

# 13. Yoneda, Representability, And Profunctors

How much of a transformation is determined by its value at an identity?
For a set-valued diagram the answer is the entire natural transformation.
A category-valued diagram raises a further question. When the square of
naturality is a directed cell, can we reverse it?

We begin with two variances of the ordinary Yoneda lemma, following
the [HoTT Book](#ref-hott-book). We then study representation by a
profunctor and a shaped co-Yoneda computation. In that computation
tensoring with the appropriate identity-shaped Hom and applying the
counit recovers the given element. The operations of this calculation
also make sense before one has constructed general coends.
[Kelly](#ref-kelly) supplies enriched background and
[Bénabou](#ref-benabou) explains the bicategorical setting.

Section 13.14 returns to the question about naturality. After the study
of interchange and higher dependent Homs, [Section 29.11](#higher-yoneda)
will give the proof for coherent transformations and explain what changes
for lax sections and for paths.

## 13.1 Representables And Variance

Let $\mathcal A$ be an ordinary precategory. A presheaf is a functor

$$
P:\mathcal A^{\mathrm{op}}\longrightarrow\mathsf{Set}.
$$

For $a:\mathcal A$, the contravariant representable presheaf is

$$
y(a):=\operatorname{Hom}_{\mathcal A}(-,a).
$$

An arrow $u:a\to b$ induces a natural transformation
$y(u):y(a)\Rightarrow y(b)$ by postcomposition:

$$
y(u)_x(f)=u\circ f=u_*(f).
$$

This defines the Yoneda embedding

$$
y:\mathcal A\longrightarrow
[\mathcal A^{\mathrm{op}},\mathsf{Set}].
$$

The same variance calculation extends from sets to
Cat-valued presheaves. Its Yoneda presheaf evaluates to the represented hom,
and restriction reuses the existing pullback of directed families. Gathering
all arrows into $a$ produces the restriction-oriented total

$$
\operatorname{Into}^{-}_{\mathcal A}(a)
  :=\sum_{x:\mathcal A^{\mathrm{op}}}
       \operatorname{Hom}_{\mathcal A}(x,a)
$$

whose opposite is the conventional slice $\mathcal A/a$. A Cat-valued family
on this total is a higher sieve; requiring its values to be subterminal gives
an ordinary sieve. [Chapter 18](#chapter-18) begins the local-to-global spiral
by developing these constructions as mathematics, separating witness-bearing
higher sieves from proposition-valued membership, and explaining why sieve
pullback is the natural language of a changing probe.

In this description of a sieve, the arrows all end at the representing
object. We will also need the other choice of variance.

There is a covariant mirror

$$
y^{a}:=\operatorname{Hom}_{\mathcal A}(a,-):
\mathcal A\longrightarrow\mathsf{Set}.
$$

It is contravariant in the represented object $a$: an arrow $u:a\to b$
induces precomposition

$$
u^*:\operatorname{Hom}_{\mathcal A}(b,-)
\Longrightarrow
\operatorname{Hom}_{\mathcal A}(a,-).
$$

The lower-star and upper-star actions from Chapter 9 are therefore the two
variance legs of representability.

## 13.2 The Ordinary Yoneda Equivalence

For a presheaf $P:\mathcal A^{\mathrm{op}}\to\mathsf{Set}$, the Yoneda
equivalence is

$$
\operatorname{Nat}(y(a),P)\simeq P(a).
$$

Its forward map evaluates a natural transformation at the identity:

$$
\operatorname{encode}(\alpha)
:=\alpha_a(\mathrm{id}_a).
$$

For $p:P(a)$, the reverse map defines a natural transformation by

$$
\operatorname{decode}(p)_x(f)
:=P[f](p),
\qquad
f:x\to a.
$$

The first composite is immediate from preservation of identity:

$$
\operatorname{encode}(\operatorname{decode}(p))
=P[\mathrm{id}_a](p)
=p.
$$

For the other composite, naturality of $\alpha$ at $f:x\to a$ gives

$$
P[f]\bigl(\alpha_a(\mathrm{id}_a)\bigr)
=\alpha_x(f).
$$

To pass from this calculation to equality of transformations, use
function extensionality for the components. After transport along that
equality, two proofs of naturality at the same input agree because
each value $P(x)$ is a set. This second step explains why the formal
statement asks for set-valuedness.

The proof has the same shape as the calculation of Chapter 8. Evaluation
extracts a code, functorial transport decodes it, and the identity arrow
is the distinguished input at which the two procedures meet.

The covariant form is equally important. For
$Q:\mathcal A\to\mathsf{Set}$,

$$
\operatorname{Nat}
  \bigl(\operatorname{Hom}_{\mathcal A}(a,-),Q\bigr)
\simeq Q(a),
$$

and the inverse sends $q:Q(a)$ to the family
$f:a\to x\mapsto Q[f](q)$.

<!-- evidence:UCAT-YONEDA -->

> **Formal status — checked (`CategoryTheory.YonedaFundamental`).** Evidence
> `UCAT-YONEDA` (@stacks[001P], @cisinski[9.3], @mathlib[CategoryTheory.Yoneda]).
> The declaration `CategoryTheory.yoneda_lemma_equiv` takes the covariant
> diagram $Q$ and a proof that each $Q(x)$ is a set. It gives inverse
> data, written `≃ᵢ`. Applying it to the opposite category gives the
> presheaf version. `OrdinaryYoneda.presheaf` uses `Equiv.ofInverseData`
> to obtain the contractible-fibre form `≃`, with the same evaluation map.

```en
import CategoryTheory.RepresentingObject
open CategoryTheory

theorem evaluatePresheaf (C : Cat1) (a : cObj C)
    (P : Copresheaf (OpCat1 C))
    (sets : forall (x : cObj C), IsSetGrpd (P.fst x))
    (s : CopshHom (OpCat1 C) (YonedaPresheaf C a) P) :
    (OrdinaryYoneda.presheaf C a P sets).fst s = s.fst a (cId C a) := rfl
```

## 13.3 Full Faithfulness And Uniqueness Of Representation

Apply Yoneda with $P=y(b)$. One obtains

$$
\operatorname{Nat}(y(a),y(b))
\simeq
\operatorname{Hom}_{\mathcal A}(a,b).
$$

Under this equivalence, an arrow $u:a\to b$ corresponds to
postcomposition by $u$. Hence the Yoneda embedding is fully faithful: it
recovers every hom from the natural maps between representables.

Let $s$ and $t$ present $P$ at $a$ and $b$. Thus $s^+:y(a)\to P$ and
$s^-:P\to y(a)$ are natural maps with pointwise inverse laws. Use
the same notation for $t$. There is a distinguished comparison
and an arrow back,

$$
 f=t^-_a(s^+_a(1_a)):a\to b,\qquad
 g=s^-_b(t^+_b(1_b)):b\to a.
$$

Naturality of $s^-$ moves $f$ inside $s^-$. Naturality of $t^+$
then replaces $P(f)(t^+_b(1_b))$ by $t^+_a(1_b f)=t^+_a(f)$.
Consequently
$$
 gf=s^-_a(t^+_a(f))=s^-_a(s^+_a(1_a))=1_a .
$$
Interchanging $s$ and $t$ gives $fg=1_b$. The arrow $f$ is uniquely
determined by the equation $t^+_a(f)=s^+_a(1_a)$, since applying
$t^-_a$ solves it. This constructs the isomorphism using just the
two presentations. If the category is univalent, applying its
isomorphism-to-identity map gives $a=b$. The specified round trip
recovers the very same isomorphism.

<!-- evidence:YONEDA-FULLY-FAITHFUL -->
<!-- evidence:REPRESENTING-OBJECT-IDENTITY -->

> **Formal status — checked.** `YONEDA-FULLY-FAITHFUL` requires
> set-valued Homs for the fully faithful embedding. In
> `REPRESENTING-OBJECT-IDENTITY` the maps are supplied with their
> inverse laws. `OrdinaryYoneda.uniqueIso` and `OrdinaryYoneda.determined`
> use no univalence. `identify` and `recoverIso` use univalence of the
> given category. The path concerns the two representing objects.
> Equality of all the data of two presentations is a further statement.

## 13.4 Native Representable Families

For a native category $Z$ and an object $x$, emdash has the Cat-valued
fixed-source representable

$$
\operatorname{Rep}_Z(x)[y]
:=\operatorname{Hom}_Z(x,y).
$$

Its target action is postcomposition. Its dependence on the represented
source is contravariant: for $p:x\to y$, the transport

$$
\operatorname{Rep}_Z(y)\longrightarrow\operatorname{Rep}_Z(x)
$$

acts by

$$
q\longmapsto q\circ p=p^*(q).
$$

The full operation is a functor between directed families, so it retains
action on cells between possible $q$'s.

<!-- evidence:CAT-REPRESENTABLE -->

> **Formal status — checked.** `CAT-REPRESENTABLE`.
> `Transfor.rays` gives the covariant family. The construction
> `BasedComparison.whole` identifies its action by precomposition
> before choosing the next arrow.

The outgoing-arrow category from Chapter 5 is the total category

$$
\operatorname{PathOut}_Z(x)
=\sum_{y:Z}\operatorname{Hom}_Z(x,y).
$$

Its distinguished object $(x,\mathrm{id}_x)$ and its canonical arrow to every
$(y,p)$ are built from the representable family. Arrow induction extends data
from that reflexive outgoing arrow.

This is Yoneda-shaped, but it is not literally the ordinary Yoneda lemma.
Yoneda classifies natural transformations from a representable; the selected
arrow-induction theorem eliminates a dependent motive over the total category
of outgoing arrows. Both begin at an identity arrow because identities are
the universal points of representables.

## 13.5 From One Endpoint To Two

Opposites and products make the two variances explicit. In the ordinary
1-categorical setting, currying and uncurrying compare functors

$$
\mathcal A\times\mathcal B\longrightarrow\mathcal C
$$

with functors

$$
\mathcal A\longrightarrow[\mathcal B,\mathcal C].
$$

Applying this organization to composition shows that hom is functorial in
both endpoints, contravariantly in its source and covariantly in its target.

For the native version, joint Cartesian currying uses the Cartesian mapping
category, and the opposite below is $T$, reversal of dimension 1. The two
representable variances combine in the hom bifunctor

$$
\operatorname{Hom}_{X}(-,-):
X^{\mathrm{op}}\times X\longrightarrow\mathsf{Cat}_{\mathrm{cart}}.
$$

Reindexing its two endpoints along functors $F:A\to X$ and $G:B\to X$
gives

$$
\operatorname{Hom}_{X}(F{-},G{-}):
A^{\mathrm{op}}\times B\longrightarrow\mathsf{Cat}_{\mathrm{cart}}.
$$

This two-variable view is the bridge from Yoneda to profunctors. It makes
contravariance and covariance simultaneous, lets endpoint functors vary, and
turns hom transposition for an adjunction into a comparison of profunctors.

Category-valued naturality has higher data. In Sections 13.6–13.12
we use the language of profunctors to state what must be supplied
to carry out a tensor calculation. The names of constructions
in that discussion describe a mathematical interface inherited
from the earlier presentation. The checked Endash examples use
the explicit ordinary weight and coend constructions. The
higher theorem in Section 29.11 has a different proof through
coherent transformation categories.

## 13.6 Cat-Valued Profunctors

For categories `A` and `B`, a Cat-valued profunctor from `A`
to `B` is a functorial family

$$
P:A^{\mathrm{op}}\times B\longrightarrow\mathsf{Cat}_{\mathrm{cart}}.
$$

We write `P:A prof B` informally and write its fibre at `(a,b)`
as `P(a,b)`. The coefficient is the admitted Cartesian universe of Chapter 2;
vertical family maps can still be lax across the product base. The opposite
on `A` is dimension-one transpose and records the variance:

- an arrow $p:a'\to a$ acts contravariantly in the first endpoint;
- an arrow $q:b\to b'$ acts covariantly in the second endpoint.

Profunctors with fixed endpoints form a category. A vertical map

$$
r:P\Longrightarrow Q
$$

is a natural family morphism over `A^op times B`. Its identity,
vertical composition, components, and higher action are inherited from the
directed-family and transfor calculus of Chapters 2 and 9.

<!-- evidence:PROF-CATEGORY -->

> **Formal status — mathematical development.** `PROF-CATEGORY`.
> This is the ambient profunctor notation. The ordinary calculation uses a family and its action on the two variables. The evidence register describes
> the related checked instance and its precise scope.

The Homd coefficient $Q$ of Chapter 2 is a separate curried construction
with its specific index category $P(I)$. It does not change this product-base
profunctor convention or assert an equivalence of their whole classifiers.

This definition introduces no new primitive notion of naturality. A
profunctor is a familiar Cat-valued functor on a product base, viewed through
notation that makes its two variances visible.

## 13.7 The Unit Hom Profunctor

Every category `X` has a canonical profunctor

$$
U_X:X^{\mathrm{op}}\times X\longrightarrow\mathsf{Cat}_{\mathrm{cart}},
\qquad
U_X(x,y):=\operatorname{Hom}_X(x,y).
$$

On an arrow pair

$$
p:x'\to x,
\qquad
q:y\to y',
$$

it acts by cutting on both sides:

$$
h\longmapsto q\circ h\circ p.
$$

The opposite variance is not decorative: it is exactly what makes the first
composition type-correct. Identity and composite action follow from the
generic hom bifunctor.

More generally, given functors

$$
F:A\longrightarrow X,
\qquad
G:B\longrightarrow X,
$$

reindex the unit to obtain the binary representable

$$
\operatorname{Hom}_X(F{-},G{-}):A\rightsquigarrow B
$$

with fibres

$$
\operatorname{Hom}_X(Fa,Gb)
$$

and action

$$
h\longmapsto G(q)\circ h\circ F(p).
$$

<!-- evidence:PROF-REPRESENTABLE -->

> **Formal status — mathematical development.** `PROF-REPRESENTABLE`.
> The formula determines both actions of the Hom family. Paragraph 13.4 supplies the corresponding fixed-source computation. The evidence register describes
> the related checked instance and its precise scope.

Two specializations are useful. The **companion** of
$F:A\to B$ is represented covariantly by `F`; the **conjoint** is
represented contravariantly by `F`. These are not assumed to be inverse
profunctors. They are the two variance choices obtained from the same ambient
hom.

## 13.8 Reindexing Endpoints

Let `P:A prof B`, $F:A'\to A$, and $G:B'\to B$.
Endpoint reindexing is

$$
(F,G)^*P:A'\rightsquigarrow B',
\qquad
((F,G)^*P)(a',b'):=P(Fa',Gb').
$$

Semantically this is pullback along

$$
F^{\mathrm{op}}\times G:
(A')^{\mathrm{op}}\times B'
\longrightarrow
A^{\mathrm{op}}\times B.
$$

The operation acts on vertical maps, is neutral at identity endpoint
functors, and accumulates nested reindexings by composing both endpoints. For
representables, it gives the expected equation

$$
(F',G')^*\operatorname{Hom}_X(F{-},G{-})
=
\operatorname{Hom}_X((F\circ F'){-},(G\circ G'){-}).
$$

<!-- evidence:PROF-REINDEXING -->

> **Formal status — mathematical development.** `PROF-REINDEXING`.
> Composition with the two endpoint maps explains the variance. Its compatibility with a proposed tensor would require a law on that tensor. The evidence register describes
> the related checked instance and its precise scope.

The separation between a profunctor and its reindexed view is analogous to the
separation between WalkingEnd and `BNat`. A readable model or pullback
presentation does not become a definitional replacement for the object it
explains.

## 13.9 Representability As A Chosen Comparison

A profunctor `P:B prof J` is right-represented by a functor
$L:J\to B$ when it is isomorphic, in the fixed-endpoint profunctor
category, to the conjoint of `L`:

$$
P\cong\operatorname{Hom}_B(-,L{-}).
$$

A representation package retains both the chosen functor and its
isomorphism evidence:

$$
\sum_{L:J\to B}
\mathsf{IsoEvidence}
  \bigl(P,\operatorname{Hom}_B(-,L{-})\bigr).
$$

<!-- evidence:PROF-REPRESENTATION-PACKAGE -->

> **Formal status — mathematical development.** `PROF-REPRESENTATION-PACKAGE`.
> Here the representing functor and its two comparison maps are
> hypotheses. Representation by an object is checked in Section 13.3.

This is a useful universal-property interface even before uniqueness of the
representing object is packaged. A weighted limit, for example, can be
presented as a chosen representation of a cone profunctor. The computational
strength of that use depends on how much of the comparison is exposed by the
consumer.

## 13.10 Cells With Moving Endpoints

Vertical maps keep endpoints fixed. Equipment-style cells allow endpoint
functors to move as well. Given

$$
R':A'\rightsquigarrow B',
\quad
R:A\rightsquigarrow B,
\quad
F:A'\to A,
\quad
G:B'\to B,
$$

a cell over `F,G` is a natural family morphism

$$
c:R'\Longrightarrow(F,G)^*R.
$$

If the source profunctor is the unit `U_I`, such a cell is a shaped
element of `R` with endpoint functors $I\to A$ and $I\to B$.
The narrow application operation sends a shaped element of `R'` through
`c` to the corresponding shaped element of `R`.

<!-- evidence:PROF-SHAPED-CELLS -->

> **Formal status — mathematical development.** `PROF-SHAPED-CELLS`.
> A moving endpoint is a parameter in this interface. Its action
> must be supplied with the comparison.

The operation is intentionally narrower than arbitrary horizontal
composition of equipment cells. It supplies the consumer needed by the
co-Yoneda calculation without pretending that all bicategorical coherence is
already present.

## 13.11 Tensor As A Selected Composite

For

$$
P:A\rightsquigarrow B,
\qquad
Q:B\rightsquigarrow X,
$$

write

$$
P\otimes_B Q:A\rightsquigarrow X
$$

for their selected profunctor tensor. In ordinary enriched category theory
one expects a coend-like formula

$$
(P\otimes_B Q)(a,x)
\simeq
\int^{b:B}P(a,b)\times Q(b,x).
$$

To calculate with such a composite, suppose that reindexing the two
outer endpoints commutes with forming the tensor, that maps in the
two factors act on tensors, and that compatible elements at the
middle object give a tensor element. The middle category stays
fixed. The universal property of the coend is what lets one change
the presentation of the middle object.

<!-- evidence:PROF-TENSOR -->

> **Formal status — mathematical development.** `PROF-TENSOR`.
> This is a specification of a category-valued operation.
> The ordinary set-valued realization by a coequalizer is
> treated in Section 13.15.

## 13.12 The Shaped Co-Yoneda Cut

The unit property requires maps in both orientations. Write them as follows.

$$
\begin{aligned}
\varepsilon^R_P &: P\otimes_B U_B\Longrightarrow P,\\
\varepsilon^L_P &: U_A\otimes_A P\Longrightarrow P.
\end{aligned}
$$

They are components of transformations natural in `P`, rather than a
collection of unrelated vertical maps.

Now let `p` be a shaped element of `P` with middle shape
$M:I\to B$. The unit profunctor has a canonical shaped element given by
the identity transformation on `M`. Tensor the two elements and apply the
right co-Yoneda map. The cut eliminates:

$$
\varepsilon^R_P
  \bigl(p\otimes\mathrm{id}_M\bigr)
=p.
$$

Dually, for an `A`-shaped endpoint `F`,

$$
\varepsilon^L_P
  \bigl(\mathrm{id}_F\otimes p\bigr)
=p.
$$

<!-- evidence:PROF-COYONEDA -->

> **Formal status — checked.** For the ordinary instance of
> `PROF-COYONEDA`, let $C$ be a category, $F$ a covariant
> diagram, $x$ an object and $Z$ a set. Maps from the weighted
> colimit with weight $C(-,x)$ to $Z$ have inverse data with
> maps $F(x)\to Z$. The forward operation reads a cowedge at
> $(1_x,u)$. Its inverse sends $(f,u)$ to the value on $F(f)u$.
> `CategoryTheory.coYoneda_representable_colimit_equiv` establishes
> the two inverse laws. The displayed higher tensor equations are
> the intended generalization, with the stated additional structure.

Under the stronger hypotheses the transformations also fuse with an arbitrary vertical map
$r:P\to P'$. Applying the naturality component of co-Yoneda to
$p\otimes\mathrm{id}$ reduces to applying `r` directly to `p`:

$$
\varepsilon_{P'}
  \bigl((r\otimes\mathrm{id})(p\otimes\mathrm{id})\bigr)
=r(p),
$$

with the analogous left-unit equation. This is not a separate law attached to
every `r`; it is the off-diagonal action of the co-Yoneda transfor from
Chapter 9.

## 13.13 Adjunctions As Representable Hom Comparisons

Chapter 12 characterized a right adjoint $G:B\to A$ to $F:A\to B$ by
representations

$$
\operatorname{Hom}_B(F{-},b)
\simeq
\operatorname{Hom}_A({-},Gb).
$$

Yoneda explains both the representing object and its uniqueness. The
profunctor formulation adds simultaneous naturality in the source probe and
in $b$. For probes $M:I\to A$ and $H:K\to B$, the corresponding comparison is

$$
\operatorname{Hom}_B(FM,H)
\simeq
\operatorname{Hom}_A(M,GH).
$$

<!-- evidence:ADJ-HOM-PROF-COMPARISON -->

> **Formal status — checked.** `ADJ-HOM-PROF-COMPARISON`
> gives the two transpositions on the object types of the Homs.
> Reindexing the mathematical comparison explains which naturality
> would be needed to vary both probes coherently.

Conversely, a choice of representing object for each $b$ gives a
right adjoint only once the choices and comparison maps fit the
arrows of the diagram.

<!-- evidence:UCAT-ADJOINT-REPRESENTABILITY -->

> **Formal status — checked (`CategoryTheory.YonedaFundamental`).** Evidence
> `UCAT-ADJOINT-REPRESENTABILITY` provides `RightAdjoint1` and Yoneda
> comparison `right_adjoint_unique_iso`, while `PROF-REPRESENTATION-PACKAGE`,
> in Section 13.9 describes the corresponding representation problem
> for higher categories.

This is the bridge to weighted universals. A weighted cone construction will
produce another profunctor; a weighted limit is the functor that represents
it. The same comparison beta/eta laws will eliminate the corresponding
universal cuts.

## 13.14 What Can Evaluation Recover?

Replace the sets of Section 13.2 by higher categories. Let $G$ be a
weak diagram, $Y_a(x)=\mathcal A(a,x)$, and $s:Y_a\Rightarrow G$.
Applying its naturality square at $f:a\to x$ to $1_a$ gives the
comparison from $G(f)(s_a(1_a))$ to $s_x(f)$, with the unit
comparisons understood. This is exactly where the ordinary proof
used the naturality equation. A directed square alone does not
identify its two ends.

There are three useful conclusions.

* In the category of lax sections on the coslice, reconstruction
  has a directed comparison back to the section. A noninvertible
  return occurs even over the walking arrow.
* In the coherent Hom of weak diagrams the mixed comparisons carry
  coherent reversals. Evaluation gives a categorical equivalence.
  Applying this result to $Y_b$ identifies the action of the whole
  represented embedding on $\mathcal A(b,a)$.
* For diagrams of spaces we can ask for an equivalence of **types**.
  The passage from a modification to a path needs an identity
  principle for the actual transformation category. We will give
  two precise hypotheses for the two different domains.

<!-- evidence:COHERENT-YONEDA-EVALUATION -->

> **Formal status — checked.** The middle statement uses
> `COHERENT-YONEDA-EVALUATION`. The hypotheses, the two other
> conclusions and their witnesses appear in
> [Section 29.11](#higher-yoneda). The direction $b\to a$ above
> comes from using the covariant $Y_a$. For comparison, the ordinary
> presheaf computation in Section 13.3 uses $a\to b$
> (@stacks[001P], @cisinski[9.3], @mathlib[CategoryTheory.Yoneda]).

The example also checks the twisted arrow category
(@cisinski[9.2]) alongside the ordinary comparison. The functor
from discrete Booleans to the ordered pair preserves the objects,
yet the arrow from false to true has no preimage.

```en
import CategoryTheory.YonedaFundamental

#check CategoryTheory.TwistedArrowCat1
#check CategoryTheory.yoneda_lemma_equiv
#check CategoryTheory.yoneda_embedding_fully_faithful
#print axioms CategoryTheory.yoneda_embedding_fully_faithful
```

```en invalid
-- NC-15a Part 1a: Discrete(Bool) -> Poset(0 <= 1) is NOT full (false -> true is Empty)!
import CategoryTheory.YonedaFundamental

def badBackArrow : CategoryTheory.cHom CategoryTheory.DiscreteBoolCat false true := rfl
```

The co-Yoneda equations in Section 13.12 compute specified tensor
expressions. A categorical equivalence for evaluation does not construct
the quotient needed to compose arbitrary profunctors.

## 13.15 The Coend And Bicategorical Boundary

To promote the tensor to a general profunctor composition, one would need:

- a coend or coinserter construction for Cat-valued data;
- its dinatural elimination and computation principles;
- associativity and left/right unit comparisons;
- coherent higher cells for those comparisons;
- horizontal composition of arbitrary endpoint-changing cells;
- compatibility with opposites, reindexing, and internal homs.

The set-valued proof below uses the hypothesis that the target
is a set. Extending the same construction to a category-valued
target would require a separate analysis of its higher eliminators.

<!-- evidence:PROF-GENERAL-COEND -->

> **Formal status — checked (`CategoryTheory.CoendsKan`).** Evidence
> `PROF-GENERAL-COEND` (@stacks[0020], @cisinski[9.4],
> @mathlib[CategoryTheory.Limits.Shapes.End]). In the synthetic set-valued
> layer, `CoequalizerSet` and `CoendSet` construct general coends
> $\int^{c:\mathcal{C}} P(c, c)$ directly from HoTT `Pushout` and `Trunc0`
> higher inductive types, proving the `0`-axiom dinatural universal property
> `coend_universal_equiv` (which directly powers Day convolution in Volume I).

This staged boundary mirrors the rest of the book. We expose enough
functorial structure to compute a central example, retain the higher action
that example consumes, and state the missing universal package explicitly.
