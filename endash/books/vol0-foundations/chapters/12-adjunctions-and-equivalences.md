<a id="chapter-12"></a>

# 12. Adjunctions And Equivalences

An adjunction is the first universal construction in which the cut calculus
becomes a theorem about a chosen relationship between two functors. It can be
presented by a unit and counit, by a natural equivalence of homs, or by
representability. These presentations explain one another, but they should
not be collapsed before their hypotheses and equality modes have been stated.

Equivalence requires the same care. Carrier equivalence, isomorphism of two
objects, equivalence of ordinary categories, and recursive inverse evidence
answer different questions. This chapter builds the adjunction interface
first, derives its selected monad computation, and then uses the same
representability perspective to organize those notions.

## 12.1 Indexed Adjunction Data

Let

$$
F:A\longrightarrow B,
\qquad
G:B\longrightarrow A.
$$

An adjunction $F\dashv G$ has a unit and counit

$$
\eta:\mathrm{id}_A\Rightarrow GF,
\qquad
\varepsilon:FG\Rightarrow\mathrm{id}_B,
$$

subject to the two triangle identities. In ordinary notation these say

$$
(\varepsilon F)\circ(F\eta)=\mathrm{id}_F,
\qquad
(G\varepsilon)\circ(\eta G)=\mathrm{id}_G.
$$

For small strict categories Endash keeps $F$ and $G$ as indices of
`Adjunction`. One supplies a Cartesian transformation $\eta$, a
Cartesian transformation $\varepsilon$, and the two families of
component triangle paths. Giving these four pieces completes the
construction. The indices carry no additional choice of a loop from
$(F,G)$ to itself. In a type with higher paths such a choice could
introduce additional data.

These triangle laws can be applied at arbitrary objects. Further
coherence of an adjunction of weak categories would be a stronger
request. We will keep it separate from this construction.

## 12.2 The Triangle Cuts

Take $g:X\to X'$ in $A$ and $f:FX'\to Y$ in $B$. Using the
off-diagonal actions from Chapter 9, the first triangle gives

$$
 \varepsilon[f]\circ F[\eta[g]]=f\circ F[g].
$$

Indeed, write $\eta[g]$ as $\eta_{X'}\circ g$ and use naturality
to express $\varepsilon[f]$ as $f\circ\varepsilon_{FX'}$. The
middle pair is now precisely the first triangle at $X'$. Dually,
for $f:X\to GY'$ and $g:Y'\to Y$ the second triangle gives

$$
 G[\varepsilon[g]]\circ\eta[f]=G[g]\circ f.
$$

These equations use the indicated paths in the adjunction witness.
For a neutral witness the checker cannot replace the path proof
by reflexivity. The tactic for a triangle cut recognizes the
indexed family and constructs a proof of the equation.

<!-- evidence:ADJ-TRIANGLE-CUTS -->

> **Formal status — checked.** `ADJ-TRIANGLE-CUTS`.
> `Adjunction.zig` and `Adjunction.zag` are the two component laws.
> The two-variable versions are `Adjunction.dosen_cut_left` and
> `Adjunction.dosen_cut_right`.

## 12.3 Transposing Arrows

The ordinary hom formulation of the same adjunction is a natural equivalence

$$
\Phi_{a,b}:
\operatorname{Hom}_B(Fa,b)
\simeq
\operatorname{Hom}_A(a,Gb).
$$

Starting from the unit and counit, its two directions are

$$
\begin{aligned}
\Phi_{a,b}(u)&=G[u]\circ\eta_a,\\
\Phi^{-1}_{a,b}(v)&=\varepsilon_b\circ F[v].
\end{aligned}
$$

The triangle identities cancel the introduced unit-counit pairs, while
naturality makes the construction contravariant in $a$ and covariant in $b$.
This is why transposition is more than a family of bijections: it is a
comparison of represented hom functors.

For probes $M:I\to A$ and $H:K\to B$ one would like to retain this
comparison as a natural equivalence of profunctors in the two probe
variables. The component at $i,k$ is obtained by using $M(i)$ and
$H(k)$ in the previous formulas. Keeping the probes variable
requires the corresponding actions on transformations as well.

<!-- evidence:ADJ-HOM-PROF-COMPARISON -->

> **Formal status — checked.** `ADJ-HOM-PROF-COMPARISON`.
> `Adjunction.homEquiv` gives inverse data for the **object types**
> of the two Homs. The maps at those types agree with the formulas
> for mates. The whole profunctor formulation is a mathematical
> interpretation of the component calculation.

### Reconstructing The Triangles

Suppose an ordinary adjunction is instead specified by a comparison
$\Phi$ of hom sets, natural in the two variables, with inverse $\Psi$.
Take

$$
 \eta_a=\Phi_{a,Fa}(1_{Fa}),\qquad
 \varepsilon_b=\Psi_{Gb,b}(1_{Gb}).
$$

Naturality carries the two identities to the formulas for transposition.
Substituting $u=1_{Fa}$ into $\Psi\Phi(u)=u$ yields the first triangle.
Substituting $v=1_{Gb}$ into $\Phi\Psi(v)=v$ yields the second.
The naturality assumptions are what make the two families of arrows
natural transformations.

<!-- evidence:ORDINARY-HOM-COMPARISON-DATA -->
<!-- evidence:ORDINARY-ADJUNCTION-INTRODUCTION -->

> **Formal status — mathematical development.** The two equations
> above are the ordinary reconstruction argument. The register
> records the related checked transpositions and the consequence
> `Adjunction.zag_of_homEquiv`. A family of inverse functions alone
> would not justify a new introduction rule for higher adjunctions.

### Adjunctions On Functor Families

Given a diagram $M:I\to A$, apply the unit at each $M(i)$.
Similarly a diagram $H:I\to B$ gives the counit components at
$H(i)$. In the ordinary setting whiskering preserves the
naturality squares and the two triangles. This gives the
postcomposition adjunction. With higher transformations we
can also ask how the comparisons of the mates vary.

<!-- evidence:ORDINARY-ADJUNCTION-FAMILIES -->

> **Formal status — checked.** `ORDINARY-ADJUNCTION-FAMILIES`.
> `Adjunction.postcomp_zig_pointwise` verifies the first
> component equation for postcomposition. The construction of a
> general coherent higher adjunction would require additional laws.

### Whole Universal Operations

A computational universal construction can take the adjunction itself as its
primary interface. In the ordinary additive setting of [Chapter 31](#chapter-31),
the walking-arrow diagram category D(C) has J(A)=(A→0) and I(A)=(0→A).
Whole functors K,Q:D(C)→C with J ⊣ K and Q ⊣ I supply kernels and cokernels.
Their structural arrows are observations of the counit and unit; their lifts
and descents are mate operations.

The whole-family form matters. A transformation is transposed as a single
categorical term, with generic action and naturality inherited from its
owners. Ordinary factor and uniqueness records can then be derived at the
same selected objects. Such records are views of the whole operation, not a
mandatory dictionary from which its coherence must be rebuilt.

The current ordinary presentation declares the required postcomposition
adjunction lift and functor-category profile. Its diagram reconstruction is
an existing-DefIso instance with retained inverse and endpoint action. These
structural additions are explicit; they are not claimed as consequences of
the older β rules alone. Chapter 31 uses actual comparison maps under K/Q/H
when changing a diagram presentation, so endpoint computation remains visible.

<!-- evidence:NATIVE-KERNEL-COKERNEL-UNIVERSALITY -->

> **Formal status — checked.** Evidence
> `NATIVE-KERNEL-COKERNEL-UNIVERSALITY`. This application uses the stated
> ordinary-target structural profiles and the actual whole adjunction data.
> General higher terminality and coherence refinements remain separate.

## 12.4 The Monad Generated By An Adjunction

An adjunction also generates an endofunctor with algebraic multiplication. For
$F:A\to B$ left adjoint to $G:B\to A$, put

$$
T=GF:A\longrightarrow A.
$$

The adjunction unit is already a transformation

$$
\eta:\operatorname{id}_A\Rightarrow T.
$$

The counit supplies multiplication by applying $G$ on the left and $F$ on the
right:

$$
\mu=G\varepsilon F:T^2\Rightarrow T.
\tag{12.1}
$$

Thus $(T,\eta,\mu)$ is the monad selected by the adjunction. Equation (12.1)
is not an opaque multiplication law: the whole multiplication observation
computes to the transparent $G\varepsilon F$ construction.

The useful triangular operation, following the cut-elimination viewpoint of
[Došen](#ref-dosen-cut-elimination), is extension. For an arrow

$$
f:X\longrightarrow TY,
$$

define

$$
f^*:TX\longrightarrow TY,
\qquad
f^*=\mu_Y\circ T[f].
\tag{12.2}
$$

Extension is a whole functor between the relevant Hom categories, not merely a
function on arrows. It therefore retains action on higher arrows between
possible $f$'s.

Let $\eta^c(f)$ denote the off-diagonal unit action on
$f:X\to Y$. The two ambient Došen cuts are

$$
\begin{aligned}
g^*\circ\eta^c(f)
  &\rightsquigarrow g\circ f,\\
g^*\circ f^*
  &\rightsquigarrow (g^*\circ f)^*.
\end{aligned}
\tag{12.3}
$$

The first formula removes a unit followed by extension. In the second
one use naturality of multiplication, followed by associativity,
to replace two successive uses of multiplication by the single
outer extension shown on the right. These orientations describe how
to **use** the equations. The endofunctor and multiplication retain
their higher action regardless of which direction a proof uses.

<!-- evidence:MONAD-TRIANGULAR-COMPUTATION -->

> **Formal status — checked.** `MONAD-TRIANGULAR-COMPUTATION`.
> `Monad.left_unit`, `Monad.right_unit` and `Monad.assoc`
> are theorems for the monad of an indexed adjunction. The
> displayed extension equations are read using those laws.
> They are not global conversions on arbitrary endofunctors.

## 12.5 Adjoints As Representability

Fix $F:A\to B$ and an object $b:B$. The contravariant hom functor

$$
a\longmapsto\operatorname{Hom}_B(Fa,b)
$$

is represented by an object $Gb$ exactly when there is a natural equivalence

$$
\operatorname{Hom}_B(F{-},b)
\simeq
\operatorname{Hom}_A({-},Gb).
$$

If such representing objects are chosen coherently as $b$ varies, they form a
functor $G:B\to A$, and the representations assemble into $F\dashv G$.
Conversely, an adjunction supplies these representations by its hom
comparison.

This characterization explains the direction of the terminology. A *right
adjoint* assigns representing objects to the functors
$\operatorname{Hom}_B(F{-},b)$; a *left adjoint* is the functor whose
outgoing homs are being represented.

<!-- evidence:UCAT-ADJOINT-REPRESENTABILITY -->

> **Formal status — checked (`CategoryTheory.YonedaFundamental`).** Evidence
> `UCAT-ADJOINT-REPRESENTABILITY` (@stacks[0037], @cisinski[6.1.9],
> @mathlib[CategoryTheory.Adjunction.Basic]). `CategoryTheory.RightAdjoint1`
> packages natural Hom-representability $\operatorname{Hom}_B(Fa, b) \simeq \operatorname{Hom}_A(a, Gb)$
> directly in `.en`, complementing `Cat.Adjunction`'s Došen unit–counit cuts.

Chapter 13 will supply the Yoneda theorem that makes representing objects
unique in the correct sense. Chapter 16 will then define weighted limits by
the same pattern.

## 12.6 Uniqueness Of Adjoints

Suppose $F:A\to B$ has two right adjoints $G$ and $G'$. Their hom
representations give, for every $b$,

$$
\operatorname{Hom}_A(-,Gb)
\simeq
\operatorname{Hom}_B(F-,b)
\simeq
\operatorname{Hom}_A(-,G'b).
$$

Yoneda turns this into a canonical isomorphism $Gb\cong G'b$, natural in
$b$. If $A$ is an ordinary univalent category, those isomorphisms determine
identity of the right-adjoint functors. Hence the type asserting that $F$ has
a right adjoint is a mere proposition under the appropriate univalence
hypothesis.

<!-- evidence:UCAT-ADJOINT-UNIQUENESS -->

> **Formal status — checked (`CategoryTheory.YonedaFundamental`).** Evidence
> `UCAT-ADJOINT-UNIQUENESS` (@stacks[0037], @cisinski[6.1.12],
> @mathlib[CategoryTheory.Adjunction.Unique]). `right_adjoint_unique_iso`
> constructs the canonical Yoneda isomorphism $Gb \cong G'b$ between any two
> right adjoints to $F$, and `right_adjoint_unique_eq_of_univalent` upgrades
> those pointwise isomorphisms to propositional object equality $Gb = G'b$
> whenever $A$ is univalent (`0` axioms).

Uniqueness therefore does not mean that all chosen units and counits are
judgmentally the same. It means that the space of choices has the claimed
truncation once categorical identity has been aligned with the relevant
equivalence.

## 12.7 A Ladder Of Equivalence Notions

The word *equivalence* will be qualified according to the following table.

| Notion | Data or property | What it controls |
| --- | --- | --- |
| carrier equivalence | a `TypeEquiv` between decoded classifiers | elements and identity structure of two carriers |
| ordinary object isomorphism | inverse arrows $x\rightleftarrows y$ inside one category | categorical sameness of two objects at the 1-cell level |
| isomorphism of precategories | a functor that is fully faithful and whose object map is a carrier equivalence | strict invertibility of the whole ordinary presentation |
| categorical equivalence | a functor with a quasi-inverse promoted to coherent adjoint-equivalence data | sameness up to natural isomorphism |
| weak equivalence | fully faithful and merely essentially surjective | property-level ordinary categorical equivalence criterion |
| recursive inverse evidence | a selected arrow with recursively usable inverse evidence | equivalence inside an arbitrary native iterated category |

These rows interact only through explicit theorems. A carrier equivalence
between object types need not preserve homs. An ordinary isomorphism compares
objects in one category, not two entire categories. A categorical equivalence
uses functors and natural isomorphisms. For a particular directed
category, the library can instead ask for a tree of inverse choices.
The comparison with full faithfulness and essential surjectivity
depends on the category and its chosen notion of equivalence.

## 12.8 Full Faithfulness And Essential Surjectivity

For an ordinary functor $F:\mathcal A\to\mathcal B$:

- $F$ is **fully faithful** if every hom map from
  $\operatorname{Hom}_{\mathcal A}(a,a')$ to
  $\operatorname{Hom}_{\mathcal B}(Fa,Fa')$ is an equivalence;
- $F$ is **split essentially surjective** if each $b:\mathcal B$ comes with a
  chosen $a:\mathcal A$ and a chosen isomorphism $Fa\cong b$;
- $F$ is **essentially surjective** if the existence of such $a$ and such an
  isomorphism is merely asserted.

For ordinary precategories, an adjoint equivalence yields full faithfulness
and split essential surjectivity, and those chosen data reconstruct an
adjoint equivalence. Replacing split existence by mere existence gives the
weaker property traditionally called a weak equivalence.

When both sides are univalent categories, full faithfulness makes the type of
possible preimages of an object a proposition. Essential surjectivity can
then be upgraded to a coherent choice, so weak equivalence and categorical
equivalence agree. The same univalence also turns an equivalence into an
isomorphism of the underlying precategory presentations.

<!-- evidence:UCAT-EQUIVALENCE-CRITERIA -->

> **Formal status — checked (`CategoryTheory.YonedaFundamental`).** Evidence
> `UCAT-EQUIVALENCE-CRITERIA` (@stacks[001J], @cisinski[6.3],
> @mathlib[CategoryTheory.Equivalence]). **The Fundamental Theorem of Category
> Theory** is proved with `0` axioms in `ff_and_splitEssSurj_to_catEquiv` (with
> converse faithfulness in `catEquiv_is_faithful`), while soundness control
> `NC-15a` Part 1a (`inclBoolToPoset_not_full`, `inclBoolToPoset_not_catEquiv`)
> proves that the faithful, split essentially surjective inclusion
> $\mathrm{Discrete}(\mathrm{Bool}) \to (0 \le 1)$ fails fullness and therefore
> refutes `CatEquiv1` into `Empty`.

The distinction between split and mere essential surjectivity is constructive,
not bureaucratic. An adjoint equivalence needs data that can be applied; a
mere existence statement deliberately hides its witness. Univalence supplies
the uniqueness needed to recover that data in the ordinary categorical case.

## 12.9 Adjointification

Sometimes one begins with a functor $F$, a proposed inverse $G$, and natural
isomorphisms

$$
GF\cong\mathrm{id}_A,
\qquad
FG\cong\mathrm{id}_B
$$

whose chosen unit and counit do not yet satisfy the triangle equations. In
ordinary category theory, one of the two isomorphisms can be adjusted so that
the triangles hold. This **adjointification** turns equivalence data into an
adjoint equivalence.

The triangles are therefore coherent normalization data, not an arbitrary
extra burden. They make mate transposition inverse in a controlled way and
permit universal cuts to reduce without choosing a fresh proof at every use.

> **Formal status — mathematical development.** Ordinary adjointification is
> part of the 1-categorical theory. The active `Adjunction` relation starts
> with a selected triangle-computing witness; it does not expose a generic
> constructor that adjusts arbitrary quasi-inverse transfors.

## 12.10 Identity Of Ordinary Categories

There is one further univalent step. For ordinary precategories, identity of
the complete precategory structures corresponds to isomorphism of
precategories: a fully faithful functor whose object map is a carrier
equivalence. When the precategories are univalent categories, categorical
equivalence and such isomorphism agree. Consequently identity of ordinary
categories corresponds to equivalence of categories.

Schematically,

$$
(\mathcal A=\mathcal B)
\simeq
(\mathcal A\cong\mathcal B)
\simeq
(\mathcal A\simeq_{\mathrm{cat}}\mathcal B),
$$

with the second comparison restricted to univalent categories. Since the type
of functors has the expected 1-categorical truncation, the type of ordinary
categories is a 2-type.

<!-- evidence:UCAT-CATEGORY-IDENTITY -->

> **Formal status — checked (`CategoryTheory.YonedaFundamental`, `Cat.UnivalentSIP`).**
> Evidence `UCAT-CATEGORY-IDENTITY` (@cisinski[6.3],
> @mathlib[CategoryTheory.Equivalence]). `ff_and_splitEssSurj_to_catEquiv`,
> `univalent_obj_eq_equiv_iso`, and Chapter 15's `SIP.sip_univalent_cat1`
> align isomorphism and categorical equivalence across univalent 1-categories
> (`0` axioms), while native $(\infty, \omega)$-saturation of `StrictCat` stays
> explicitly separated.

## 12.11 What The Active Equivalence Layer Proves

At the object level `IsomorphismWitness.lift` turns two cancellation
paths for a single chosen inverse into a recursive witness. It takes
the forward arrow as an argument.

<!-- evidence:EQUIV-ORDINARY-ISO-LIFT -->

> **Formal status — checked.** Evidence
> `EQUIV-ORDINARY-ISO-LIFT`. The lift is one-way and retains the ordinary
> forward arrow. It does not prove the full-faithful/essentially-surjective
> characterization of functors.

For a functor the [coherent Yoneda calculation](#higher-yoneda)
proves a specific fully faithful embedding. It identifies the map
on a whole Hom and supplies inverse trees. The general recognition
problem for equivalences of weak categories has additional hypotheses.
We can already state it without asking for a judgmental equality
between objects in the classifier.

For every small strict category $C$ and small type $G$,
restriction along the groupoidification unit gives

$$
\operatorname{Hom}_{\mathsf{Grpd}}(\mathsf{Groupoidify}(C),G)
\simeq
\operatorname{Functor}(C,\operatorname{Path}(G)).
$$

The right side is the type of strict functors, including their actions.
Endash uses the trusted HIT paths for the two composites at each input.
`HoTT.Groupoidify` complements this equivalence with source functoriality
(`Groupoidify.map`, `Groupoidify.map_id`, `Groupoidify.map_comp`) and the
reflection adjunction `Groupoidify ⊣ Path` (`Groupoidify.path_reflection_equiv`,
`adjunction_naturality`, `left_triangle`, `right_triangle`).

<!-- evidence:GENERIC-GROUPOIDIFICATION-MAPPING -->

> **Formal status — checked.** Evidence
> `GENERIC-GROUPOIDIFICATION-MAPPING`. Chapter 27 constructs the unit,
> recursor, concrete `WalkingEnd`/`Circle` and `WalkingArrow`/`Unit`
> comparisons, source functoriality `Groupoidify.map`, and the packaged
> `Groupoidify ⊣ Path` adjunction (`0` axioms).

### Why A Mate Needs The Chosen Comparisons

A higher analogue starts with weak functors $F,G$ and reversible
coherent transformations $\eta:1\Rightarrow GF$ and
$\varepsilon:FG\Rightarrow1$. If no triangular compatibility was
specified, the endomorphism
$G(\varepsilon_y)\circ\eta_{Gy}$ can be a nontrivial equivalence.
Call it $d_y$. At this component correct the counit by setting

$$
 \varepsilon'_y=\varepsilon_y\circ F(d_y^{-1}).
$$

The chosen inverse and its higher comparisons matter. After moving
$d_y^{-1}$ past the unit by naturality, the corrected triangle
contains $d_y d_y^{-1}$. The specified cancellation can now be
used. For a directed $k:Fx\to y$ and $u:x\to Gy$ the two
comparison problems have boundaries

$$
 k\Longrightarrow \varepsilon'_y F(u),
 \qquad G(k)\eta_x\Longrightarrow u .
$$

Action by $G$ followed by the corrected triangle carries the first
comparison to the second. In the other direction use the chosen
reverse of the corrected return, remove the reversible component of
$\eta$ on the right and use the coherent naturality of the counit.
All these steps act on the **comparison**, which may itself have no
reverse. This argument gives maps on the two Homs. It leaves the
two inverse laws as a further question. It also explains why an
independent choice of two transposed comparisons cannot be declared
equal simply because their endpoints match.

> **Formal status — mathematical development.** This discussion
> distinguishes a componentwise correction from a globally coherent
> adjunction on weak categories. The small adjunction of Section 12.1
> assumes its component triangles from the outset.

## 12.12 The General Recognition Problem

A higher fully-faithful functor should compare whole hom-categories, then the
homs between their arrows, and so on. A higher essential-surjectivity
condition should specify which equivalence witnesses inhabit its fibres and
whether their evidence is propositional. Turning those conditions into a
native adjoint equivalence would require:

- iterable hom-equivalence packages;
- a coherent object-level essential-surjectivity interface;
- natural unit and counit transfors with full off-diagonal action;
- triangle coherence at every retained level;
- a chosen relationship with object identity or saturation.

> **Formal status — research boundary.** The missing result is a native
> fully-faithful-plus-essentially-surjective characterization compatible with
> `Chosen.Equivalence`, `Functor_cat`, and higher transfors. Ordinary HoTT
> equivalence theorems are used only in their stated 1-categorical
> specialization.

The next chapter begins where the ordinary and native stories already meet:
representable homs. Yoneda explains why their maps are controlled by elements;
the checked co-Yoneda cut then gives that explanation a directed
profunctorial computation.
