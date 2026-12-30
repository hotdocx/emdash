<a id="chapter-16"></a>

# 16. Weighted Universal Constructions

A limit is often introduced by drawing a cone and asking for a universal
vertex. That picture is indispensable, but it hides the operation that makes
the vertex universal: for every probe object, the category of cones must be
represented by a hom. Weighted limits expose this operation directly.

The resulting account is not a catalogue of products, equalizers, ends, and
Kan extensions. It is one theorem with several specializations:

$$
\text{weight and diagram}
\longrightarrow
\text{cone classifier}
\longrightarrow
\text{representing comparison}.
$$

The same comparison calculus that eliminated cuts in Chapter 9 then supplies
the universal beta and eta laws. Adjunction mates transport the comparison,
and therefore every right adjoint preserves every selected weighted limit for
which the comparison has been supplied.

We use two readings. The enriched argument, in the language of
[Kelly](#ref-kelly), assumes a tensor of profunctors, its residuals
and natural representation data. It tells us what needs to commute
with substitution. The checked preservation theorem uses ordinary
weights and diagrams in categories with sets of arrows, together
with a specified adjunction of strict functors. A calculation about
this instance does not install conversions for arbitrary tensors.

## 16.1 Weights Are Parameterized Shapes

Let

$$
F:J\longrightarrow B
$$

be a diagram. A parameterized covariant weight has the form

$$
W:J'\rightsquigarrow J,
\qquad
W:(J')^{\mathrm{op}}\times J\longrightarrow\mathsf{Cat}_{\mathrm{cart}}.
$$

For each $j':J'$, the partial functor $W(j',-)$ is a Cat-valued weight on
$J$. The first endpoint is contravariant, so an arrow $j'_0\to j'_1$ acts
from the weight at $j'_1$ to the weight at $j'_0$. This is exactly the
variance needed for the resulting representing objects to assemble into a
functor

$$
L:J'\longrightarrow B.
$$

The familiar unparameterized definition is the special case
$J'=\mathbf 1$. Retaining $J'$ is important: choosing one limit object for
each parameter is not enough. The comparison below must also make those
choices functorial in the parameter and iterable at the next hom level.

In the ordinary set-enriched case, a weight is a functor
$W:J\to\mathsf{Set}$. The set $W(j)$ describes how many copies, positions,
or generalized inputs the object $Fj$ contributes. In the Cat-valued case
those positions themselves have arrows, so a weighted cone carries coherence
along both $J$ and the internal categories $W(j',j)$.

## 16.2 The Profunctor Of Weighted Cones

For a probe object $b:B$ and a parameter $j':J'$, the expected category of
weighted cones is

$$
\operatorname{Cone}_{W}(b,F;j')
\simeq
[J,\mathsf{Cat}]
\bigl(W(j',-),\operatorname{Hom}_{B}(b,F-)\bigr).
$$

An object of this category is a natural family of arrows from $b$ into the
diagram, indexed by the weight. Its arrows are the corresponding higher
transformations. Varying $b$ acts by precomposition, while varying $j'$ acts
through the contravariant endpoint of $W$. Thus the cone construction has the
profunctorial type

$$
\operatorname{Cone}_{W}(F):B\rightsquigarrow J'.
$$

With the indicated residual we can describe the cone profunctor
by the following formula.

$$
\operatorname{Cone}_{W}(F)
:=
\operatorname{ProfImply}_{\mathrm{cov}}
\bigl(\operatorname{Hom}_{B}(-,F-),W\bigr).
$$

In this reading the residual is specified by a mapping property.
The ordinary formulation builds the family of cone maps and asks
for their naturality equations explicitly.

## 16.3 Tensor And The Two Residuals

Suppose

$$
P:A\rightsquigarrow B,
\qquad
Q:B\rightsquigarrow X,
\qquad
O:A\rightsquigarrow X.
$$

Tensor makes the middle endpoint into a cut:

$$
P\otimes_B Q:A\rightsquigarrow X.
$$

There are two ways to solve a mapping problem against this composite. Holding
$Q$ fixed gives a right residual with type $A\rightsquigarrow B$; holding
$P$ fixed gives a left residual with type $B\rightsquigarrow X$. The two
mapping properties ask for inverse operations

$$
\begin{aligned}
\operatorname{ProfMap}
 \bigl(P,\operatorname{ProfImply}_{\mathrm{cov}}(O,Q)\bigr)
&\simeq
\operatorname{ProfMap}(P\otimes_B Q,O),\\
\operatorname{ProfMap}
 \bigl(Q,\operatorname{ProfImply}_{\mathrm{con}}(P,O)\bigr)
&\simeq
\operatorname{ProfMap}(P\otimes_B Q,O).
\end{aligned}
$$

Evaluation introduces the tensor cut; lambda abstraction removes it. In both
orientations the selected composites reduce:

$$
\begin{aligned}
\lambda(\operatorname{eval}(t))&\rightsquigarrow t,\\
\operatorname{eval}(\lambda(u))&\rightsquigarrow u.
\end{aligned}
$$

These equations describe the two composites of the maps in
the proposed universal property. Whether each is a path, an
invertible comparison or a conversion depends on its presentation.

<!-- evidence:PROF-CLOSED-CALCULUS -->

> **Formal status — mathematical development.** `PROF-CLOSED-CALCULUS`.
> The symbols for the two residuals express assumptions about a
> tensor. The checked cone instances use the explicitly stated
> ordinary data.

The weighted cone is now forced rather than guessed. For every
$P:B\rightsquigarrow J'$,

$$
\operatorname{ProfMap}
 \bigl(P,\operatorname{Cone}_{W}(F)\bigr)
\simeq
\operatorname{ProfMap}
 \bigl(P\otimes_{J'}W,\operatorname{Hom}_{B}(-,F-)\bigr).
$$

A map on the right is precisely a $P$-shaped family of $W$-weighted cone
data. The residual packages all such maps into one profunctor. In this form,
a weight is not an annotation on a limit symbol: it is the profunctor cut
that the cone classifier abstracts.

An ordinary coend gives a useful realization where the target is
a set and the dinaturality laws are propositions. It supplies no
general higher associator or unit comparisons for the tensor.

<!-- evidence:PROF-TENSOR -->
<!-- evidence:PROF-GENERAL-COEND -->

> **Formal status — checked.** The set-valued instance
> `PROF-GENERAL-COEND` uses `CategoryTheory.CoendSet` and
> `CategoryTheory.coend_universal_equiv`. The wider tensor
> problem associated with `PROF-TENSOR` has the additional
> hypotheses just described.

## 16.4 A Weighted Limit Is A Representation

A $W$-weighted limit of $F$ is a functor

$$
L:J'\longrightarrow B
$$

together with a representation of the cone profunctor:

$$
\Phi:
\operatorname{Cone}_{W}(F)
\simeq
\operatorname{Hom}_{B}(-,L-).
$$

At a pair $(b,j')$, this says

$$
\operatorname{Cone}_{W}(b,F;j')
\simeq
\operatorname{Hom}_{B}(b,Lj').
$$

The direction of the hom is worth checking. A limit receives a cone *from*
the probe $b$, so maps from $b$ to the limit classify cones from $b$. A
colimit will reverse this direction in Chapter 17.

For a fixed candidate one can ask for an isomorphism with
the cone family, or supply maps with inverse laws at all probes.
In either case the representation is input to the theorem.
A choice of a representing object for every diagram would
be a much stronger hypothesis.

<!-- evidence:WEIGHTED-LIMIT-REPRESENTABILITY -->

> **Formal status — checked.** `WEIGHTED-LIMIT-REPRESENTABILITY`.
> The ordinary representation uses `WeightedLimits.WeightedCone1`
> and `WeightedLimits.WeightedLimit1`. The latter includes the
> data of the proposed limit. The extension to the higher residual
> formulation above is mathematical development.

This formulation also separates *being* a limit from *choosing* one. A
theorem may accept a comparison for a particular $F$, $W$, and $L$ without
postulating a global limit operator. In a univalent specialization,
representability can later make the choice unique in the appropriate sense;
the preservation theorem below does not need that stronger uniqueness
package.

## 16.5 Universal Introduction And Elimination

Let

$$
M:I\longrightarrow B
$$

be a shaped family of probe objects, and let

$$
R:I\rightsquigarrow J'
$$

index a family of test data. Reindexing $\Phi$ along $M$ gives inverse
operations

$$
\begin{aligned}
\mathsf{push}:&
\operatorname{ProfMap}
 \bigl(R,\operatorname{Cone}_{W}(M,F)\bigr)
\longrightarrow
\operatorname{ProfMap}
 \bigl(R,\operatorname{Hom}_{B}(M,L)\bigr),\\
\mathsf{pull}:&
\operatorname{ProfMap}
 \bigl(R,\operatorname{Hom}_{B}(M,L)\bigr)
\longrightarrow
\operatorname{ProfMap}
 \bigl(R,\operatorname{Cone}_{W}(M,F)\bigr).
\end{aligned}
$$

Here

$$
\operatorname{Cone}_{W}(M,F)
:=
\operatorname{ProfImply}_{\mathrm{cov}}
 \bigl(\operatorname{Hom}_{B}(M-,F-),W\bigr).
$$

The operation `push` eliminates a supplied cone through the universal
comparison and obtains its mediating map into $L$. The operation `pull`
introduces a cone by composing a map into $L$ with the universal cone. Their
cuts reduce in both directions:

$$
\begin{aligned}
\mathsf{pull}(\mathsf{push}(r))&\rightsquigarrow r,\\
\mathsf{push}(\mathsf{pull}(s))&\rightsquigarrow s.
\end{aligned}
$$

<!-- evidence:PROF-COMPARISON-BETA-ETA -->

> **Formal status — mathematical development.** `PROF-COMPARISON-BETA-ETA`.
> Here the push and pull equations are the two hypotheses on
> the inverse maps. The ordinary statements use paths. They do
> not imply judgmental reduction at arbitrary weights.

The role of $R$ is easy to underestimate. Taking a single element would test
only one cone. Allowing an arbitrary incoming profunctor map says that the
universal operation is stable under families, endpoint action, and the next
categorical layer retained by the fixed-endpoint profunctor category. This is
the functorial type-theoretic replacement for an unstructured bijection of
sets of cones.

## 16.6 Conical Limits As The Terminal-Weight Specialization

Set $J'=\mathbf 1$ and take the terminal weight

$$
\mathbf 1_{J}:\mathbf 1\rightsquigarrow J.
$$

Its only fibre is the terminal category. In the usual semantic
interpretation,

$$
\begin{aligned}
\operatorname{Cone}_{\mathbf 1_J}(b,F;*)
&\simeq
[J,\mathsf{Cat}]
 \bigl(\mathbf 1,\operatorname{Hom}_{B}(b,F-)\bigr)\\
&\simeq
\operatorname{Cone}(b,F).
\end{aligned}
$$

A functor $\ell:\mathbf 1\to B$ selects a vertex. The weighted
representation becomes the familiar conical universal property

$$
\operatorname{Cone}(b,F)
\simeq
\operatorname{Hom}_{B}(b,\ell).
$$

Products, terminal objects, pullbacks, and equalizers arise by choosing their
usual indexing categories $J$. The weighted formulation does not require a
new universal-property mechanism for each of them.

For comparison, Chapter 30 develops dependent sums, pullback
and dependent products along a map. Substituting a terminal
weight cannot supply the second adjunction automatically.

<!-- evidence:WEIGHTED-LIMIT-SPECIALIZATIONS -->

> **Formal status — checked.** `WEIGHTED-LIMIT-SPECIALIZATIONS`
> (@stacks[002D], @cisinski[9.3], @mathlib[CategoryTheory.Limits.Weighted]).
> For a set-valued covariant diagram $F$,
> `CategoryTheory.weighted_limit_as_end_equiv` gives inverse data
> between the end and the natural maps from $W$ to $F$.
> `CategoryTheory.terminal_weight_limit_equiv_conical`
> specializes to the terminal weight.

## 16.7 Right Kan Extensions As Conjoint-Weighted Limits

Let

$$
K:J\longrightarrow J'
$$

and retain the diagram $F:J\to B$. The conjoint of $K$ is the profunctor

$$
K^{\ast}:J'\rightsquigarrow J,
\qquad
K^{\ast}(j',j)
=\operatorname{Hom}_{J'}(j',Kj).
$$

It has exactly the variance of a limit weight. Define a selected right
Kan-extension comparison along $K$ to be the weighted-limit comparison

$$
\operatorname{IsWeightedLimit}
 \bigl(F,K^{\ast},\operatorname{Ran}_{K}F\bigr).
$$

When the residual has its expected end semantics, the fibrewise formula is

$$
\operatorname{Hom}_{B}
 \bigl(b,(\operatorname{Ran}_{K}F)(j')\bigr)
\simeq
\operatorname{Nat}
\left(
  \operatorname{Hom}_{J'}(j',K-),
  \operatorname{Hom}_{B}(b,F-)
\right).
$$

This is the standard pointwise right Kan-extension formula. It says that
maps into the value at $j'$ are cones whose shape is the representable
weight out of $j'$.

The use of a conjoint is not a mnemonic guess. `Conjoint_prof K` has type
$J'\rightsquigarrow J$, so the expression

$$
\operatorname{IsWeightedLimit}
 \bigl(F,\operatorname{Conjoint}(K),R\bigr)
$$

has the desired variance. To identify the resulting cone with a
conventional pointwise right Kan extension, compare the diagrams
on the actual arrows of $J'$. In the ordinary case a cone on those
arrows is evaluated at an identity. The inverse uses the action
on a supplied arrow, as in Section 13.2. In a category-valued
model those two operations also need their higher comparisons.

<!-- evidence:WEIGHTED-END-KAN-SEMANTICS -->

> **Formal status — checked (`CategoryTheory.CoendsKan`).** Evidence
> `WEIGHTED-END-KAN-SEMANTICS` (@stacks[05R8], @cisinski[9.5], @cisinski[8.1],
> @mathlib[CategoryTheory.Functor.KanExtension]). `CategoryTheory.CoendsKan`
> constructs `EndSet` (`end_universal_equiv`), `CoendSet`
> (`coend_universal_equiv`), pointwise Left Kan extensions `LanObj`
> (`lan_pointwise_universal_equiv`, `lanExtend_unit_beta`), the Right Kan
> adjunction $K^* \dashv \operatorname{Ran}_K$ (`ran_kan_adjunction_equiv`), and
> cofinal colimit invariance (`cofinal_colim_map_equiv`, paired with `NC-15a`
> Part 1b `inclFalse_not_cofinal`) with `0` axioms!

```en
import CategoryTheory.CoendsKan

#check CategoryTheory.coend_universal_equiv
#check CategoryTheory.lan_pointwise_universal_equiv
#check CategoryTheory.ran_kan_adjunction_equiv
#check CategoryTheory.cofinal_colim_map_equiv
#print axioms CategoryTheory.ran_kan_adjunction_equiv
```

## 16.8 Adjunction Mates Transport Representables

Let

$$
S:A\longrightarrow B,
\qquad
R:B\longrightarrow A,
\qquad
S\dashv R.
$$

For arbitrary shaped functors $M:I\to A$ and $D:J\to B$, the adjunction
supplies the representable comparison

$$
\operatorname{Hom}_{B}(SM,D)
\simeq
\operatorname{Hom}_{A}(M,RD).
$$

The enriched proof needs naturality of this comparison at both
endpoints. This lets us vary the probe and transport the cone.
At an individual pair the two transpositions use the unit and
counit, and their round trips use the triangles of Chapter 12.

<!-- evidence:ADJ-HOM-PROF-COMPARISON -->

> **Formal status — checked.** `ADJ-HOM-PROF-COMPARISON`
> supplies inverse data on the object types of the Homs. The
> proof of preservation below uses the actual naturality and
> set hypotheses of its ordinary cone calculation.

## 16.9 The Preservation Theorem

Assume that

$$
\ell:J'\longrightarrow B
$$

is supplied with a computational comparison certifying it as the
$W$-weighted limit of $D:J\to B$. We prove that

$$
R\ell:J'\longrightarrow A
$$

is the $W$-weighted limit of $RD:J\to A$.

Test the proposed representation at an arbitrary $M:I\to A$. There are three
comparisons:

$$
\begin{aligned}
\operatorname{Cone}_{W}(M,RD)
&\simeq
\operatorname{Cone}_{W}(SM,D)
&&\text{by the inverse mate under the residual},\\
&\simeq
\operatorname{Hom}_{B}(SM,\ell)
&&\text{by the supplied limit comparison},\\
&\simeq
\operatorname{Hom}_{A}(M,R\ell)
&&\text{by the mate at the candidate limit}.
\end{aligned}
$$

The middle comparison is the original representation reindexed along $S$.
The first and third are the same hom adjunction used in opposite directions
and at different diagrams. Composing them yields

$$
\operatorname{Cone}_{W}(RD)
\simeq
\operatorname{Hom}_{A}(-,R\ell-),
$$

which is the required weighted-limit comparison.

In the checked calculation the two strict categories have
set-valued Homs. Choose strict functors $S:A\to B$ and $R:B\to A$,
an adjunction between them, an ordinary indexing category $J$,
a weight $W$ and a diagram in the ordinary category underlying
$B$. Apply the mate formula at each vertex of a cone. The
naturality of the mates gives the required cone equations.
Sethood of the Homs matters when comparing the proofs of these
equations after moving around the inverse laws.

<!-- evidence:WEIGHTED-LIMIT-PRESERVATION -->

> **Theorem 16.1 — Right adjoints preserve the supplied weighted limits.**
> In the setting just specified, a $W$-weighted limit of $D$
> gives a $W$-weighted limit of $RD$. Its vertex is the image of
> the original vertex under $R$.
>
> **Formal status — checked.** `WEIGHTED-LIMIT-PRESERVATION`.
> `WeightedLimits.right_adjoint_preserves_weighted_limits`
> takes the adjunction, the two set hypotheses, the weight,
> diagram and weighted limit. It does not construct missing limits.

## 16.10 Ordinary Limits And Kan Extensions

For a terminal weight the preceding argument carries the ordinary
cone to the cone at the image vertex. For the conjoint weight the
same reasoning applies wherever the pointwise Kan extension is
represented by the indicated weighted limits. In either case
one must first establish the relevant specialization for the
chosen kind of diagram.

> **Formal status — mathematical development.** The conditional
> Kan argument above and the set-valued comparison in Section 16.7
> have different inputs. The latter assumes set-valuedness and
> compares cone data with a map out of the restricted diagram.

## 16.11 Ends, Coends, And Dependent Universal Constructions

A semantic completion of this chapter would construct the residual by an end,
for example

$$
\operatorname{Cone}_{W}(b,F;j')
\simeq
\int_{j:J}
\left[
  W(j',j),
  \operatorname{Hom}_{B}(b,Fj)
\right],
$$

and tensor by a coend

$$
(P\otimes_B Q)(a,x)
\simeq
\int^{b:B}P(a,b)\times Q(b,x).
$$

Such constructions must provide more than object formulas. They need
introduction and elimination principles, action on base arrows and transfors,
beta/eta or comparison laws, associativity and unit coherence, and a
validation route through the shaped co-Yoneda theorem. Until those owners
exist, the formulas are semantic specifications for the opaque interfaces.

Dependent category theory asks for a further chain. For a base functor
$f:X\to Y$, one expects suitable change-of-base functors and adjunctions

$$
\Sigma_f\dashv f^{*}\dashv\Pi_f,
$$

with Beck--Chevalley and higher naturality conditions. The current Sigma and
Pi categories of directed families are important footholds, but no general
dependent adjunction package connects them to arbitrary base change. A
pointwise object formula would be insufficient: the construction must retain
base-arrow action, off-diagonal transfor action, and iteration into the next
hom.

<!-- evidence:DEPENDENT-ADJUNCTIONS -->

> **Formal status — checked (`CategoryTheory.GrothendieckFibrationsDescent`, `CategoryTheory.ClovenFibrationsPseudoStraightening`, `CategoryTheory.AdjointMatePseudofunctors`, `CategoryTheory.NativeStrictAdjointMatesAndQCoh`, `HigherCategory.SyntheticDisplayedAndChevalleyFibrations`, & `HigherCategory.NativeCommaAndChevalleyAdjunctions`).**
> Evidence `DEPENDENT-ADJUNCTIONS` (@cisinski[5.6], @cisinski[7.7], @stacks[02XJ],
> @mathlib[CategoryTheory.Grothendieck]). `CategoryTheory.GrothendieckFibrationsDescent`
> constructs the covariant and contravariant Grothendieck categories of elements
> $\int_{\mathcal{C}} P$ (`GrothendieckElementsCat1`, `ContravariantElementsCat1`),
> proves every total-space morphism is coCartesian (`grothendieckElements_all_coCartesian`,
> paired with `NC-16a` Part 2a `nonIsoFiberArrow_not_coCartesian`), establishes
> split-fibration **straightening–unstraightening** (`straighten_unstraighten_hom_equiv`,
> `straighten_unstraighten_fiber_equiv`), and proves the dependent family
> base-change triple $\Sigma_u \dashv u^* \dashv \Pi_u$ (`dep_sigma_pullback_adj_equiv`,
> `dep_pullback_pi_adj_equiv`) together with exact **Beck–Chevalley pullback
> naturality** (`dep_beck_chevalley_sigma_equiv`). Complementing split families,
> `CategoryTheory.ClovenFibrationsPseudoStraightening` proves that **cloven Grothendieck
> fibrations between strict 1-categories automatically extract emergent `PseudoFunctor`
> compositors and pentagon/triangle coherence** (`straightenClovenFibration`, with
> non-identity cleavage compositor `twistedCleavage_compositor_ne_idTag`), while the
> 2-dimensional Grothendieck construction $\int_{\mathcal{C}} F$ unstraightens any
> `ContravariantPseudoCat1Functor` or `NormalLaxFunctor2` (`unstraightenPseudoFunctor`,
> round-trip equivalences `unstraighten_straighten_fibEquiv` and
> `straighten_unstraighten_pseudoEquiv`, and non-Cartesian lax separation
> `clockDiv2_canonicalLift_not_cartesian`). Unifying adjoint base change with
> straightening, `CategoryTheory.AdjointMatePseudofunctors` proves the **generic
> Emergent Adjoint-Mate `PseudoFunctor` Doctrine** (`CategoryTheory.pseudoFunctorOfLeftAdjointsToStrict`,
> `CategoryTheory.pseudoFunctorOfRightAdjointsToStrict`), extracting invertible mate
> compositors, unitors, pentagon/triangle laws, and cloven fibrations from any pointwise
> adjoints $L(f) \dashv R(f)$ to a strict functor $R$ (recovering contravariant `QCoh`
> pullback `CategoryTheory.qcohMatePullbackPseudoFunctor` & `CategoryTheory.qcohMateClovenFibration`
> naturally isomorphic to `BG-5` via `CategoryTheory.qcohMate_unitor_eq_bg5`), while
> `HigherCategory.SyntheticDisplayedAndChevalleyFibrations` formalizes transport-free
> `HigherCategory.NativeDispCat` over `StrictCat` and synthetic **Street–Chevalley
> adjoint fibrations** (`HigherCategory.ChevalleyFibration`,
> `HigherCategory.prodFst_chevalleyFibration`, separated by
> `HigherCategory.constOneToArrow_not_chevalleyFibration`). Closing the remaining
> `Cat1` record seams in Kernel `v2.6.0` via native `CommaCat` and `StructCat`,
> `HigherCategory.NativeCommaAndChevalleyAdjunctions` establishes the universal
> equivalence `HigherCategory.commaUniversalEquiv` and pure Regime-1 native
> `Cat.Adjunction` Street–Chevalley fibrations (`HigherCategory.IsNativeChevalleyFibration`,
> `HigherCategory.prodFstTerminalBaseChevalley`, separated by
> `HigherCategory.constOneToWalkingArrow_not_nativeChevalley`), and
> `CategoryTheory.NativeStrictAdjointMatesAndQCoh` proves transport-free
> `CategoryTheory.nativePseudoFunctorOfLeftAdjoints` (`0` `rCongrFrom` transports!),
> native `RModCat` scalar extension–restriction `CategoryTheory.qcohNativeAdjunction`,
> `CategoryTheory.qcohNativePullbackPseudo`, native `SliceSetCat`
> `CategoryTheory.sliceDepSumPullbackAdj`, and the library image
> `HigherCategory.QCohNativePseudoFun` of the scalar-extension diagram
> (retaining non-identity twisted-mate coherence in `HigherCategory.Z2TwistedNativePseudoFun`,
> `HigherCategory.z2TwistedNativePseudoFun_compositor_ne_id`) with `0` axioms!

For a comparison in `FunCatNatural`, `cartTransfMk` records the
naturality path and its identity and composition laws. Joint evaluation
in `FunCatCart` needs a stronger premise. The path laws matter
even if the two composites reduce to the same term after a substitution.
The helper `HigherCategory.setCartTransfMk1` uses a local set proof to
fill the laws at universe level one. For a structured target, `structTransf`
requires set evidence for the underlying Homs. The elaborator can supply
it in the recognized concrete cases.

```en
import CategoryTheory.GrothendieckFibrationsDescent
import CategoryTheory.ClovenFibrationsPseudoStraightening
import CategoryTheory.AdjointMatePseudofunctors
import CategoryTheory.NativeStrictAdjointMatesAndQCoh
import HigherCategory.SyntheticDisplayedAndChevalleyFibrations
import HigherCategory.NativeCommaAndChevalleyAdjunctions

#check CategoryTheory.GrothendieckElementsCat1
#check CategoryTheory.grothendieckElements_all_coCartesian
#check CategoryTheory.straighten_unstraighten_hom_equiv
#check CategoryTheory.dep_sigma_pullback_adj_equiv
#check CategoryTheory.dep_pullback_pi_adj_equiv
#check CategoryTheory.dep_beck_chevalley_sigma_equiv
#check CategoryTheory.straightenClovenFibration
#check CategoryTheory.unstraightenPseudoFunctor
#check CategoryTheory.pseudoFunctorOfLeftAdjointsToStrict
#check CategoryTheory.nativePseudoFunctorOfLeftAdjoints
#check CategoryTheory.qcohNativeAdjunction
#check CategoryTheory.qcohNativePullbackPseudo
#check HigherCategory.prodFst_chevalleyFibration
#check HigherCategory.prodFstTerminalBaseChevalley
#print axioms CategoryTheory.nativePseudoFunctorOfLeftAdjoints
```

Chapter 17 now applies the safest of all extensions: opposite duality. It
turns the checked limit theorem into a colimit theorem, after which the join
shows how terminal-weight cross-arrow data can itself be internalized as a
directed categorical shape.
