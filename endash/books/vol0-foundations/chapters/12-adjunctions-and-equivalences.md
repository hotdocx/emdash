<a id="chapter-12"></a>

# 12. Adjunctions And Equivalences

An adjunction is the first universal construction in which the cut calculus
becomes a theorem about a chosen relationship between two functors. It can be
presented by a unit and counit, by a natural equivalence of homs, or by
representability. These presentations explain one another, but they should
not be collapsed before their hypotheses and equality modes have been stated.

Equivalence requires the same care. Carrier equivalence, isomorphism of two
objects, equivalence of ordinary categories, and native omega-equivalence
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

The active `Adjunction` classifier keeps $F$ and $G$ as indices. Its
`unit_adj_transf` and `counit_adj_transf` observations are stable
computational heads. This matters: triangle computation is attached to the
selected adjunction witness, not to every pair of transformations having the
same displayed types.

The direct-TypeScript authoring layer can package already declared
$F$, $G$, $\eta$, and $\varepsilon$—or a counit and whole natural hom
transpose—as an indexed witness with proof-time agreements. It expands into
ordinary logical-framework declarations: no new adjunction notion and no
runtime alias. [Appendix G.5](#appendix-formal-presentation-g5) places this
convenience at its precise trust boundary.

## 12.2 The Triangle Cuts

The checked equations are stronger than the diagonal component formulas.
Take

$$
g:X\to X',
\qquad
f:FX'\to Y.
$$

The left triangle cut is

$$
\varepsilon[f]\circ F[\eta[g]]
\rightsquigarrow
f\circ F[g].
$$

Both sides are arrows $FX\to Y$. The unit moves $g$ into the $GF$ boundary,
the functor $F$ acts on that off-diagonal component, and the counit removes the
resulting $FG$ detour.

Dually, for

$$
f:X\to GY',
\qquad
g:Y'\to Y,
$$

the right triangle cut is

$$
G[\varepsilon[g]]\circ\eta[f]
\rightsquigarrow
G[g]\circ f.
$$

Both sides are arrows $X\to GY$. Setting $f$ and $g$ to suitable identities
recovers the familiar pointwise triangle identities. Retaining arbitrary
$f$ and $g$ exhibits the naturality and higher action consumed by the cut.

<!-- evidence:ADJ-TRIANGLE-CUTS -->

> **Formal status — checked.** Evidence `ADJ-TRIANGLE-CUTS`. The indexed
> owner is `Adjunction`; `unit_adj_transf` and
> `counit_adj_transf` expose the rigid observations that trigger both
> runtime reductions.

These are the chapter's central checked computations. They illustrate the
general policy from Chapter 9: a universal detour reduces only at the
universal construction that owns it.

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

In the active interface, let $M:I\to A$ and $H:K\to B$ be arbitrary probes.
The reindexed comparison has the profunctor form

$$
\operatorname{Hom}_B(FM,H)
\simeq
\operatorname{Hom}_A(M,GH).
$$

The endpoints $I$ and $K$ remain variable, so naturality in both arguments is
part of the comparison. Maps into either side can be pushed across the
adjunction and pulled back, with beta and eta computation supplied by the
generic comparison owner.

<!-- evidence:ADJ-HOM-PROF-COMPARISON -->

> **Formal status — checked.** Evidence
> `ADJ-HOM-PROF-COMPARISON`.
> `Adjunction_hom_prof_comparison` is the binary representable
> comparison, and `Adjunction_hom_prof_comparison_along` reindexes it
> along arbitrary probes. Its push/pull beta and eta laws are inherited from
> `ProfComparison`; no second adjunction-specific cancellation calculus is
> added.

The component formulas above are the mathematical reading of this package.
The stable runtime owner is the profunctor comparison, not a global rewrite
that expands every mate into a unit/counit composite.

### Constructing An Ordinary Adjunction From Whole Hom Data

Suppose A and B are ordinary categories and the original F and G are supplied
with a whole natural comparison

```text
i : Hom_B(F−,−) ≅ Hom_A(−,G−).
```

The comparison includes both selected maps and their inverse laws. Its
naturality already varies both endpoints. The internal construction takes
identity images and obtains whole transformations

```text
η : id_A ⇒ G∘F,             ε : F∘G ⇒ id_B,
η_a = i_(a,Fa)(id_Fa),      ε_b = i⁻¹_(Gb,b)(id_Gb).
```

The native Hom action and its graph carry these components together as
transformations. Their nonidentity action is inherited from the original
comparison. Native naturality and the same selected inverse give both triangle
laws, including whole modifications and ordinary equality observations.
Callers supply the whole comparison; the construction supplies its unit,
counit and laws without additional naturality-square inputs.

<!-- evidence:ORDINARY-HOM-COMPARISON-DATA -->

> **Formal status — checked.** Evidence `ORDINARY-HOM-COMPARISON-DATA`.
> The whole η/ε constructions, component and action laws, and both whole
> triangle laws are definitions. They retain the ordinary guards and the
> original comparison and inverse.

Write make_adjunction(i) for the separate ordinary introduction rule:

```text
make_adjunction(i) : Adjunction(F,G)
```

This is one explicit structural constructor into the existing indexed classifier.
Its Hom comparison agrees with i at proof time. Scoped views expose the same
agreement for the selected maps, components and applications, while the
canonical computation heads retain the triangle cuts from Section 12.2.
Whole agreement between the native unit/counit and the constructed η/ε is
derived through the existing mate formulas and ordinary modifications.

<!-- evidence:ORDINARY-ADJUNCTION-INTRODUCTION -->

> **Formal status — checked interface.** Evidence
> `ORDINARY-ADJUNCTION-INTRODUCTION`. The constructor
> `one_cat_adjunction_from_hom_comparison` is declared; its input
> and whole unit/counit agreement laws are derived. Seven scoped unification
> views preserve the existing runtime heads. The reviewer checks both Došen
> rectangles, both mate directions, and use on whole functor families.

This introduction supplies a witness from already available whole data. An
existing structural adjunction can be replaced by it only when that input
comparison can itself be constructed independently. The postcomposition lift
below remains an explicit structural operation.

### Adjunctions On Whole Functor Families

Let F:R→L and G:L→R be a chosen adjoint pair, F⊣G. For a parameter category
B, postcomposition gives functors between the categories of B-indexed families.
In the ordinary-target presentation they again form an adjunction:

(F∘−) ⊣ (G∘−).

For A:B→R and D:B→L, a whole transformation F∘A⇒D therefore has a mate
A⇒G∘D. The unit at A is the original unit whiskered by A; the counit at D
is the original counit whiskered by D. The same Hom comparison supplies both
mate directions and their inverse computation. Naturality in the B-variable
belongs to these whole transformations, so a caller supplies no separate
family of naturality-square proofs.

The current interface retains the original F and G and explicitly requires
R and L to be ordinary categories. It declares the postcomposition adjunction
lift and the ordinary functor-category profile as structural operations. It
does not claim to construct those operations from the older pointwise β rules.
This distinction applies even when a mathematical adjunction is familiar:
the checked computational presentation includes selected action and cuts.

<!-- evidence:ORDINARY-ADJUNCTION-FAMILIES -->

> **Formal status — checked interface.** Evidence
> `ORDINARY-ADJUNCTION-FAMILIES`. The structural owners are
> `one_cat_postcomp_adjunction` and `one_cat_functor_category`.
> Whole mate functors and their observations are derived from that data.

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

The first removes a unit followed by elimination. The second combines two
successive extensions into one smaller extension cut. Their orientation is
part of the computational presentation: the right-hand side retains one
triangular owner rather than expanding both extensions into multiplication and
functor action.

The standard multiplication component also compiles into this language:

$$
\mu_X\rightsquigarrow
(\operatorname{id}_{TX})^*.
\tag{12.4}
$$

This monad calculus lives in the ambient category $A$. An explicit Kleisli
category would package objects and Kleisli composition as a separate
construction. It is not needed for the reductions (12.3), and the active
interface does not introduce one merely to rename ordinary composition with
extension.

For the adjunction-generated instance, the canonical monad unit computes at
runtime. The adjunction unit is also a proof-time usability endpoint for that
same declaration. Multiplication computes to $G\varepsilon F$, while its
component-first extension normal form and whole-first semantic component are
joined by a non-opaque equality path. These are two presentations of one
selected multiplication, not parallel monad structures.

<!-- evidence:MONAD-TRIANGULAR-COMPUTATION -->

> **Formal status — checked.** Evidence
> `MONAD-TRIANGULAR-COMPUTATION`. A selected monad has whole unit,
> multiplication, and extension owners; the two ambient cuts (12.3) and the
> multiplication-component bridge compute. `adjunction_monad` constructs the
> selected instance with runtime unit and transparent $G\varepsilon F$
> multiplication semantics. Free-monad syntax, a global commuting decision
> procedure, and an explicit Kleisli category are not claimed.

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
| native omega-equivalence | a selected arrow with recursively usable inverse evidence | equivalence inside an arbitrary native iterated category |

These rows interact only through explicit theorems. A carrier equivalence
between object types need not preserve homs. An ordinary isomorphism compares
objects in one category, not two entire categories. A categorical equivalence
uses functors and natural isomorphisms. Native omega-equivalence can be
applied to objects of `Cat_cat`, but its recursive equality-valued
interface is not definitionally the HoTT package of fully faithful and
essentially surjective data.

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

At the object level, the active code packages carrier equivalence and native
omega-equivalence separately. It also lifts ordinary isomorphism evidence to
native omega-equivalence evidence.

<!-- evidence:EQUIV-ORDINARY-ISO-LIFT -->

> **Formal status — checked.** Evidence
> `EQUIV-ORDINARY-ISO-LIFT`. The lift is one-way and retains the ordinary
> forward arrow. It does not prove the full-faithful/essentially-surjective
> characterization of functors.

At the functor level, an adjunction has checked triangle cuts and a checked
binary representable comparison. These facts are sufficient for the later
weighted-limit preservation theorem. They are not yet a complete native
theory of categorical equivalence.

There is also an important mapping equivalence whose source-functorial
packaging is not yet an adjunction. For every category $C$ and groupoid $G$,
restriction along the groupoidification unit gives

$$
\operatorname{Hom}_{\mathsf{Grpd}}(\mathsf{Groupoidify}(C),G)
\simeq
\operatorname{Functor}(C,\operatorname{Path}(G)).
$$

The forward and inverse operations are whole functors and satisfy whole
beta/eta comparisons. In `endash` (`HoTT.Groupoidify`), this target-side
mapping equivalence is complemented by checked `0`-axiom source functoriality
(`Groupoidify.map`, `Groupoidify.map_id`, `Groupoidify.map_comp`) and the full
reflection adjunction `Groupoidify ⊣ Path` (`Groupoidify.path_reflection_equiv`,
`adjunction_naturality`, `left_triangle`, `right_triangle`).

<!-- evidence:GENERIC-GROUPOIDIFICATION-MAPPING -->

> **Formal status — checked.** Evidence
> `GENERIC-GROUPOIDIFICATION-MAPPING`. Chapter 27 constructs the unit,
> recursor, concrete `WalkingEnd`/`Circle` and `WalkingArrow`/`Interval`
> comparisons, source functoriality `Groupoidify.map`, and the packaged
> `Groupoidify ⊣ Path` adjunction (`0` axioms).

## 12.12 The Native Higher Boundary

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
> `OmegaEquiv`, `Functor_cat`, and higher transfors. Ordinary HoTT
> equivalence theorems are used only in their stated 1-categorical
> specialization.

The next chapter begins where the ordinary and native stories already meet:
representable homs. Yoneda explains why their maps are controlled by elements;
the checked co-Yoneda cut then gives that explanation a directed
profunctorial computation.
