# `endash`: A Direct Glued-NbE Kernel for Functorial Type Theory, Univalent Foundations, Certified Higher Algebra, and Arithmetic Geometry

- **Manuscript Type**: Executive Overview Outline (`1.1.0`, Public Edition)
- **Date**: 2026-12-25
- **Endash 0.3.0 revision** 29 December 2026
- **Endash 0.4.0 revision** 31 December 2026
- **Unified foundations revision** 2 January 2027
- **Full Research Paper**: [RESEARCH_PAPER.md](./RESEARCH_PAPER.md) ([PDF](./books/pdf/endash-research-paper.pdf))
- **Formal Specification**: [FORMAL_TYPE_THEORY.md](./FORMAL_TYPE_THEORY.md) · [SPECIFICATION.md](./SPECIFICATION.md)
- **Language, Tactic, & Tooling Reference**: [LANGUAGE_AND_TOOLING_GUIDE.md](./LANGUAGE_AND_TOOLING_GUIDE.md)
- **Four-Volume Monograph Series**: [Volume 0 PDF](./books/pdf/endash-vol0-foundations.pdf) · [Volume I PDF](./books/pdf/endash-vol1-higher-algebra.pdf) · [Volume II PDF](./books/pdf/endash-vol2-algebraic-geometry.pdf) · [Volume III PDF](./books/pdf/endash-vol3-higher-computability.pdf) · [Series Manifest](./books/series.json)

---

> **Endash 0.5.0 · 2 January 2027 · Preliminary coverage.**
> The v3 kernel checks directed constructions, computational paths,
> J and univalence together by default. The joint replay verified
> 3,905 distinct declarations from 153 source modules, five native
> modules and two showcases, with no declared axioms. The distribution
> includes additional sources still being migrated. Some imports fail.
> The four volumes retain earlier evidence and examples. Their full
> audit and the full regression suite are pending on this kernel.
> Counts for the previous edition describe that edition only.

## Abstract

What does a transformation remember about the arrow it acts on?
Start with an arrow $f:x\to y$ and a transformation $s:F\Rightarrow G$.
In the ordinary lax convention the off-diagonal action is $s_y F(f)$.
The other composite $G(f)s_x$ points **towards** it by a comparison.
Changing $f$ tests the action on an entire Hom. Varying $s$ as well
tests whether the comparison retains its earlier arguments.

Endash makes both questions part of functorial dependent type theory.
It supports weak $\omega$-categories, weak or lax functors and iterated
lax transformations. The coherent mapping category selects reversible
mixed comparisons. Its transformations can still have noninvertible
components. These distinctions lead to different conclusions when
one evaluates at an identity. The strict fragment computes by glued
normalization by evaluation.

Its TypeScript trusted computing base occupies `35,320 LOC`, kernel `v3.0.0`, `220` Core AST tags, `186` `Value` tags. It has no external runtime dependencies.

The directed total below counts native globals, declared library names and
showcase declarations. Generated entries and theorems have separate
counts. The catalog scopes distinguish constructions, theorems with
hypotheses, specific calculations and interpretation obligations.
An inverse package written `≃ᵢ` supplies two chosen homotopies.
The surface equivalence `≃` requires contractible fibres.

The preceding edition reported **`22,217` machine-verified `0`-axiom declarations** (`1,651` native standard-library declarations in `22` modules + `20,347` `.en` library declarations in `554` modules + `219` showcase declarations in `12` showcases). Its audit covered a **Four-Volume Machine-Checked Monograph Series** (`431` checked claims, `166` live literate `.en` blocks, and `4` literature concordances):
1. **Foundations.** The walking endomorphism has natural-number
   powers. Its free inversion has integer winding numbers.
   Volume 0, Section 29.11, separates the directed, categorical and
   identity-type forms of Yoneda.
2. **Higher algebra.** Change a dependent input of tensor, compare
   the two composites in a supplied triangle, or compute a
   particular differential in a resolution. Each example states
   the data required before the calculation starts.
3. **Geometry.** The affine test uses ordinary Yoneda with set
   hypotheses. The two-chart calculation describes the first
   Čech quotient for every integer twist. The arithmetic chapters
   distinguish finite witnesses and implications that still take
   literature or comparison hypotheses.
4. **Higher computability.** A program is data and its evaluation
   has a finite budget. The realization arguments specify exactly
   which choices of tracker can or cannot be made.

One additional example shows how structural choices affect a
comparison. The path model retains all nine facets of the
five-input associahedron. The span model has type
`SpanPseudoCat : CellContext.Base.{1}`. Its representation lands in `CatNatural 1`.
`spanTargetPair` supplies an inverse on the comparison of a pair.
For the unit the cancellations are given at objects. The two
whole paths are separate inputs. The library presentation
`CoherentWeakFunCat` proves closure with strict targets. The
native coherent Hom of weak maps has its own formation and
projection rules.

The browser runs a standalone engine with a separate offline library
pack. The CLI and browser accept the same explicit language. A full
library example needs the matching pack, including its original sources.
The proof checker, the package manifest and the book register answer
different questions about a calculation.

---

## 1. Motivation: Collapsing the Logical-Framework & `Q`-Ladder Detour

Formalizing higher category theory, algebraic topology, and arithmetic algebraic geometry in proof assistants traditionally confronts a trilemma:

1. **Analytic Models Over Classical Set/Type Theory**: Encoding $(\infty,1)$-categories as quasi-categories (Joyal–Lurie) in classical type theory requires extensive combinatorial horn-filling infrastructure and routinely invokes non-computational choice (`Classical.choice`), severing definitional computation from categorical universal properties.
2. **Purely Groupoidal Synthetic Foundations**: Homotopy Type Theory (HoTT) treats invertible paths natively, yet every morphism in a pure HoTT type is invertible, precluding native directed functors, adjunctions, lax transformations, or non-invertible monoids without re-encoding categories analytically.
3. **Rewrite-Rule Logical-Framework Encodings**: Earlier logical-framework formalizations (`emdash` v3.2 in Lambdapi, ~27.1k LOC, 1,156 rewrite rules, 210 unification hints) showed that functorial type theory expresses directed categories synthetically, but required a ~3,000-line profunctor/`Q`-valued identity ladder (`UProf`, `homd_id_int`, iterated `TotalOp`) and an external OCaml rewrite checker.

The bidirectional Glued-NbE kernel checks explicit proof terms.
The elaborator resolves metavariables, and the checker records the
transitive axiom dependencies of each declaration. Direct local Homs
and polarized totals coexist with the represented coefficient
construction described below.

---

## 2. Six Structural Safeguards of the Direct Glued-NbE Calculus

1. **`StrictCat(u)` vs. `GrayCat(u)` Stratification & Emergent Biclosed Gray Composition**: `CatCart(u)` lives in `StrictCat` (where middle-four interchange holds judgmentally), whereas `CatLax(u)` lives in `GrayCat` (where Cartesian diagonal contraction is statically rejected, preserving distinct horizontal whiskering paths `GrayInterchanger.whiskering_ne`), while Kernel `v2.3.0` `compGrayCart` ($[B, D]_{\mathrm{lax}} \to \mathsf{FunCatLax}([A, B]_{\mathrm{cart}}, [A, D]_{\mathrm{lax}})$) and Crans–Gray biclosed `compGray` / `compGrayOplax` ($[B, D]_m \to \mathsf{FunCat}_m([A, B]_m, [A, D]_m)$) extract the Gray interchanger modification judgmentally from `.laxity`.
2. **Bitstream duality** uses a finite mask of changes to an eventually two-periodic sequence of reversal bits. Composition uses XOR. Hom drops the first bit. The family base shift inserts a zero before the old first bit, so reversing fibre arrows reverses base 2-cells.
3. **Bunched Modal Contexts `,` vs. `;` & Ordered `k`-Stage Gray Currying**: Comma bunches `,` curry into `Cart(A, B)` while semicolon stages `;` curry into `Functor(A, B)` / `Functord(E, D)` and arbitrary `k`-stage Gray functor categories `FunCatLax` / `FunCatOplax`, evaluating ordered multi-stage Gray applications while statically rejecting cross-stage exchange (`STAGE_EXCHANGE_FORBIDDEN`) and ill-moded diagonal `Hom_A(x, x)` (`LAX_DIAGONAL_FORBIDDEN`).
4. **Generic functorial variables**. A generic argument distinguishes identity from a constant on the walking endomorphism even though they agree at its only object. Conversion can also examine arrows. The evaluator produces higher actions on demand.
5. **Došen spines and polarized totals** support direct transformation and dependent Hom operations. The library uses these to construct the represented coefficient Q and its action.
6. **Topological-Height Glued NbE & `BigInt` `v-nat-lit`**: Global definitions carry topological height $h(d)$ and evaluate lazily as glued nodes with speculative argument congruence on matching heads and height-ordered fallback forcing, paired with `BigInt` `v-nat-lit` numerals and `@[simpl_nomatch]` / `#probe` unfolding controls.

---

### Keeping the input free

Take a weak category $A$ and objects $x,y$ in it. For a coherent
transformation $s:F\Rightarrow G$, consider the two maps

$$
 A(x,y)\rightrightarrows B(Fx,Gy),\qquad
 f\longmapsto G(f)s_x,\quad f\longmapsto s_yF(f).
$$

`WLocalComparison` gives a coherent transformation between those
maps. The formula at a particular $f$ is only its object
observation. If a surface changes $f$, restriction acts on that
surface using the original two whiskerings. If $s$ also changes,
the two observation orders can have different boundaries. One
must compare their types and use the indicated change of boundary.

The abstraction `fun^w (F : WCoherent A B) => WeakMap.apply A B F x`
derives evaluation with its action on a changing diagram. The
weak map is the output of a typing rule. A bare assignment on
objects gives no evidence of variation along directed arrows.
For a diagram with an incoming leg, `WPairIn` maps both
coordinates together. At an edge it retains the image in the base
and the comparison square in the fibre. This introduction takes
a strict classifier, a weak indexing category and a lax diagram.
The dual `WPairOut` uses the opposite placement of the leg.

### Why the grade matters to Yoneda

In the simplest example the base is the walking arrow $0\to1$.
Use the constant diagram at this same category. The section
that stays at zero and the section that traverses the edge
have the same initial value. Reconstructing from that value
returns the constant section. The comparison back to the other
section at the last object is $0\to1$. It has no reverse.

The categorical Yoneda theorem instead starts with the coherent
Hom out of the representable $A(a,-)$. Evaluation sends $s$ to
$s_a(1_a)$. Its inverse sends $u$ to the transformation acting
by $f\mapsto G(f)u$. Reversibility of the mixed comparison and
the unitor supplies the second inverse law with its further
witnesses. The theorem also permits a change of representing
object and a coherent change of diagram.

For a space diagram, interpreting transformations as points of
a type raises a further question. All modifications in the
corresponding coherent Hom admit inverse witnesses. The passage
to paths uses local univalence of that category. The separate
result on sections over the coslice uses a modification-to-path
operation. Ordinary function extensionality on component functions
does not supply those comparisons here.

### Intrinsic Hom And Movement

Endash 0.2.0 corrects an error in v0.1.6. That
distribution could accept a closed term of Empty when a comma
construction lost the comparison at its fourth Hom. The revised
calculation retains the two legs and the actual comparison at every
step. The regression requires rejection of the false identification
and checks ordinary identity action on both inputs. Older receipts
need a fresh check on the intended source. Zero postulates describe
what was used by a derivation relative to a checker. They do not prove
that checker consistent.

A second failure arose when a supplied naturality path was treated
as joint Cartesian action. In the presence of a circle loop, one
order of evaluation kept the loop and the other erased it. Treating
these readings as definitionally equal could prove Empty. The
revised checker separates simultaneous evaluation in FunCatCart
from the path comparison in FunCatNatural. CatNatural admits
composition on functors and invertible interchange. This distinction
preserves the loop and allows the affine pullback example to retain
its actual local functor.

The section description has a second calculation using ordinary
Hom on signed total contexts. At the last index, the two versions
are related by the projection and the inclusion of the chosen
fibre. At the next Hom the sign changes. The calculation in
HigherCategory.HomLadder retains the whole projected functor under
an arbitrary remaining number of restrictions.

The simplex construction chooses the last vertex, then continues
in its incoming slice. Restricting a label by an ordinal map and
preserving a repeated vertex under a lax map are different claims.
On a marked input the action in sequence agrees with the single
composite. Its structural inputs include the empty composite.
For a general weak action, the comparison on a triangle also
uses the local comparison at the two factors of the filling.
Reversing that paste requires the corresponding inverse data.

The two short edges can have opposite comparison directions.
At their common change the image of the incoming 4-simplex
retains an additional loop at a unit. Removing it requires a law
on that loop. Strict promotion computes the structural reading
and still maps an independently supplied top cell. The interval
construction similarly retains all its earlier endpoints and
supports independent iteration of simplex length, number of
parameters and height of a globular change. These are results
under the indicated hypotheses on actions and their restrictions.

A family can now be applied to a movement of its entire prefix.
In `Sigma (x : K; u : E.map0 x; v : D.map0 (x,u))` the movement that
acts on D contains both p and a cell above p. Changing only the latter
can change the fibre. When the family is representable, successive
extension gives a triangle and a volume with their actual boundary
pastes. The surface form `Hom E x u y v` leaves the signed movement
slot open. `Hom E p u v` selects it.

For the represented construction, the negative index is
Op(FunCatLax I (Op U)). Two opposites do different jobs. This inner
one governs the index. The outer one on the category of sections comes
from the dimension-two shift of the first variable. The section is a
whole lax transformation. Restriction gives both its Q-component at y
and the forward comparison before selecting v or f. The relative
construction restricts along the map of totals. Its comparison can
be noninvertible even when its endpoints are fixed. No claim about a
general composition of arbitrary profunctors by coends is needed.

The ordinary parameters also live in the theory. To move them,
let θ be a point of the type of input data and let ρ be a path to a
second point. Transport the source directed object along ρ. The
remaining directed movement d now lies in the target instance.
An arrow of the total is (ρ,d). At ρ ≡ refl the full action restricts
to the original directed action, including any explicit path axis.
This change of instance does not add a vertex to the simplex.
An arbitrary functor of bases calls for reindexing at
each dependent extension.

The same construction lifts the represented Hom over (K,D,E,F).
The comparison χ at q ∶ y → z is still a transformation in v and the
incoming index p. On an arrow a it computes F.laxity(q)[v] ∘ E[q][a].
The two appropriate identity inputs recover F's own laxity.
Restriction to reflexivity in the parameters gives the identity on χ.
It leaves χ free to be noninvertible. In `HigherCategory.MovingHom` a
path of the arrow generating F can still be observed in the recovered
value, as can a path between two such changes.

The surface binder `fun^m` turns a scoped expression into its action.
Each dependent entry moves over the entire earlier movement. Ordinary
parameters move along paths. Directed changes require a checked map
or section. `onMovement` applies the available action of a map to a
particular movement. Both forms elaborate to existing Core terms.

The identity root of the dependent Hom is a Core operation. In
`HigherCategory.DependentHom` the defined `Homd.root F` restricts
that representation using a displayed map F. At x,u,y the residual
is a functor on the target fibre into Cartesian index functors. It
can be weakened to the earlier presheaf observation. The comparison
in `Homd.along` retains the two open arguments in the Cartesian
presentation itself.

Joint composition in a strict category compares independent changes
at the same typed cut, including after descent to further Homs.
Reassociation uses the actual three columns and their earlier
boundaries. An arbitrary cell between composites may have no supplied
factorization. Its application must remain typed at the computed ends.
The Gray diagonal has a whole local functor into a strict target,
while its outer comparison remains directed. A separate oriented
face can still be required for a further slice. These computations
give no general confluence or consistency theorem.

Two tests explain the scope of the rules. First, the checker must
distinguish the open action of a functor F out of Path X from the
action rebuilt from x ↦ F[x]. The latter uses ap. Path induction can
relate these actions on a given path, but conversion may not silently
identify them in an arbitrary predicate. Second, the free completion
of Path X admits X as a retract. Assigning the completion a blanket
1-type bound would force that bound on X and contradict the suspension
of the circle. The former combination of unrestricted recursion and
this bound admitted a closed Empty. Free completion now preserves
higher paths. Its restriction and extension laws are explicit trusted
HIT paths at the given input. A 1-type reflection requires a separate
truncation or evidence for the particular shape.

### Observable witnesses in version 2.8

The Gray separation test uses `CatLax 0 : GrayCat 1`. Its interchanger
can have a non-invertible component, and the classifier rejects the
pseudo judgment. The smaller `FunCatLax WalkingArrow WalkingArrow`
already has type `StrictCat 0`. The mapping package `WeakFunCat` admits
pseudo targets. Its coherent refinement `CoherentWeakFunCat` proves
identity and composition laws for strict targets.

A substitution can turn an open naturality square into a loop. Replacing that
loop by reflexivity because its endpoints now coincide would erase observable
data. In version 2.8, evaluation reads the supplied path first. Identity and
composition laws constrain it, and conversion compares it. A local set proof
can discharge these laws. Propositionality of the displayed predicate alone
does not imply that the underlying Hom is a set.

Strictness concerns the computation of composition, units and
interchange. The object type and the object types of successive Homs
can still have higher paths. For example, both `Path X` and
the library model `Ambient.paths` at X have arrows of type `x = y`. The first reassociates
in conversion. In the second, `HigherCategory.IdentityComposition`
constructs the two unitors, associator and two-loop interchange by
path induction. For either choice of composition,
`HigherCategory.PathUnivalence` proves that the canonical map from
paths to arrows with separate left and right inverses is an
equivalence. This property alone does not decide how a composite
computes. An ordinary function has the same action on paths and
surfaces in both presentations. Its weak comparison for composition
is a specified proof obtained by two path inductions.

The directed prefix and the simplex dimension are separate indices.
For a family E over K and a family D over its total, a movement is
((p,a),b). The last component belongs over the complete pair (p,a).
Only the full prefix identity specializes this to ordinary fibre Hom in
general. The checked module `HigherCategory.DirectedContexts` uses internal
induction on the number of extensions. A whole substitution acts on the
prefix and retains the reindexed dependent component at every Hom.

A strict functor acts on vertex flags by iterating the outgoing slice
construction. In `HigherCategory.ContextualSimplexAction`, identity and
composition hold for any number of vertices. The image of a tetrahedron
contains the mapped volume. For a displayed map, observing a transported
edge in a flag with arbitrary tail recovers its laxity arrow. The analogous
weak unary comparison has two associators. Its actual dependent projection
computes by path induction for incoming lifts of weak path maps. General
open weak maps retain comparison data. The library operation `WitnessImage.send` for a chosen comparison
acts on both children of its witness. A general weak map still
needs further choices to act on all higher labels.

One conversion check is crucial here. Transport around a loop can depend
on the entire type family. J must compare motives at a fresh endpoint and
a fresh path to it. Testing only the reflexive fibre previously identified
transport in a constant family with transport in a varying one, which
would contract the circle. The checker now rejects that identification.

### Two computations with the same path

Let p be the path of types for Boolean negation. Path induction
with the changing type as motive sends true to false. With the
constant family of natural numbers it sends eight to eight. Both
terms compute in `Native.Literal`. On the circle, doubling a
two-turn loop gives winding number four. Doubling again gives eight.

Both computational signatures use a based total for Unit and move
pairs in order. The ordinary theorem of
univalence concerns the canonical map defined by path induction.
Its empty list of declared axioms must be read with the trusted
rules for dropping a contractible fibre and exchanging independent
variables. With transport, those two principles have univalence
strength. See [the language guide](./LANGUAGE_AND_TOOLING_GUIDE.md#ordinary-path-induction).

In the [unified judgment](./LANGUAGE_AND_TOOLING_GUIDE.md#computational-paths-in-directed-families),
the same paths give a weak category WPath. A Hom in WSpaces is
the path category on a function type. SpaceCore sends a path of
types to transport. The signed family in `Foundations.Family`
applies this action in both directions of variance. A label on
the circle winds twice after composition. Its incoming calculation
uses an explicit proof about the chosen reverse. A directed arrow
alone cannot be reflected into an equality.

The default directed signature has a known limit. A proof by
reflexivity for composition of coercions can fail when specialized
to independent coordinate changes in reverse order. The path
`Transport.interchange` supplies the comparison. General substitution
stability, normalization and a global model remain open.

## 3. Four-Volume Formalization Summary

### 3.1 Volume 0 — *Functorial Type Theory* (`1.3.0-endash`, Ch. 1–33)
The object type of a strict category may have higher paths.
An arrow is extra data. For example the walking endomorphism
has a single object, but its powers are indexed by the natural
numbers. A generic functorial argument distinguishes the identity
functor from the one constant at that object.

Free inversion explains the change of arithmetic. The walking
endomorphism gives the Circle and the walking arrow gives a
contractible type. The mapping property in each case relates maps
of types to whole strict functors. The based loop calculation
uses the signed integers and the path law of the Circle recursor.

For the same distinction in a geometric calculation, restriction
of glue in the cover completion composes the given probe. The
comparison with gluing on the pulled-back sieve is a path. The
inverse laws for restriction on matching families use the set bound.
The universal property concerns maps into a set-valued sheaf.

### 3.2 Volume I — *Synthetic & Computational Higher Algebra* (`1.1.0-endash`, Ch. 1–28, `49/49` HA)
For a specified stable mapping structure, adjacent zero composites
give an inclusion of the image in the kernel on components.
Exactness requires a further comparison. The abelian heart uses
`HeartBBDData`, including closure under biproducts, kernel and
cokernel data and a coimage–image isomorphism. The six-term
snake applies to the indicated abelian groups. For the multiplicative
examples distinguish the chosen tensor on changing arguments, the
split coequalizer calculations and individual matrix certificates.

#### Scope of the higher algebra results

A map of families over a connected delooping assigns a map in each fibre.
Over the circle, the identity and the constant map agree at the basepoint.
A path between them would contract the generating loop
(`familyMaps_varying_ne_constant`). The family classified by `uaBoolFlip`
gives a second test. Its base fibre is inhabited, yet a section would be a
fixed point of Boolean negation (`circleBoolTwist_no_global_section`).

The one-object presentation uses a functor on a product as its tensor.
A monoidal map includes a natural tensorator. An icon includes a natural
transformation. On the Boolean group under XOR, preservation of composition
rules out AND as the tensor on arrows. Naturality at the nonzero arrow
rules out an icon from the identity to the zero map.

The split spine presentation carries functors and natural transformations
at every arity. The equivalences `mapEquiv` and `iconEquiv` retain the
comparison paths. Composition agrees on arrows with their endpoints and
on components of transformations by induction on the arity. For
$C_2 \to BC_2$, the cocycles $0$ and $xy$ distinguish two monoidal
structures on one functor, even though their spine functions agree
degreewise. The associator $xyz$ satisfies the pentagon and admits no
trivialization over the identity. The comparison covers the specified
monoidal laws and split spines. A full coherent simplicial diagram would
require more operators and laws.

Concatenation on `List X` satisfies the pentagon and triangle before
truncation. Volume I, Chapter 8 proves that word extensions with their
empty-word and cons paths form a space equivalent to the generator maps,
even for a space-valued target. With a right unit, the equivalence evaluates
on singleton words. The homomorphism equivalence for the usual
binary laws takes a set monoid as target. Truncation recovers the set
construction. For pointed finite sets the verified factorization is inert
followed by active, unique up to the commuting pointed isomorphism.
The Segal equivalence is proved for powers of a space. The prespectrum
pairing adds a chosen left suspension assembly and a pointwise homotopy.
A fully coherent two-sided smash product remains open.

### 3.3 Geometry And Computability

The affine comparison evaluates a map of functors of points at
an identity of a test ring. The principal-open presentation at
a test ring uses a chosen localization law there. Agreement of
two sequences of coefficients under $z\mapsto-z$ leaves a
single constant. For each integer twist, the library gives inverse
data comparing the carriers of global sections and first Čech
classes with the corresponding free powers.

The arithmetic catalog distinguishes 28 universally quantified
entries, five certified instances, three literature inputs and
three further bridge requirements. A proof quantified over a
package of hypotheses leaves those hypotheses in scope. In
particular, neither the critical-strip application nor its
Dirichlet counterpart is an unconditional theorem about the
intended analytic objects.

### Higher computability in Volume III

An assembly map retains a tracking condition. The internal
Church thesis result gives mere existence of a program for
a tracked natural-number map. A uniform choice of an index
would have additional consequences, and the library rules out
the specified extensional selector.

A higher example begins with two points, suspends them and
truncates to a 1-type. The result retains the integer winding
numbers of the Circle. The proof in `Realizability.ClassifierObstruction`
maps a generating loop into this type and reads back its square.
The winding number is two, so that square is nontrivial. This
rules out identifying the space with a delooping of the group
of order two on the basis of truncation alone.

## 4. Public Library SHA-256 Pins

These hashes identify the sources in [`stdlib/`](./stdlib/) and `@hotdocx/endash-stdlib`. The listed application witnesses are outside the selected 0.5.0 joint replay.

| Layer / Module | Public Path | Witness `0`-Axiom Symbol | SHA-256 Digest |
| --- | --- | --- | --- |
| Higher Algebra `.en` Showcase | `stdlib/en/HigherAlgebraShowcase.en` | `Showcase.HigherAlgebra.ahss_rp2_h2_torsion_cert` | `12eab5daad54c2051b0c36cb8fd5dd6965ed9391ce01620e492c03625e9e7a99` |
| Sign-Only Deligne Weil Bound | `stdlib/en/AlgebraicGeometry/DeligneSignOnlyWeilBound.en` | `AlgebraicGeometry.deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz` | `162a669b3ad53d157661011a3430d18bdb6737dce580e39a77aeb52983097a31` |
| Spherical Behrend & `ColengthDvd` | `stdlib/en/HigherAlgebra/BehrendSparsityAndColengthDvd.en` | `HigherAlgebra.exists_spherical_behrend_three_term_free` | `51289944a1a889aa98101e3d95fadf0221f36b6d73db0509b0ab0374db913c92` |
| `PrimeSums`, Dispersion, & Wolsey | `stdlib/en/HigherAlgebra/PrimeSumsDispersionWolsey.en` | `HigherAlgebra.enough_forms_of_hs_dispersion` | `9699dd63f7e480c7ecff8e09c949cf9992d0eb472738a8a63876bafcca386fc0` |
| De-Seamed Constructive Zeta Spine | `stdlib/en/AlgebraicGeometry/ConstructiveZetaSpine.en` | `AlgebraicGeometry.sernau_bridge_toy_model_inhabited` | `1c47b2bf58ce022b3f65fa722611deeff9fd56b645aafde21d491f9a8301499e` |
| Higher Computability `.en` Showcase | `stdlib/en/ComputabilityShowcase.en` | `Showcase.Computability.internal_church_thesis_nat` | `9814c88da0dfa1a785c13accbd75c0d8da83a1e5c837963bc005f7ed467fd9f7` |
| Diagonal obstruction to coding families | `stdlib/en/Realizability/ClassifierObstruction.en` | `Realizability.classifier_obstruction_unconditional` | `23af236fde8c01591535ad4a5f9fb871abf2b4e79ffd1b88ae881ff585b469f8` |
| Non-Strict Higher Category Showcase | `stdlib/en/NonStrictHigherCategoryShowcase.en` | `Showcase.NonStrictHigherCategory.cayley_yoneda_extracts_associator_rfl` | `76d4cb45a4e4dda27412d5dd39381e9d5d2e8d6bb82b3f9139cedddbbd7c26da` |
