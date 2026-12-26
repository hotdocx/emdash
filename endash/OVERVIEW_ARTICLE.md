# `endash`: A Direct Glued-NbE Kernel for Functorial Type Theory, Univalent Foundations, Certified Higher Algebra, and Arithmetic Geometry

- **Manuscript Type**: Executive Overview Outline (`1.1.0`, Public Edition)
- **Date**: 2026-12-25
- **Full Research Paper**: [RESEARCH_PAPER.md](./RESEARCH_PAPER.md) ([PDF](./books/pdf/endash-research-paper.pdf))
- **Formal Specification**: [FORMAL_TYPE_THEORY.md](./FORMAL_TYPE_THEORY.md) · [SPECIFICATION.md](./SPECIFICATION.md)
- **Language, Tactic, & Tooling Reference**: [LANGUAGE_AND_TOOLING_GUIDE.md](./LANGUAGE_AND_TOOLING_GUIDE.md)
- **Four-Volume Monograph Series**: [Volume 0 PDF](./books/pdf/endash-vol0-foundations.pdf) · [Volume I PDF](./books/pdf/endash-vol1-higher-algebra.pdf) · [Volume II PDF](./books/pdf/endash-vol2-algebraic-geometry.pdf) · [Volume III PDF](./books/pdf/endash-vol3-higher-computability.pdf) · [Series Manifest](./books/series.json)

---

## Abstract

**`endash`** checks a functorial type theory with ordinary
dependent terms, directed categories and higher transformations.
A movement in an extended context pairs the earlier movement with
a dependent cell over it. Applying a map to the whole pair retains
the input needed for the next restriction. The same operation
explains the faces of a triangle and the volume of a tetrahedron.

The checker distinguishes strict, path-valued and directed
interchange. The library supplies the comparisons of weak
structures and constructs recursive inverse witnesses with
indexed trees. The system also includes an `.en` elaborator,
certified computer algebra and glued normalization by evaluation.
Its TypeScript trusted computing base occupies `29,715 LOC`, kernel `v2.8.0`, `215` Core AST tags, `183` `Value` tags. It has no external runtime dependencies.

The total below counts native globals, declared library names and
showcase declarations. Generated entries and theorems have separate
counts. The catalog scopes distinguish constructions, theorems with
hypotheses, specific calculations and interpretation obligations.
An inverse package written `≃ᵢ` supplies two chosen homotopies.
The surface equivalence `≃` requires contractible fibres.

Across **`17,123` machine-verified `0`-axiom declarations** (`1,651` native standard-library declarations in `22` modules + `15,253` `.en` library declarations in `315` modules + `219` showcase declarations in `12` showcases), `endash` compiles and audits a **Four-Volume Machine-Checked Monograph Series** (`420` checked claims, `160` live literate `.en` blocks, and `4` literature concordances):
1. **Volume 0 — Functorial Type Theory: Univalent Foundations for Mathematics (`1.3.0-endash`, Ch. 1–33)**: Unifying Lean-style inductive mathematics, `WType` polynomial initial algebras, `Nat`-indexed HoTT truncations, Homotopy Type Theory ($S^1$, univalence, Structure Identity Principle, Rezk completion, Grayson univalent symmetry), directed category theory (`WalkingEnd`, `WalkingArrow`, `JoinCat`, `Groupoidify ⊣ Path`, Twisted Arrow, Kan extensions, split & cloven Grothendieck fibrations `ClovenDispFibration1 ↔ PseudoFunctor`, lax $\int_{\mathcal{C}} F$ unstraightening, transport-free `NativeDispCat` & pure Regime-1 `CommaCat` / `Cat.Adjunction` Street–Chevalley adjoint fibrations `IsNativeChevalleyFibration`, and Emergent Adjoint-Mate `PseudoFunctor` extraction `pseudoFunctorOfLeftAdjointsToStrict` / transport-free `nativePseudoFunctorOfLeftAdjoints`), two-sided Crans–Gray biclosed calculus (`flipGray`/`precompGray`), 3D Gray cubes $\mathbf{I}^{\otimes 3}$, ordered diagonal and middle-four interchange (`diagGrayLax_compositor_assoc`), `DispSigma` Lax/Gray Grothendieck totalization, native `CommaCat` universal squares (`commaSquareTransf`, `commaUniversalEquiv`), & Ara–Guetta covariant/contravariant lax arrow/comma $\omega$-categories, first-class whole & relative `Homd^±_{D,E,FF}` (`nw2EmergentNonStrictFdapp1_eq_seg`), the five skew laws and the two Cayley actions.
   The path model keeps all nine facets of the five-input
   associahedron. The span model has type `SpanPseudoCat : CellContext.Base.{1}`. Its representation lands in `CatNatural 1`.
   `spanTargetPair` constructs an inverse witness on the whole
   comparison at a pair of spans. Unit cancellation is proved at
   each object. The corresponding whole paths are additional
   premises of `spanTargetUnit`. `CoherentWeakFunCat` checks composition
   over strict targets, while `natDoubling_skewPostcomp_7_le_5_empty`
   prevents a general directed postcomposition. CaTT provides a
   separate test of substitution on paths. Further topics include
   full simplicial `DeltaCat1` degeneracies & `PathOut` Street-oriental lax $\omega$-functors, internalized slice-action lax functors & Bénabou monads, directed `SkewCat` & Bénabou `Bicat` $(a \circ -)$ Cayley–Yoneda self-representation, general `Bicat` morphisms, modifications, propositional `IsAdjEquivBicat`, global `YonedaStrict2Cat` biequivalence, globally univalent bicategories (`UnivCat1Bicat` 2D univalence) & `DispBicat` modular total univalence (Bicategorical SIP), native synthetic $(\infty, 1)$-categories on `StrictCat` (`grpdCat0_isUnivalentNativeInfty1Cat`, `pathCat_isUnivalentNativeInfty1Cat`, `nativeInfty1SIP`, `pointedSpace_SIP`, spine-normalized `StructCat` Algebraic SIP `monoidCat_isUnivalentNativeInfty1Cat` & `freeForgetMonoidAdj`, & `nativeInfty1Nerve` equivalence with `IsCompleteAllNSegalSpace`), all-$n$ Rezk Complete Segal $(\infty, 1)$-spaces & `Strict2Cat` / weak `Bicat` Duskin thin 2-complicial $(\infty, 2)$ nerves, Grothendieck sheafification (Locality Theorem 20.1), and homological algebra (general 6-term Snake & nonsplit LES).
2. **Volume I — Synthetic & Computational Higher Algebra (`1.1.0-endash`, Ch. 1–28, `49/49` Lurie *Higher Algebra* / *Symmetry* entries with checked owners)**: Spectra `Sp` & generalized cohomology, stable $(\infty,1)$-categories & the Abelian Heart Theorem (`HA 1.2.1.11`), Day convolution, Barr–Beck monadicity, dualizability & traces, Kähler differentials & the cotangent complex $\mathbb{L}_{B/A}$, Schreier–Sims / Todd–Coxeter LCF group theory (`by cas_group`), Morita/Azumaya algebras, free loop spaces $\mathcal{L}X = X^{S^1}$ & cyclic homology (`by cas_cyclic`), six-functor recollement & Verdier duality, Harder–Narasimhan filtrations & Bost slope vanishing, Fock–Gram / Weil representation / Rallis seesaw (`by cas_theta`), Smith Normal Form & DVR cokernel colengths (`by cas_smith`), finite Fourier–Gauss duality (`by cas_gauss`), regular Cauchy reals $\mathbb{R}_{\mathrm{Cauchy}}$ & forward-Taylor Dirichlet $\eta(s)$, choice-free spherical Behrend 3-AP-free sets, and Hilbert–Schmidt dispersion / Wolsey submodular greedy closure.
3. **Volume II — Synthetic & Computational Algebraic Geometry (`0.8.0-endash`, Ch. 1–26 + Appendices B & C, `55/55` Stacks/EGA/SGA/Weil/RH entries with checked owners & `39/39` 4-status `rh-spine-map.json` v2 concordance)**: Functor-of-points $\mathrm{Spec}(A)$, contravariant `QCoh` tensor-pullback `PseudoFunctor` (both on `Cat1` with unstraightened cloven fibration $\mathrm{QCoh}_{\mathrm{fib}} \to \mathrm{Aff}$, `@[stacks "023T"]`, and directly on native `StrictCat 1` `AffSchemeCat` / `RModCat` via `qcohNativeAdjunction`, `qcohNativePullbackPseudo`, & the action `QCohNativePseudoFun` into `CatNatural 1`), pseudofunctorial chart descent, & faithfully flat `fppf` Amitsur descent, $\mathrm{Pic}(\mathbb{P}^1_R) \cong \mathbb{Z}$, Euler exact sequence & Serre duality, Gröbner Hilbert–Serre polynomials (`by cas_hilbert`), synthetic tangent bundles $TX = X^{\mathbb{D}}$, $K_0(\mathbb{P}^1_R) \cong \mathbb{Z}^2$, algebraic de Rham / Connes–HKR (`by cas_derham`), $\lambda$-rings & Grothendieck–Riemann–Roch, Joyal $\delta$-rings & Witt vectors $W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$, Lefschetz–Weil Frobenius traces (`by cas_lefschetz`), higher jets $\mathbb{D}_m$ & Hasse derivatives, sharp genus-1 Hasse curve RH ($t^2 \le 4q$), the **`2611.00789v1` short sign-only Deligne Frobenius Weil bound** modulo pre-1993 étale/Weak-Lefschetz geometry, and the de-seamed **5-Engine Constructive Zeta & Dirichlet GRH Spine** with universal `0`-axiom toy-model inhabitation (`sernau_bridge_toy_model_inhabited`).
4. **Volume III — Synthetic & Higher Computability Theory (`1.0.0-endash`, Ch. 1–18 + Appendices A & B, `18/18` `higher-computability-map.json` entries with checked owners)**: Kraus–Escardó `FirstHit` dominances, oriented Mealy transducers, `FunCatLax` (`FunctorLax`) stateless clock families vs. genuinely non-strict $2\times$ clock-divider `NormalLaxFunctor2` & the library action `ClockDiv2Native : NormalSkew.Normal DiscreteNatAddCat OrderedNatAddCat` (`clockDiv2NormalLaxFunctor`, `clockDiv2Native_compositor_non_omegaEquiv`, & `phaseDiv2Mealy`), Joyal–Street–Verity feedback traces, $S^1$ / $C_4 \to C_2$ / $K(\mathbb{Z}, 2)$ coherent search obstructions, `WType` universal evaluator (`codeS11` by `rfl`), Markov-free halting/Rice/totality/co-halting obstructions, Kleene's Second Recursion Theorem in the `ua` semantic equalizer & live 17-tick quine, higher PCAs & Blum–Swan realizers (`by cas_pca`, `by cas_trace`, `by cas_realizer`), higher assemblies & Turing categories, choice-free Hyland's Effective Topos $\mathcal{E}\mathrm{ff}$ ($\neg\mathrm{LEM}$, $\neg\neg$-topology, Post's theorem), native Boolean univalence obstruction vs. 6-tick $C_2$-tracked `ua(xor)`, Internal Church's Thesis, the Cantor–Russell Full-Witness No-Classifier Theorem, and Specker Cauchy real zero-test undecidability.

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

### Intrinsic Hom revision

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

## 3. Four-Volume Formalization Summary

### 3.1 Volume 0 — *Functorial Type Theory* (`1.3.0-endash`, Ch. 1–33)
- **Classical, Combinatorial, & Univalent Symmetry**: `Lean.Init.Data.List` subsumption, `Fintype1`, Pigeonhole, permutations & sign ($|A_n|\cdot 2 = n!$), Grayson loop-group symmetry $(BG, \mathrm{sh}_G)$, principal $G$-torsors, Lagrange, and Burnside.
- **HoTT, Univalence, & Localization HITs**: $\Omega(S^1) \simeq \mathbb{Z}$, `¬IsSetGrpd Circle`, Structure Identity Principle Theorem 15.3, `(R ≅ S) ≃ (R = S)` on `CommRing1`, Rezk completion, `JoinCat(A, B)`, and `Groupoidify(WalkingEnd) ≃ Circle` (`Groupoidify ⊣ Path`).
- **Category Theory, Non-Strict Higher Categories, Fibrations, Sheaves, & Homology**: Došen adjunctions, LCCC $\Sigma_u \dashv u^* \dashv \Pi_u$, weighted (co)limits, Twisted Arrow, Kan extensions, **Grothendieck Fibrations & Straightening–Unstraightening**, Crans–Gray 3D Gray cubes $\mathbf{I}^{\otimes 3}$ & Ara–Guetta lax arrow/comma $\omega$-categories, full simplicial `DeltaCat1` degeneracies & `PathOut` Street-oriental lax $\omega$-functors, `NormalLaxFunctor2 ≃ InternalizedSliceLaxAction2` & Bénabou's `LaxFunctor2 Terminal2Cat C ≃ MonadIn2Cat C`, **$(a \circ -)$ Cayley–Yoneda Self-Representation on `SkewCat`/`Bicat`, general `Bicat` morphisms, modifications, propositional `IsAdjEquivBicat`, & global `YonedaStrict2Cat B` biequivalence**, **all-$n$ Rezk Complete Segal $(\infty, 1)$-spaces & thin 2-complicial $(\infty, 2)$ nerves**, Yoneda-reindexed `Sheafify` HIT (**Locality Theorem 20.1**), general 6-term Snake, and LCF-certified $\mathbb{P}^1$ Čech cohomology.

### 3.2 Volume I — *Synthetic & Computational Higher Algebra* (`1.1.0-endash`, Ch. 1–28, `49/49` HA)
- **Spectra, Stable `Ext`, & the Abelian Heart**: $\Omega$-spectra `Sp`, $E^n(T) \simeq \pi_{-n}\,\mathrm{map}_{\mathsf{Sp}}(\Sigma^\infty T_+, E)$, HA Thm. 1.1.2.14 `AbGroup` enrichment, triangulated $h\mathcal{C}$, **The Abelian Heart Theorem (`HA 1.2.1.11`, `heartToAbelianCat`)**, smash products, and LCF-certified `Ext`/`Tor` & UCSS/AHSS spectral sequences (`by cas_ext`, `by cas_spectral_seq`).
- **Day Convolution, Barr–Beck, Cotangent $\mathbb{L}_{B/A}$, Morita, Cyclic Homology, & Six Functors**: Bounded Dold–Kan, Day convolution $F \circledast G$, relative tensor $M \otimes_A N$, Barr–Beck monadicity, dualizability & Dennis trace, Kähler differentials & Hensel étale invariance (`@ha[7.5.1.1]`), Schreier–Sims / Todd–Coxeter CGT (`by cas_group` on $A_5$), Morita/Azumaya algebras, free loop spaces $\mathcal{L}X = X^{S^1}$ & Goodwillie cyclic homology (`by cas_cyclic`), and six-functor recollement & Verdier duality.
- **Slopes, Weil Seesaw, Smith Colengths, Cauchy Eta, Spherical Behrend, & Dispersion**: Harder–Narasimhan concavity & Bost slope vanishing, Fock–Gram / Weil representation / $m$-step Rallis seesaw (`by cas_theta`), Smith Normal Form & DVR cokernel colengths (`by cas_smith`, `dvr_colength_le_val_of_smith`), finite Fourier–Gauss duality (`by cas_gauss`), regular Cauchy reals $\mathbb{R}_{\mathrm{Cauchy}}$ with Bishop tightness, forward-Taylor $\eta(s)$ (`not_isNontrivialZetaZero_three_quarters`), **choice-free spherical Behrend 3-AP-free sets (`exists_spherical_behrend_three_term_free`)**, and **Hilbert–Schmidt dispersion + Wolsey submodular greedy (`enough_forms_of_hs_dispersion`, `long_forms_height_closure`)**.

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

### 3.3 Volume II — *Synthetic & Computational Algebraic Geometry* (`0.8.0-endash`, Ch. 1–26 + App. B & C, `55/55` AG & `39/39` v2 RH Spine)
- **Schemes, `fppf` Descent, Picard, Serre Duality, $K_0$, GRR, Witt, & Lefschetz–Weil**: `Spec(A)`, Zariski `QCoh` & `fppf` Amitsur descent, $\mathrm{Pic}(\mathbb{P}^1_R) \cong \mathbb{Z}$, Euler exact sequence & Serre duality, Gröbner Hilbert–Serre polynomials (`by cas_hilbert`), synthetic tangent $TX = X^{\mathbb{D}}$, $K_0(\mathbb{P}^1_R) \cong \mathbb{Z}^2$, algebraic de Rham / Connes–HKR (`by cas_derham`), $\lambda$-rings & Grothendieck–Riemann–Roch, Witt $W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$, and Lefschetz–Weil Frobenius traces (`by cas_lefschetz`).
- **Sharp Curve RH, Sign-Only Deligne Weil Bound (`2611.00789v1`), & 4-Status Dirichlet GRH Spine**: Hasse–Schmidt derivatives, Stepanov multiplicity (`by cas_stepanov` + odd-$\mathbb{F}_q$ `universal_odd_char_weierstrass_stepanov_bound`), **sharp genus-1 Hasse bound `sharp_genus1_hasse_trace_sq_le_four_q` ($t^2 \le 4q$)**, **`2611.00789v1` sign-only Deligne Frobenius bound (`deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`)** modulo pre-1993 étale/Weak-Lefschetz assumptions, and the 4-status [`rh-spine-map.json`](./books/catalogs/rh-spine-map.json) v2 (`28` universal + `5` certified-instances + `3` pre-2026 classical literature + `3` 2026 bridge) culminating in the de-seamed `sernau_dirichlet_grh_spine_from_literature_and_star_bridge` + universal `0`-axiom `sernau_bridge_toy_model_inhabited`.

### 3.4 Volume III — *Synthetic & Higher Computability Theory* (`1.0.0-endash`, Ch. 1–18 + App. A & B, `18/18` HCT)
- **Functorial Transducers, Non-Strict Clock Dividers, Coherent Search, Universal `WType` Evaluator, & Semantic Recursion**: Kraus–Escardó `CanonicalHit P ≃ᵢ Halts P`, Mealy stream composition, `FunCatLax` (`FunctorLax`) stateless clock families vs. genuinely non-strict $2\times$ clock-divider `NormalLaxFunctor2` (`clockDiv2NormalLaxFunctor`, `clockDiv2_refutes_strict`, `phaseDiv2Mealy`), Joyal–Street–Verity feedback trace (`immediateExit` vs. `perpetualLoop`), $S^1$ / $C_4 \to C_2$ / $K(\mathbb{Z}, 2)$ coherent search obstructions, `WType` `CodeVal` universal evaluator (`codeS11` in 6 ticks by `rfl`), Markov-free halting/Rice/totality/co-halting obstructions, Kleene's Second Recursion Theorem in `SemanticHaltsEqualizer` via `ua` + live 17-tick quine, and higher PCAs (`circleFreeComb_not_isSet`, `abstractVar`, Blum–Swan realizers via `by cas_pca` / `cas_trace` / `cas_realizer`).
- **Higher Assemblies, Hyland's $\mathcal{E}\mathrm{ff}$, Boolean `ua(xor)`, Church's Thesis, & Classifier Obstructions**: `Nat`-uniform `truncWitnessAssembly`, Cockett–Hofstra Turing factorization, choice-free `SetQuot` PER objects in $\mathcal{E}\mathrm{ff}$ (`eff_internal_lem_refuted`), `realizNotNot` & Post's theorem, `native_boolean_univalence_obstruction` vs. 6-tick `trackedBoolTransport_correct` (`uaXor`), `internal_church_thesis` & `no_extensional_index_selector`, both localized and unconditional Cantor–Russell Full-Witness No-Classifier Theorems (`classifier_obstruction_unconditional`), and Specker Cauchy real zero-test undecidability.

---

## 4. Public Library SHA-256 Pins

Every public library source file below is distributed verbatim in [`stdlib/`](./stdlib/) and `@hotdocx/endash-stdlib`, with `0` postulated axioms:

| Layer / Module | Public Path | Witness `0`-Axiom Symbol | SHA-256 Digest |
| --- | --- | --- | --- |
| Higher Algebra `.en` Showcase | `stdlib/en/HigherAlgebraShowcase.en` | `Showcase.HigherAlgebra.ahss_rp2_h2_torsion_cert` | `2f51ff73f14a2a1c21db28b1c1b962e5cb98716c17f74a57ead018e824fb2809` |
| Sign-Only Deligne Weil Bound | `stdlib/en/AlgebraicGeometry/DeligneSignOnlyWeilBound.en` | `AlgebraicGeometry.deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz` | `162a669b3ad53d157661011a3430d18bdb6737dce580e39a77aeb52983097a31` |
| Spherical Behrend & `ColengthDvd` | `stdlib/en/HigherAlgebra/BehrendSparsityAndColengthDvd.en` | `HigherAlgebra.exists_spherical_behrend_three_term_free` | `51289944a1a889aa98101e3d95fadf0221f36b6d73db0509b0ab0374db913c92` |
| `PrimeSums`, Dispersion, & Wolsey | `stdlib/en/HigherAlgebra/PrimeSumsDispersionWolsey.en` | `HigherAlgebra.enough_forms_of_hs_dispersion` | `9699dd63f7e480c7ecff8e09c949cf9992d0eb472738a8a63876bafcca386fc0` |
| De-Seamed Constructive Zeta Spine | `stdlib/en/AlgebraicGeometry/ConstructiveZetaSpine.en` | `AlgebraicGeometry.sernau_bridge_toy_model_inhabited` | `1c47b2bf58ce022b3f65fa722611deeff9fd56b645aafde21d491f9a8301499e` |
| Higher Computability `.en` Showcase | `stdlib/en/ComputabilityShowcase.en` | `Showcase.Computability.internal_church_thesis_nat` | `9814c88da0dfa1a785c13accbd75c0d8da83a1e5c837963bc005f7ed467fd9f7` |
| Full-Witness Classifier Obstruction | `stdlib/en/Realizability/ClassifierObstruction.en` | `Realizability.classifier_obstruction_unconditional` | `6ec728e4bbfbc6cc840367ebf6b71628943976076dd1aff4c476efe03f45b211` |
| Non-Strict Higher Category Showcase | `stdlib/en/NonStrictHigherCategoryShowcase.en` | `Showcase.NonStrictHigherCategory.cayley_yoneda_extracts_associator_rfl` | `76d4cb45a4e4dda27412d5dd39381e9d5d2e8d6bb82b3f9139cedddbbd7c26da` |
