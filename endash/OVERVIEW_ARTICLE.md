# `endash`: A Direct Glued-NbE Kernel for Functorial Type Theory, Univalent Foundations, Certified Higher Algebra, and Arithmetic Geometry

- **Manuscript Type**: Executive Overview Outline (`1.1.0`, Public Edition)
- **Date**: 2026-12-06
- **Full Research Paper**: [RESEARCH_PAPER.md](./RESEARCH_PAPER.md) ([PDF](./books/pdf/endash-research-paper.pdf))
- **Formal Specification**: [FORMAL_TYPE_THEORY.md](./FORMAL_TYPE_THEORY.md) · [SPECIFICATION.md](./SPECIFICATION.md)
- **Language, Tactic, & Tooling Reference**: [LANGUAGE_AND_TOOLING_GUIDE.md](./LANGUAGE_AND_TOOLING_GUIDE.md)
- **Four-Volume Monograph Series**: [Volume 0 PDF](./books/pdf/endash-vol0-foundations.pdf) · [Volume I PDF](./books/pdf/endash-vol1-higher-algebra.pdf) · [Volume II PDF](./books/pdf/endash-vol2-algebraic-geometry.pdf) · [Volume III PDF](./books/pdf/endash-vol3-higher-computability.pdf) · [Series Manifest](./books/series.json)

---

## Abstract

We present **`endash`**, a standalone direct proof-assistant kernel, Lean-compatible `.en` surface elaborator, and LCF-certified computer-algebra platform for **Functorial Type Theory**. Unlike logical-framework encodings that axiomatize category theory via external rewrite systems and unification hints, `endash` implements the **2D Diamond Profile Lattice** $\mathsf{StrictCat}(u) \le \{\mathsf{GrayCat}(u), \mathsf{PseudoCat}(u)\} \le \mathsf{LaxCat}(u)$ — uniting strict $\omega$-categories (`StrictCat`), Gray meta-categories (`GrayCat`) with ordered `k`-stage `;` Gray currying, two-sided Crans–Gray biclosed transpose (`flipGray` / `unflipGray` / `FunCatGrayOplax`), emergent Crans–Gray biclosed interchanger composition (`compGray` / `compGrayOplax` / `compGrayRight` / `precompGray` / `compGrayCart`), Gray diagonal `NormalLaxFun` (`diagGrayLax`), Lax/Gray Grothendieck totalization (`DispSigma` / `DispSigmaContra`), native comma $\omega$-categories (`CommaCat` / `OplaxCommaCat` / `CartCommaCat`), and spine-normalized concrete comprehension categories (`StructCat`), native weak $(\infty, \omega)$-categories (`PseudoCat`, including `WeakPath(X)` and Mac Lane telescoping `TransferPseudoCat`), and 5-law Szlachányi directed skew categories (`LaxCat`), first-class whole & relative **Dependent Hom** (`Homd^±_{D,E,FF}`), Street slices (`DecIn` / `DecOut`), bilateral Cayley–Yoneda self-representation (`cayleyLeft` / `cayleyRight`), $\infty$-groupoids (`Grpd`) with univalence, `Nat`-indexed HoTT $(d - 1)$-truncations (`Trunc`), Martin-Löf well-founded polynomial trees (`WType`), eventually 2-periodic bitstream dualities $\mathcal{D}_{2\text{-per}} \cong \mathbb{Z}_2^* \times \mathbb{Z}_2^2$ (`OddOpCat` / `EvenOpCat` vs. `TotalOp` on `LaxCat`), bunched Cartesian/ordered contexts, `Q`-free coinductive $\omega$-transformations, 2-periodic Grothendieck constructions, contextual directed higher inductive types, Yoneda-reindexed sheafification, and topological-height **Glued Normalization-by-Evaluation (`v-glued` / `v-glued-grpd`)** directly inside a compact TypeScript Trusted Computing Base (`37,716 LOC`, Kernel `v2.8.0`, `226` Core AST tags, `184` `Value` tags) with **zero external runtime dependencies** and **zero postulated axioms**.

Across **`13,175` machine-verified `0`-axiom declarations** (`1,634` native standard-library declarations in `22` modules + `11,324` `.en` library declarations in `116` modules + `217` showcase declarations in `12` showcases), `endash` compiles and audits a **Four-Volume Machine-Checked Monograph Series** (`418` checked claims, `155` live literate `.en` blocks, and `4` literature concordances):
1. **Volume 0 — Functorial Type Theory: Univalent Foundations for Mathematics (`1.3.0-endash`, Ch. 1–33)**: Unifying Lean-style inductive mathematics, `WType` polynomial initial algebras, `Nat`-indexed HoTT truncations, Homotopy Type Theory ($S^1$, univalence, Structure Identity Principle, Rezk completion, Grayson univalent symmetry), directed category theory (`WalkingEnd`, `WalkingArrow`, `JoinCat`, `Groupoidify ⊣ Path`, Twisted Arrow, Kan extensions, split & cloven Grothendieck fibrations `ClovenDispFibration1 ↔ PseudoFunctor`, lax $\int_{\mathcal{C}} F$ unstraightening, transport-free `NativeDispCat` & pure Regime-1 `CommaCat` / `Cat.Adjunction` Street–Chevalley adjoint fibrations `IsNativeChevalleyFibration`, and Emergent Adjoint-Mate `PseudoFunctor` extraction `pseudoFunctorOfLeftAdjointsToStrict` / transport-free `nativePseudoFunctorOfLeftAdjoints`), two-sided Crans–Gray biclosed calculus (`flipGray`/`precompGray`), 3D Gray cubes $\mathbf{I}^{\otimes 3}$, `diagGrayLax` middle-four interchange (`diagGrayLax_compositor_assoc`), `DispSigma` Lax/Gray Grothendieck totalization, native `CommaCat` universal squares (`commaSquareTransf`, `commaUniversalEquiv`), & Ara–Guetta covariant/contravariant lax arrow/comma $\omega$-categories, first-class whole & relative `Homd^±_{D,E,FF}` (`nw2EmergentNonStrictFdapp1_eq_seg`), 5-law Szlachányi skew slice closure (`DecIn`/`DecOut`), Bilateral Cayley–Yoneda Self-Representation (`skewCat_twoSidedStrict_equiv_bilateralCayleyStrict`), & four `0`-axiom sharpness countermodels, full 4-region separation of the 2D Diamond Profile Lattice (`diamondRegion2_CatLax0`), native `WeakPath(X)` with all **9 facets of Stasheff's 5-input associahedron $K_5$** (`k5Circle5Loops4CellEquiv`), **untruncated all-$\omega$ `SpanPseudoCat : PseudoCat 2`** (`circleSpanLoop3Cell_ne_id`), `CoherentWeakFunCat` prism closure over strict targets vs. the $7 \le 5$ skew postcomposition obstruction, and the **Qualified Coherence Triad** (with `CaTT` retained strictly as an external globular comparison benchmark interpreted structurally into `WeakPath(X)` via `evalCatt1InWeakPath_subst`, alongside `by cas_pasting`, `cattTermEq_sound`, & `piOmegaPasting_isContr`), full simplicial `DeltaCat1` degeneracies & `PathOut` Street-oriental lax $\omega$-functors, internalized slice-action lax functors & Bénabou monads, directed `SkewCat` & Bénabou `Bicat` $(a \circ -)$ Cayley–Yoneda self-representation, general `Bicat` morphisms, modifications, propositional `IsAdjEquivBicat`, global `YonedaStrict2Cat` biequivalence, globally univalent bicategories (`UnivCat1Bicat` 2D univalence) & `DispBicat` modular total univalence (Bicategorical SIP), native synthetic $(\infty, 1)$-categories on `StrictCat` (`grpdCat0_isUnivalentNativeInfty1Cat`, `pathCat_isUnivalentNativeInfty1Cat`, `nativeInfty1SIP`, `pointedSpace_SIP`, spine-normalized `StructCat` Algebraic SIP `monoidCat_isUnivalentNativeInfty1Cat` & `freeForgetMonoidAdj`, & `nativeInfty1Nerve` equivalence with `IsCompleteAllNSegalSpace`), all-$n$ Rezk Complete Segal $(\infty, 1)$-spaces & `Strict2Cat` / weak `Bicat` Duskin thin 2-complicial $(\infty, 2)$ nerves, Grothendieck sheafification (Locality Theorem 20.1), and homological algebra (general 6-term Snake & nonsplit LES).
2. **Volume I — Synthetic & Computational Higher Algebra (`1.1.0-endash`, Ch. 1–28, `49/49` Lurie *Higher Algebra* / *Symmetry* items proved)**: Spectra `Sp` & generalized cohomology, stable $(\infty,1)$-categories & the Abelian Heart Theorem (`HA 1.2.1.11`), Day convolution, Barr–Beck monadicity, dualizability & traces, Kähler differentials & the cotangent complex $\mathbb{L}_{B/A}$, Schreier–Sims / Todd–Coxeter LCF group theory (`by cas_group`), Morita/Azumaya algebras, free loop spaces $\mathcal{L}X = X^{S^1}$ & cyclic homology (`by cas_cyclic`), six-functor recollement & Verdier duality, Harder–Narasimhan filtrations & Bost slope vanishing, Fock–Gram / Weil representation / Rallis seesaw (`by cas_theta`), Smith Normal Form & DVR cokernel colengths (`by cas_smith`), finite Fourier–Gauss duality (`by cas_gauss`), regular Cauchy reals $\mathbb{R}_{\mathrm{Cauchy}}$ & forward-Taylor Dirichlet $\eta(s)$, choice-free spherical Behrend 3-AP-free sets, and Hilbert–Schmidt dispersion / Wolsey submodular greedy closure.
3. **Volume II — Synthetic & Computational Algebraic Geometry (`0.8.0-endash`, Ch. 1–26 + Appendices B & C, `55/55` Stacks/EGA/SGA/Weil/RH items proved & `39/39` 4-status `rh-spine-map.json` v2 concordance)**: Functor-of-points $\mathrm{Spec}(A)$, contravariant `QCoh` tensor-pullback `PseudoFunctor` (both on `Cat1` with unstraightened cloven fibration $\mathrm{QCoh}_{\mathrm{fib}} \to \mathrm{Aff}$, `@[stacks "023T"]`, and directly on native `StrictCat 1` `AffSchemeCat` / `RModCat` via `qcohNativeAdjunction`, `qcohNativePullbackPseudo`, & first-class `QCohNativePseudoFun : PseudoFun (Op AffSchemeCat) (CatCart 1)`), pseudofunctorial chart descent, & faithfully flat `fppf` Amitsur descent, $\mathrm{Pic}(\mathbb{P}^1_R) \cong \mathbb{Z}$, Euler exact sequence & Serre duality, Gröbner Hilbert–Serre polynomials (`by cas_hilbert`), synthetic tangent bundles $TX = X^{\mathbb{D}}$, $K_0(\mathbb{P}^1_R) \cong \mathbb{Z}^2$, algebraic de Rham / Connes–HKR (`by cas_derham`), $\lambda$-rings & Grothendieck–Riemann–Roch, Joyal $\delta$-rings & Witt vectors $W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$, Lefschetz–Weil Frobenius traces (`by cas_lefschetz`), higher jets $\mathbb{D}_m$ & Hasse derivatives, sharp genus-1 Hasse curve RH ($t^2 \le 4q$), the **`2611.00789v1` short sign-only Deligne Frobenius Weil bound** modulo pre-1993 étale/Weak-Lefschetz geometry, and the de-seamed **5-Engine Constructive Zeta & Dirichlet GRH Spine** with universal `0`-axiom toy-model inhabitation (`sernau_bridge_toy_model_inhabited`).
4. **Volume III — Synthetic & Higher Computability Theory (`1.0.0-endash`, Ch. 1–18 + Appendices A & B, `18/18` `higher-computability-map.json` items proved)**: Kraus–Escardó `FirstHit` dominances, oriented Mealy transducers, `FunCatLax` (`FunctorLax`) stateless clock families vs. genuinely non-strict $2\times$ clock-divider `NormalLaxFunctor2` & native `ClockDiv2Native : NormalLaxFun DiscreteNatAddCat OrderedNatAddCat` (`clockDiv2NormalLaxFunctor`, `clockDiv2Native_compositor_non_omegaEquiv`, & `phaseDiv2Mealy`), Joyal–Street–Verity feedback traces, $S^1$ / $C_4 \to C_2$ / $K(\mathbb{Z}, 2)$ coherent search obstructions, `WType` universal evaluator (`codeS11` by `rfl`), Markov-free halting/Rice/totality/co-halting obstructions, Kleene's Second Recursion Theorem in the `ua` semantic equalizer & live 17-tick quine, higher PCAs & Blum–Swan realizers (`by cas_pca`, `by cas_trace`, `by cas_realizer`), higher assemblies & Turing categories, choice-free Hyland's Effective Topos $\mathcal{E}\mathrm{ff}$ ($\neg\mathrm{LEM}$, $\neg\neg$-topology, Post's theorem), native Boolean univalence obstruction vs. 6-tick $C_2$-tracked `ua(xor)`, Internal Church's Thesis, the Cantor–Russell Full-Witness No-Classifier Theorem, and Specker Cauchy real zero-test undecidability.

---

## 1. Motivation: Collapsing the Logical-Framework & `Q`-Ladder Detour

Formalizing higher category theory, algebraic topology, and arithmetic algebraic geometry in proof assistants traditionally confronts a trilemma:

1. **Analytic Models Over Classical Set/Type Theory**: Encoding $(\infty,1)$-categories as quasi-categories (Joyal–Lurie) in classical type theory requires extensive combinatorial horn-filling infrastructure and routinely invokes non-computational choice (`Classical.choice`), severing definitional computation from categorical universal properties.
2. **Purely Groupoidal Synthetic Foundations**: Homotopy Type Theory (HoTT) treats invertible paths natively, yet every morphism in a pure HoTT type is invertible, precluding native directed functors, adjunctions, lax transformations, or non-invertible monoids without re-encoding categories analytically.
3. **Rewrite-Rule Logical-Framework Encodings**: Earlier logical-framework formalizations (`emdash` v3.2 in Lambdapi, ~27.1k LOC, 1,156 rewrite rules, 210 unification hints) showed that functorial type theory expresses directed categories synthetically, but required a ~3,000-line profunctor/`Q`-valued identity ladder (`UProf`, `homd_id_int`, iterated `TotalOp`) and an external OCaml rewrite checker.

**`endash` resolves all three obstacles simultaneously** by implementing settled functorial type theory directly as a **bidirectional TypeScript Glued-NbE kernel** whose trusted core checks explicit proof terms without metavariables, unification hints, or postulated axioms (`GlobalEnv` tracks transitive `axiomsUsed` sets in $O(1)$ and enforces static proof/data separation via `THEOREM_DATA_PROJECTION`).

---

## 2. Six Structural Safeguards of the Direct Glued-NbE Calculus

1. **`StrictCat(u)` vs. `GrayCat(u)` Stratification & Emergent Biclosed Gray Composition**: `CatCart(u)` lives in `StrictCat` (where middle-four interchange holds judgmentally), whereas `CatLax(u)` lives in `GrayCat` (where Cartesian diagonal contraction is statically rejected, preserving distinct horizontal whiskering paths `GrayInterchanger.whiskering_ne`), while Kernel `v2.3.0` `compGrayCart` ($[B, D]_{\mathrm{lax}} \to \mathsf{FunCatLax}([A, B]_{\mathrm{cart}}, [A, D]_{\mathrm{lax}})$) and Crans–Gray biclosed `compGray` / `compGrayOplax` ($[B, D]_m \to \mathsf{FunCat}_m([A, B]_m, [A, D]_m)$) extract the Gray interchanger modification judgmentally from `.laxity`.
2. **Canonical Bitstream Duality $\mathcal{D} \cong \mathbb{Z}_2^\omega$**: Dimension-1 `Op` ($T$) and total `TotalOp` ($O$) generate $\mathcal{D}$, represented canonically as `{ diff: bigint, tail: boolean }` and closed in $O(1)$ bitwise operations under `homShift` and `familyBaseShift` ($T \mapsto C_2 \mapsto C_3 \mapsto \dots$).
3. **Bunched Modal Contexts `,` vs. `;` & Ordered `k`-Stage Gray Currying**: Comma bunches `,` curry into `Cart(A, B)` while semicolon stages `;` curry into `Functor(A, B)` / `Functord(E, D)` and arbitrary `k`-stage Gray functor categories `FunCatLax` / `FunCatOplax`, evaluating ordered multi-stage Gray applications while statically rejecting cross-stage exchange (`STAGE_EXCHANGE_FORBIDDEN`) and ill-moded diagonal `Hom_A(x, x)` (`LAX_DIAGONAL_FORBIDDEN`).
4. **Generic Functorial Variables $\mathbf{x} :^f A$**: Functor conversion $F \equiv G : A \to B$ evaluates $F(\mathbf{x})$ and $G(\mathbf{x})$ at a fresh functorial neutral variable in $O(1)$ steps while computing higher `.atHom` actions lazily via `lift` / `laxLift` (distinguishing $\mathrm{id}_{\mathrm{WalkingEnd}} \not\equiv \mathrm{Const}(\mathrm{base})$ even though $\mathrm{Obj}(\mathrm{WalkingEnd}) \equiv \mathbf{1}$).
5. **Substitution-Stable Došen Spines & `Q`-Free `Transf(±)` / `Sigma(±)`**: Morphisms normalize to associative spines $[f_n, \dots, f_1]$ with strict Leibniz transformation action and 2-periodic polarized Grothendieck constructions $\Sigma^\pm(K, E)$, making open-family $\Sigma(\pm)$ associativity and Yoneda `PathOut` $\beta$-laws hold judgmentally by `refl`.
6. **Topological-Height Glued NbE & `BigInt` `v-nat-lit`**: Global definitions carry topological height $h(d)$ and evaluate lazily as glued nodes with $O(1)$ speculative same-head congruence and height-ordered fallback forcing, paired with `BigInt` `v-nat-lit` numerals and `@[simpl_nomatch]` / `#probe` unfolding controls (`5.6×–14.3×` faster `.en` builds and `2.42×` smaller `.ensnap` DAG bundles with 100% definitional completeness).

---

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
open weak maps retain comparison data. The indexed equivalence and full
weak simplicial action remain separate questions.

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
- **Functorial Transducers, Non-Strict Clock Dividers, Coherent Search, Universal `WType` Evaluator, & Semantic Recursion**: Kraus–Escardó `CanonicalHit P ≃ Halts P`, Mealy stream composition, `FunCatLax` (`FunctorLax`) stateless clock families vs. genuinely non-strict $2\times$ clock-divider `NormalLaxFunctor2` (`clockDiv2NormalLaxFunctor`, `clockDiv2_refutes_strict`, `phaseDiv2Mealy`), Joyal–Street–Verity feedback trace (`immediateExit` vs. `perpetualLoop`), $S^1$ / $C_4 \to C_2$ / $K(\mathbb{Z}, 2)$ coherent search obstructions, `WType` `CodeVal` universal evaluator (`codeS11` in 6 ticks by `rfl`), Markov-free halting/Rice/totality/co-halting obstructions, Kleene's Second Recursion Theorem in `SemanticHaltsEqualizer` via `ua` + live 17-tick quine, and higher PCAs (`circleFreeComb_not_isSet`, `abstractVar`, Blum–Swan realizers via `by cas_pca` / `cas_trace` / `cas_realizer`).
- **Higher Assemblies, Hyland's $\mathcal{E}\mathrm{ff}$, Boolean `ua(xor)`, Church's Thesis, & Classifier Obstructions**: `Nat`-uniform `truncWitnessAssembly`, Cockett–Hofstra Turing factorization, choice-free `SetQuot` PER objects in $\mathcal{E}\mathrm{ff}$ (`eff_internal_lem_refuted`), `realizNotNot` & Post's theorem, `native_boolean_univalence_obstruction` vs. 6-tick `trackedBoolTransport_correct` (`uaXor`), `internal_church_thesis` & `no_extensional_index_selector`, both localized and unconditional Cantor–Russell Full-Witness No-Classifier Theorems (`classifier_obstruction_unconditional`), and Specker Cauchy real zero-test undecidability.

---

## 4. Public Library SHA-256 Pins

Every public library source file below is distributed verbatim in [`stdlib/`](./stdlib/) and `@hotdocx/endash-stdlib`, with `0` postulated axioms:

| Layer / Module | Public Path | Witness `0`-Axiom Symbol | SHA-256 Digest |
| --- | --- | --- | --- |
| Higher Algebra `.en` Showcase | `stdlib/en/HigherAlgebraShowcase.en` | `SpectralSeq.ahss_ku_rp2_torsion_cert` | `cfcd6644780231cb399338ef670ff1b6dbf11749d1750b06c733647994eb404e` |
| Sign-Only Deligne Weil Bound | `stdlib/en/AlgebraicGeometry/DeligneSignOnlyWeilBound.en` | `AlgebraicGeometry.deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz` | `162a669b3ad53d157661011a3430d18bdb6737dce580e39a77aeb52983097a31` |
| Spherical Behrend & `ColengthDvd` | `stdlib/en/HigherAlgebra/BehrendSparsityAndColengthDvd.en` | `HigherAlgebra.exists_spherical_behrend_three_term_free` | `51289944a1a889aa98101e3d95fadf0221f36b6d73db0509b0ab0374db913c92` |
| `PrimeSums`, Dispersion, & Wolsey | `stdlib/en/HigherAlgebra/PrimeSumsDispersionWolsey.en` | `HigherAlgebra.enough_forms_of_hs_dispersion` | `9699dd63f7e480c7ecff8e09c949cf9992d0eb472738a8a63876bafcca386fc0` |
| De-Seamed Constructive Zeta Spine | `stdlib/en/AlgebraicGeometry/ConstructiveZetaSpine.en` | `AlgebraicGeometry.sernau_bridge_toy_model_inhabited` | `d11efdffb134b3ba643be4353c0e55f4753acea8d3f03aa1478bdb80a043c65a` |
| Higher Computability `.en` Showcase | `stdlib/en/ComputabilityShowcase.en` | `ComputabilityShowcase.vol3_higher_computability_capstone` | `1ec50692db3080cab20658543c829dd33989acafd5cc23860a178078e789ae31` |
| Full-Witness Classifier Obstruction | `stdlib/en/Realizability/ClassifierObstruction.en` | `Realizability.classifier_obstruction_unconditional` | `4de5f26f6ef5dae35c0f366ac600bb21e1d477c507c6119d699df034b110bc5a` |
| Non-Strict Higher Category Showcase | `stdlib/en/NonStrictHigherCategoryShowcase.en` | `Showcase.NonStrictHigherCategory.cayley_yoneda_extracts_associator_rfl` | `e6b7a7624a9d161f33701e5f83f72aa4e23fb11e7c0ff83fbfb5c9fb69b17594` |
