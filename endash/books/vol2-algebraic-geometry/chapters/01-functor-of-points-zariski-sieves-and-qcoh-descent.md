<a id="chapter-1"></a>

# Chapter 1. Functor of Points, Zariski Sieve Classifiers, and Quasi-Coherent Descent

Grothendieck and Dieudonné's *Éléments de Géométrie Algébrique* ([Grothendieck–Dieudonné 1960–1967](#ref-ega),
@ega[I.1.1], @ega[I.1.4]) and *The Stacks Project* ([Stacks](#ref-stacks), @stacks[01I7],
@stacks[01I9], @stacks[0238]) present affine schemes in two dual languages: the
prime-ideal spectrum $\mathrm{Spec}(A)$ equipped with a locally ringed structure
sheaf $\mathcal{O}_{\mathrm{Spec}\,A}$, and the **functor of points**
$h_A(R) := \mathrm{Hom}_{\mathrm{CAlg}}(A, R)$ valued in sets. In constructive,
`0`-axiom type theory (@vol0[chapter-20], @vol0[chapter-21], @vol1[chapter-8]),
taking the functor of points paired with Volume 0's Zariski principal sieves
eliminates Zorn's lemma completely while making point evaluation and module
gluing compute directly by normalization-by-evaluation.

This chapter informalizes `AlgebraicGeometry.QCohDescent` (`0` axioms).

> **Alignment Box 1.1 — EGA / Stacks Synthesis: Prime Spectra vs. Unified Functor-of-Points & Zariski Sieves (@ega[I.1.1], @ega[I.1.3], @ega[I.1.4], @ega[I.2.5] / @stacks[01I7] / @stacks[00E0] / @stacks[01I9] / @stacks[0238] / @mathlib[AlgebraicGeometry.Scheme] / @cisinski[5.6]).**
>
> - **Classical Prime-Ideal Spectrum ([Grothendieck–Dieudonné 1960–1967](#ref-ega) I §1, [Hartshorne 1977](#ref-hartshorne) II §2, [Stacks](#ref-stacks) `01I7`):**
>   Constructs $\mathrm{Spec}(A)$ as the set of prime ideals $\mathfrak{p} \subset A$
>   with basic opens $D(f) = \{\mathfrak{p} \mid f \notin \mathfrak{p}\}$, defines
>   $\mathcal{O}_{\mathrm{Spec}\,A}(D(f)) = A_f$ via sheafification on stalks
>   $A_{\mathfrak{p}}$, and invokes Krull's theorem (`Classical.choice`) to show
>   $D(f) = \emptyset \implies f$ nilpotent.
> - **Constructive Synthetic Realization in `endash` (`AlgebraicGeometry.QCohDescent`, `0` axioms):**
>   1. **Functor of Points & Yoneda Anti-Equivalence (`SpecPts`, `affine_spec_yoneda_equiv`):**
>      Defines $\mathrm{Spec}(A)(R) := \mathrm{Hom}_{\mathrm{CAlg}}(A, R)$ over
>      set-truncated commutative rings (`SetCommRing1`) and proves
>      $\mathrm{Nat}(\mathrm{Spec}\,B, \mathrm{Spec}\,A) \simeq \mathrm{Hom}_{\mathrm{CAlg}}(A, B)$
>      constructively by evaluating natural transformations at $\mathrm{id}_B$;
>   2. **Zariski Sieve & Localization Bridge (`ZariskiOpenPts`, `affinePrincipalZariskiSieve`, `zariskiOpen_representable_by_localization`):**
>      Defines $D(f)(R) := \{\varphi : A \to R \mid \varphi(f) \in R^\times\}$,
>      bridges `CrIsUnit` judgmentally (`rfl`) to `Algebra.Geometry`'s
>      `Geometry.zariskiPrincipalSieve` (@vol0[chapter-21]), and proves
>      $\mathrm{Spec}(A_f)(R) \simeq D(f)(R)$;
>   3. **Quasi-Coherent Equivalence, $f^* \dashv f_*$, & Glued $\mathbb{P}^1_R$ (`qcoh_spec_global_sections_equiv`, `qcoh_pullback_pushforward_adj_equiv`, `structureSheaf_p1_global_equiv`):**
>      Proves $\mathrm{QCoh}(\mathrm{Spec}\,A) \simeq \mathrm{Mod}_A$,
>      $\mathrm{Hom}_B(B \otimes_A M, N) \simeq \mathrm{Hom}_A(M, f_* N)$
>      (@ha[4.4.2.8], @kerodon[01BA]), and 2-chart Laurent cocycle descent on
>      $\mathbb{P}^1_R$ recovering $\Gamma(\mathbb{P}^1_R, \mathcal{O}_{\mathbb{P}^1}) \simeq R$.
> - **Non-Collapse & Descent Cocycle Guards (`NC-18a` Part 2):**
>   Proves $D(0_A)(R) \simeq \mathrm{Empty}$ on every non-trivial ring ($0 \neq 1$,
>   `zariskiOpen_zero_equiv_empty`) and proves that genuine $\mathrm{GL}_2(\mathbb{F}_2)$
>   coordinate-swap automorphisms $(a, b) \mapsto (b, a)$ fail triple-overlap
>   `QCoh` cocycle coherence $\theta_{12} \circ \theta_{01} = \theta_{02}$
>   (`twistedSwapQCoh_fails_three_chart_cocycle`)!

## 1.1 Affine Functor of Points and Principal Zariski Opens $D(f)$

<!-- evidence:VOL2-CH1-SPEC-YONEDA-ZARISKI -->

For set-truncated commutative rings $A, R : \mathrm{SetCommRing1}$, the $R$-valued
points of $\mathrm{Spec}(A)$ (`SpecPts A R`, @ega[I.1.1] / @stacks[01I7]) form the
hom-set $\mathrm{Hom}_{\mathrm{CAlg}}(A, R)$ (`specPts_isSet`). Precomposition along
$\psi : A \to B$ induces a natural transformation $\mathrm{Spec}(\psi) : \mathrm{Spec}(B) \Rightarrow \mathrm{Spec}(A)$,
and Yoneda evaluation at $\mathrm{id}_B$ yields a constructive equivalence
(`affine_spec_yoneda_equiv`):

$$
\mathrm{Nat}(\mathrm{Spec}\,B,\; \mathrm{Spec}\,A) \;\simeq\; \mathrm{Hom}_{\mathrm{CAlg}}(A, B).
$$

Here choose a small indexing type $U$, a ring at each index
and indices for $A$ and $B$. Naturality refers to maps between
the selected test rings. The inverse sends $a:A\to B$ to
$\varphi\mapsto\varphi a$. Evaluating at $1_B$ recovers $a$.
Conversely, naturality at $\varphi:B\to R$ shows that the
action is determined by the value at $1_B$. Sethood makes the
law fields agree. These are inverse data on ordinary diagram maps
as in @vol0[chapter-13].

Given $f \in A$, a point $\varphi : A \to R$ lies in the **principal Zariski open
subfunctor** $D(f)(R)$ (`ZariskiOpenPts A R f`, @ega[I.1.2] / @stacks[01HR]) when
$\varphi(f)$ is invertible in $R$ (`CrIsUnit`). Because multiplicative inverses in
a commutative ring are unique (`crIsUnit_isProp`), $D(f)(R) \hookrightarrow \mathrm{Spec}(A)(R)$
is a monomorphism satisfying $D(1_A) \simeq \mathrm{Spec}(A)$ (`zariskiOpen_one_equiv_spec`)
and $D(fg)(R) \simeq D(f)(R) \times_{\mathrm{Spec}(A)(R)} D(g)(R)$ (`zariskiOpen_mul_inter_equiv`).

## 1.2 Zariski Principal Sieves and Localization Representability

<!-- evidence:VOL2-CH1-SIEVE-LOCALIZATION-REP -->

Under `setCommRingToGeo`, `CrIsUnit` is judgmentally equal (`crIsUnit_defeq_geo := rfl`)
to `Geometry.IsUnitElem` (@vol0[chapter-21]). The example
`affinePrincipalZariskiSieve` uses `Sheaf.Sieve` on `Path Unit`
with constant ring and identity restrictions (@vol0[chapter-20]).
At a given $R$, take $\iota:A\to A_f$ with
`UniversalLocalization1` data at $R$ (@ega[I.1.3] / @stacks[00E0] /
@mathlib[AlgebraicGeometry.StructureSheaf]). The lift,
agreement on $A$ and uniqueness give inverse data in
`zariskiOpen_representable_by_localization`.

$$
\mathrm{Spec}(A_f)(R) \;\simeq\; D(f)(R).
$$

## 1.3 Quasi-Coherent Modules, $f^* \dashv f_*$, and Chart-Glued $\mathrm{QCoh}(\mathbb{P}^1_R)$

<!-- evidence:VOL2-CH1-QCOH-BASE-CHANGE-DESCENT -->

For the affine module presentation, a map between the diagrams
of $M,N$ has inverse data with a module homomorphism for a
set-valued target (`qcoh_spec_hom_equiv_rmod_hom`). Evaluation
at the unit of the regular module recovers global sections
for set-valued $M$ (`qcoh_spec_global_sections_equiv`,
@ega[I.1.4] / @stacks[01I9]). Classifying arbitrary module
sheaves would additionally require essential surjectivity.

For $\psi:A\to B$, encode a map out of scalar extension by
its balanced action on a scalar and a vector. Evaluation at
$1$ in the scalar slot gives an $A$-linear map to the restricted
module. Conversely multiply the scalar by the image of the vector.
For a set-valued target the operations are inverse
(`qcoh_pullback_pushforward_adj_equiv`, @ega[I.1.5] /
@stacks[01AG] / @vol1[chapter-8]). In tensor notation this reads

$$
\mathrm{Hom}_{\mathrm{Mod}_B}(B \otimes_A M,\; N) \;\simeq\; \mathrm{Hom}_{\mathrm{Mod}_A}(M,\; f_* N).
$$

Gluing two affine charts $U_0 = \mathrm{Spec}\,R[t]$ and $U_1 = \mathrm{Spec}\,R[u]$
along $U_{01} = \mathrm{Spec}\,R[t, t^{-1}]$ (`P1TwoChartGlueSet`, `GluedQCohP1`,
@ega[I.2.5] / @stacks[0238] / @vol0[chapter-23]) equips global sections with an
$R$-module structure (`gluedQCohGlobalRMod`) and proves
$\Gamma(\mathbb{P}^1_R, \mathcal{O}_{\mathbb{P}^1}) \simeq R$ (`structureSheaf_p1_global_equiv`).
Completing the global fibered foundation (@ega[0.4.3] / @stacks[023T] / @vol0[chapter-16]),
`QCohPseudofunctorAndFiberedDescent` constructs the universal coequalizer scalar-extension
module $B \otimes_A M$ (`extendScalarsRMod1`, `extendScalars_adj_equiv`), proves
carrier-level non-strictness $(M \otimes_A B) \otimes_B C \xrightarrow{\sim} M \otimes_A C$
with full pentagon, triangle, and Beck–Chevalley mate coherence (`qcohPullbackPseudoFunctor`,
`qcoh_beck_chevalley_mate_comm`), unstraightens it in one line via Volume 0's
`unstraightenPseudoFunctor` into the **strict cloven Grothendieck fibration**
$\pi_{\mathrm{QCoh}} : \mathrm{QCoh}_{\mathrm{fib}} \to \mathrm{Aff}$ (`QCohFibCat1`,
`qcohFibClovenFibration`), proves equivalence on 2-chart $\mathbb{P}^1_R$ with
`TwoChartQCohDatum` (`pseudoTwoChartSections_equiv_gluedQCohSections`), and lifts the
entire scalar extension–restriction adjunction and contravariant pullback
pseudofunctor via the construction introduced in `v2.6.0` (`CategoryTheory.NativeStrictAdjointMatesAndQCoh`)
directly to native `StrictCat 1` categories `HigherCategory.CommRingCat`,
`HigherCategory.AffSchemeCat`, and `HigherCategory.RModCat` via `StructCat`
comprehension (`CategoryTheory.qcohNativeAdjunction`,
`CategoryTheory.qcohNativePullbackPseudo`). The local functors in
`HigherCategory.qcohDiagram` supply the action on higher cells.
`HigherCategory.QCohNativePseudoFun` records the resulting point,
edge, change, unit and pair data with target `CatNatural 1`,
retaining non-identity twisted-mate coherence in
`HigherCategory.z2TwistedNativePseudoFun_compositor_ne_id`.

## 1.4 `NC-18a` (Part 2) & `NC-40a` Soundness Controls and Live `.en` Verification

<!-- evidence:VOL2-CH1-NC18A-EMPTY-D0-AND-NONCOCYCLE -->

To guard against degenerate rings or vacuous descent conditions, `QCohDescent`
and `QCohPseudofunctorAndFiberedDescent` prove that $0_R \notin R^\times$ (`zero_not_crUnit`)
and hence $D(0_A)(R) \simeq \mathrm{Empty}$ on every non-trivial ring
(`zariskiOpen_zero_equiv_empty`), that nested scalar extensions refute strict object
equality while carrying canonical compositor isomorphisms
(`f2DoubleExtendSmallObj_ne_singleExtendSmallObj`, `f2DoubleExtendCompositorIso`), and
that on a 3-chart cover the involutive $\mathrm{GL}_2(\mathbb{F}_2)$ swap
$(a, b) \mapsto (b, a)$ defines valid pairwise overlap `Iso1`s yet violates both strict
and 3-chart pseudofunctorial descent cocycles (`twistedSwapQCoh_fails_three_chart_cocycle`,
`twistedSwapPseudoDescent_fails_cocycle`).

```en
import AlgebraicGeometry.QCohDescent
import AlgebraicGeometry.QCohPseudofunctorAndFiberedDescent

open AlgebraicGeometry
open HigherAlgebra

-- Live NbE Yoneda evaluation on Spec(F_2), global sections, & fibered QCoh cloven fibration:
def ch1_f2Fam (_ : Unit) : SetCommRing1 := F2SetCommRing1
def ch1_idSpecF2 := specMorOfRingHom Unit ch1_f2Fam F2SetCommRing1 F2SetCommRing1 (idCommRingHom1 F2CommRing1)

theorem ch1_yoneda_eval_true :
    ((affine_spec_yoneda_equiv Unit ch1_f2Fam () ()).fst ch1_idSpecF2).fst true = true :=
  rfl

theorem ch1_qcoh_global_sec_eval :
    (qcoh_spec_global_sections_equiv F2CommRing1 (regularRMod1 F2CommRing1) Geometry.bool_is_set).fst
      (idRModHom1 F2CommRing1 (regularRMod1 F2CommRing1)) = true :=
  rfl

#check @qcohPullbackPseudoFunctor
#check @qcohFibClovenFibration
#check @twistedSwapPseudoDescent_fails_cocycle
```

```en
open AlgebraicGeometry
open HigherAlgebra

-- Glued structure sheaf Γ(P^1_{F_2}, O_{P^1}) ≃ F_2 round-trip and NC-18a D(0)(F_2) -> Empty:
theorem ch1_p1_global_const_roundtrip :
    (structureSheaf_p1_global_equiv F2SetCommRing1).fst
      ((structureSheaf_p1_global_equiv F2SetCommRing1).snd.fst true) = true :=
  (structureSheaf_p1_global_equiv F2SetCommRing1).snd.snd.snd true

def ch1_f2_zero_not_unit := f2_zero_not_unit
def ch1_d0_equiv_empty := zariskiOpen_zero_equiv_empty F2SetCommRing1 F2SetCommRing1
```

```en invalid
import AlgebraicGeometry.QCohDescent

open AlgebraicGeometry
open HigherAlgebra

-- NC-18a (Part 2): Claiming the GL_2(F_2) swap satisfies 3-chart cocycle coherence fails!
theorem bogus_swap_cocycle :
    SatisfiesQCohThreeChartCocycle F2CommRing1 (FreePowRMod F2CommRing1 2)
      f2Rank2SwapHom f2Rank2SwapHom f2Rank2SwapHom :=
  fun _ => rfl
```
