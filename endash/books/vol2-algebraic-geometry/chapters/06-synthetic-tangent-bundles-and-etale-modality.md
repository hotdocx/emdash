<a id="chapter-6"></a>

# Chapter 6. Synthetic Tangent Bundles $TX = X^{\mathbb{D}}$, Vector-Field Lie Algebras, and the Infinitesimal Étale Modality

In Chapters 1–3, we saw that functor-of-points schemes $X : \mathrm{SetCommRing1} \to \mathrm{Type}$ avoid prime-ideal stalks while supporting Kähler differentials $\Omega^1_{B/A}$ (@vol1[chapter-11], @ega[IV.16.4] / @stacks[01V4]) and the canonical bundle $\omega_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$. A foundational insight of Grothendieck's *SGA 1* ([Grothendieck SGA 1](#ref-sga), @sga[1.I.4]), Kock–Lawvere synthetic differential geometry, and Cherubini–Coquand–Hutzler–Moeneclaey–Wärn (*Differential Geometry of Synthetic Schemes*, [Cherubini et al. 2025](#ref-cherubini-synthetic)) is that **infinitesimal geometry becomes internal exponentiation** once we probe $X$ by the **first-order formal disk** $\mathbb{D}(R) := \mathrm{Spec}(R[\varepsilon]/(\varepsilon^2))$.

In this chapter (`AlgebraicGeometry.SyntheticTangentEtale`, `0` axioms), we construct $\mathbb{D}$, define the **synthetic tangent bundle** $TX(R) := X(R[\varepsilon]/(\varepsilon^2))$, prove $T(\mathrm{Spec}_A B) \simeq \mathbb{V}(\Omega^1_{B/A})$, equip derivations / synthetic vector fields with their **Lie bracket and Jacobi identity**, formulate **formally unramified, smooth, and étale morphisms** via $\mathbb{D}$-orthogonality, and prove **$T(\mathbb{P}^1_R) \simeq \mathcal{O}_{\mathbb{P}^1}(2)$** with 3-dimensional $\mathfrak{sl}_2(R)$ global vector fields $\Gamma(\mathbb{P}^1_R, T\mathbb{P}^1) \simeq R^3$.

> **Alignment Box 6.1 — Eight-Source Synthesis: Synthetic Tangent Bundles & $\mathbb{D}$-Orthogonality (@sga[1.I.4] / @ega[IV.16.5], @ega[IV.17.1] / @stacks[0B2C], @stacks[00UQ] / @ha[7.3.4.14], @ha[7.5.1.1] / @mathlib[Algebra.DualNumber], @mathlib[RingTheory.Derivation.Lie]).**
>
> - **Classical Locally Ringed Tangent Sheaf $\mathcal{T}_{X/S} := \mathcal{H}\mathrm{om}_{\mathcal{O}_X}(\Omega^1_{X/S}, \mathcal{O}_X)$:**
>   Defines tangent vectors indirectly as duals of Kähler differentials on prime-ideal stalks and checks étaleness via local rings $\mathcal{O}_{X,x}$.
> - **Synthetic Functor-of-Points Realization in `endash` (`AlgebraicGeometry.SyntheticTangentEtale`, `0` axioms):**
>   1. **First-Order Disk $\mathbb{D}$ & Synthetic Tangent Functor (`DualNumbers1`, `formalDisk_pts_equiv_sqZero_elems`, `SyntheticTangentPts`):**
>      Instantiates Volume I's `TrivSqZeroExt1 R (regularRMod1 R)` to obtain $R[\varepsilon]/(\varepsilon^2)$ with $\mathbb{D}(R) \simeq \{d \in R \mid d^2 = 0\}$, defining $TX(R) := X(R[\varepsilon]/(\varepsilon^2))$ with basepoint projection $\pi_X$, zero section $0_X$, and functorial chain-rule differential $df : TX \to TY$ (`tangentMap_comp` by `rfl`!);
>   2. **Affine Identification $T(\mathrm{Spec}_A B) \simeq \mathbb{V}(\Omega^1_{B/A})$ (`affine_tangent_equiv_derivations`, `affine_tangent_equiv_kaehler_hom`):**
>      Proves $B \to R[\varepsilon]/(\varepsilon^2)$ decomposes uniquely as $b \mapsto x(b) + D(b)\varepsilon$ with $x \in (\mathrm{Spec}_A B)(R)$ and $D \in \mathrm{Der}_A(B, x_* R) \simeq \mathrm{Hom}_B(\Omega^1_{B/A}, x_* R)$;
>   3. **Lie Algebra of Vector Fields & $\mathbb{D}$-Étale Modality (`derivationLieBracket_jacobi`, `IsFormallyEtaleMor`, `tangentP1_equiv_o2`):**
>      Proves $[D_1, D_2] = D_1 \circ D_2 - D_2 \circ D_1$ is an $A$-derivation (second-order Leibniz cross-terms cancel!) satisfying the Jacobi identity, proves $\mathbb{D}$-étale morphisms are closed under composition and pullback, and identifies $T(\mathbb{P}^1_R) \simeq \mathcal{O}(2)$ ($\Gamma(T\mathbb{P}^1) \simeq R^3$).
> - **Characteristic-$p$ Frobenius & Non-Abelian $\mathfrak{sl}_2$ Guards (`NC-19a` Part 2):**
>   Proves the characteristic-2 Frobenius endomorphism on $\mathbb{F}_2[\varepsilon]/(\varepsilon^2)$ fails $\mathbb{D}$-étale unique lifting (`char2_frobenius_not_dEtale`: two distinct lifts of the origin!) and proves $[t\partial_t, \partial_t] = -\partial_t \neq 0$ (`p1_sl2_euler_dt_bracket_nonzero`).

## 6.1 The Infinitesimal Disk $\mathbb{D}$, $T(\mathrm{Spec}_A B) \simeq \mathbb{V}(\Omega^1_{B/A})$, and the Jacobi Identity

<!-- evidence:VOL2-CH6-SYNTHETIC-DISK-AND-TANGENT -->

<!-- evidence:VOL2-CH6-VECTOR-FIELD-LIE-JACOBI -->

Evaluating $\mathbb{D} = \mathrm{Spec}(\mathbb{Z}[\varepsilon]/(\varepsilon^2))$ on $R$ classifies square-zero elements $\mathbb{D}(R) \simeq \{d \in R \mid d^2 = 0\}$ (`formalDisk_pts_equiv_sqZero_elems`, @sga[1.I.4] / @stacks[0B2C]). For any functor $X : \mathrm{SetCommRing1} \to \mathrm{Type}$, post-composition with $p_R : R[\varepsilon]/(\varepsilon^2) \to R$ (`dualProjHom1`) and $i_R : R \to R[\varepsilon]/(\varepsilon^2)$ (`dualZeroSecHom1`) defines $\pi_X : TX \to X$ and $0_X : X \to TX$ with $\pi_X \circ 0_X = \mathrm{id}_X$ (`tangentProj_zeroSec`). On an affine $A$-scheme $\mathrm{Spec}_A(B)$, `affine_tangent_equiv_derivations` and `affine_tangent_equiv_kaehler_hom` establish (@ega[IV.16.5] / @ha[7.3.4.14]):

$$
T(\mathrm{Spec}_A B)(R) \;\simeq\; \sum_{x : (\mathrm{Spec}_A B)(R)} \mathrm{Der}_A(B, x_* R) \;\simeq\; \sum_{x : (\mathrm{Spec}_A B)(R)} \mathrm{Hom}_B(\Omega^1_{B/A}, x_* R).
$$

For endomorphism derivations $D_1, D_2 \in \mathrm{Der}_A(B, B)$ (`EndoDerivation1`), individual compositions $D_1 \circ D_2$ fail the Leibniz rule by the symmetric second-order cross-term $D_1(a) D_2(b) + D_2(a) D_1(b)$ (`endoDerivation_secondOrder_expand`). Subtracting in `derivationLieBracket` cancels these cross-terms (`endoDerivation_cross_terms_symm`), equipping $\mathrm{Der}_A(B, B)$ with a Lie bracket satisfying `[D, D] = 0`, antisymmetry (`derivationLieBracket_antisymm`), and the 12-term **Jacobi identity** (`derivationLieBracket_jacobi`, @mathlib[RingTheory.Derivation.Lie]):

$$
[D_1, [D_2, D_3]] + [D_2, [D_3, D_1]] + [D_3, [D_1, D_2]] \;=\; 0.
$$

## 6.2 $\mathbb{D}$-Orthogonal Étale Lifting, $T(\mathbb{P}^1_R) \simeq \mathcal{O}(2)$, and `NC-19a` Refutations

<!-- evidence:VOL2-CH6-D-ETALE-ORTHOGONALITY-AND-TP1 -->

<!-- evidence:VOL2-CH6-NC19A2-FROBENIUS-AND-SL2-NONABELIAN -->

A morphism $f : X \to Y$ is **formally unramified** (`IsFormallyUnramifiedMor`), **formally smooth** (`IsFormallySmoothMor`), or **formally étale** (`IsFormallyEtaleMor`, @sga[1.I.4] / @ega[IV.17.1] / @stacks[00UQ] / @ha[7.5.1.1]) when diagonal fillers across $\mathrm{Spec}(R) \hookrightarrow \mathrm{Spec}(R[\varepsilon]/(\varepsilon^2))$ are subsingleton, inhabited, or contractible. We prove stability under identity (`id_isFormallyEtaleAt`), composition (`comp_isFormallyEtaleAt`), and base-change pullback (`pullback_isFormallyEtaleAt`), verify $\mathrm{Spec}(\mathbb{F}_2 \times \mathbb{F}_2) \to \mathrm{Spec}(\mathbb{F}_2)$ is $\mathbb{D}$-étale (`f2Etale_dEtale_at_f2`), and refute $\mathbb{D}$-étaleness on the characteristic-2 Frobenius map (`char2_frobenius_not_dEtale`, `NC-19a` Part 2a).

On $\mathbb{P}^1_R = U_0 \cup U_1$ ($u = t^{-1}$), dualizing Chapter 3's $du = -t^{-2}\,dt$ yields the vector-field transition $\partial_t = -u^2 \partial_u$, proving (`tangentP1_eq_o2_in_pic`, `tangentP1_equiv_o2`, `tangentP1_global_sections_equiv_r3`):

$$
[T_{\mathbb{P}^1/R}] \;=\; [\omega_{\mathbb{P}^1/R}]^\vee \;=\; [\mathcal{O}_{\mathbb{P}^1}(2)] \in \mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R),
\qquad
\Gamma(\mathbb{P}^1_R, T_{\mathbb{P}^1/R}) \;\simeq\; \Gamma(\mathbb{P}^1_R, \mathcal{O}(2)) \;\simeq\; R^3,
$$

spanned by $\{\partial_t, t\partial_t, t^2\partial_t\}$ with non-abelian $\mathfrak{sl}_2(R)$ bracket $[t\partial_t, \partial_t] = -\partial_t \neq 0$ (`p1_sl2_euler_dt_bracket_eq_neg_dt`, `p1_sl2_euler_dt_bracket_nonzero`, `NC-19a` Part 2b).

```en
import AlgebraicGeometry.SyntheticTangentEtale

open HigherAlgebra
open AlgebraicGeometry

-- Synthetic tangent T(Spec_A B)(R) ≃ V(Ω^1_{B/A})(R), T(P^1_R) ≃ O(2),
-- 3-dimensional global vector fields Γ(P^1_R, T P^1) ≃ R^3, and NC-19a Frobenius refutation:
def live_tangent_p1_equiv_r3 (R : SetCommRing1) :
    TangentP1Sections R ≃ᵢ FreePowCar (scrRing R) 3 :=
  tangentP1_global_sections_equiv_r3 R

theorem live_p1_sl2_bracket (R : CommRing1) :
    p1Sl2LieBracket R (p1BasisEulerTDt R) (p1BasisDt R) = p1BasisNegDt R :=
  p1_sl2_euler_dt_bracket_eq_neg_dt R

theorem live_char2_frobenius_not_etale :
    IsFormallyEtaleAt
      (SpecPts F2DualSetRing1)
      (SpecPts F2DualSetRing1)
      (specPtsMap F2DualSetRing1)
      (specPtsMap F2DualSetRing1)
      frobSpecMor
      F2DualSetRing1
      F2SetCommRing1
      (dualProjHom1 F2CommRing1) -> Empty :=
  char2_frobenius_not_dEtale
```
