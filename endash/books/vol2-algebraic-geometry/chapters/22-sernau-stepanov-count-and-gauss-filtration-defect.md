<a id="chapter-22"></a>

# 22. Constructive Correlation: Sernau's Local-Ring `stepanov_count`, Multivariate `gaussFiltration`, and Extreme-Term Defect Shift (`RootLemma`)

In Chapter 15 ([#chapter-15](#chapter-15)) and Chapter 21 ([#chapter-21](#chapter-21)), we proved characteristic-free Hasse–Schmidt multiplicity $(x - a)^m \mid p(x)$ and the universal distinct-root multiplicity bound `universal_hasse_distinct_roots_multiplicity_bound` ($m \lvert S\rvert \le \deg p$ under `PairwiseUnitDiff`). In `HeckePower/RootLemma.lean` of [Sernau 2026](#ref-sernau-grh), **the exact same Hasse–Stepanov multiplicity mechanism** drives the arithmetic correlation step of **Dirichlet GRH**—except that upstream Lean 4 invokes `Function.surjInv` (`RootLemma.lean:68`) and `Set.exists_min_image` (`:1022`), pulling in `Classical.choice` and `LEM`.

In `AlgebraicGeometry.SernauRootLemma` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0 LOC` TCB delta), we establish a **100% choice-free constructive transfer** of Sernau's `RootLemma` (@stacks[09CL], @ega[IV.16.8], @rh[UpperBound.ElementaryDivisors.RootLemma]):

1. **Local-Ring Residue-Lift `stepanov_count` (`FiniteResidueLiftData1`, `stepanov_count`, `stepanov_count_sharp_boundary_z4_to_f2`)**: Replacing `surjInv` with explicit finite residue representatives and local-ring unit-difference transport along $\iota : W \to R$ to prove $E \cdot \lvert k_W\rvert \le \deg\Phi$, certified at the sharp boundary $W = \mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{F}_2$, $\Phi = X^2(X-1)^2$, $E = 2$ ($2 \cdot 2 = 4 = \deg\Phi$);
2. **Exact Rational Ceilings, `adicFiltration`, & Multivariate `gaussFiltration` (`ratNatCeil`, `adicFiltration`, `MvPoly1`, `gaussFiltration`, `weight_zeroOrder_mul_card_le`, `defect_nonpos_of_extreme_term`)**: Formalizing rational-weighted Gauss filtrations on finite-support multivariate polynomials `MvPoly1` over `ExactRat1` (explicitly distinct from @vol1[chapter-22] and @vol1[chapter-24]'s finite-group Fourier–Gauss operator `gaussOp_dual_comp_general_finite_group`!);
3. **Choice-Free Defect Shift (`mem_gaussFiltration_sub_defect_div_three`)**: Replacing `Set.exists_min_image` with structural recursion over finite violating support candidates via decidable `rat_le_or_lt`, while crediting **only** these proved `RootLemma` theorems as `proved-0-axioms-universal` (keeping unported Hecke-edge operator packaging honestly in `bridge-hypothesis-boundary`).

---

## 22.1 Finite-Residue Local-Ring Unit Transport and `stepanov_count` (`RootLemma.lean:61-80`)

<!-- evidence:VOL2-CH22-LOCAL-RING-STEPANOV-COUNT -->

Let $\iota : W \to R$ be a `CommRingHom1` from a local ring $W$ with finite residue lifts `L : FiniteResidueLiftData1 W` (`reps : List (crCar W)` whose pairwise differences map to nonzero elements of the residue field, hence units in $W$ by local-ring unit reflection `localRing_pairwiseUnitDiff_of_distinct_residues`):

1. **Taylor Power Divisibility $\to$ Hasse Vanishing (`TaylorPowDividesAt`, `commRingHom1_maps_unit`, `commRingHom1_maps_pairwiseUnitDiff`)**:
   Whenever $(X - \iota(w))^E \mid \Phi(X)$ in $R[X]$ for every lift $w \in \mathrm{reps}$, Chapter 15's `hasse_vanishes_of_linearPow` transfers vanishing of $\mathcal{D}^{(k)}\Phi(\iota(w))$ for all $k < E$, and `commRingHom1_maps_pairwiseUnitDiff` transports `PairwiseUnitDiff` from $W$ to $\iota(\mathrm{reps}) \subset R$;
2. **Local-Ring `stepanov_count` & Sharp $W = \mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{F}_2$ Boundary (`stepanov_count`, `stepanov_count_sharp_boundary_z4_to_f2`)**:
   Invoking Chapter 21's `universal_hasse_distinct_roots_multiplicity_bound` proves **`stepanov_count`**:
   $$E \cdot \lvert\mathrm{reps}\rvert \le \deg\Phi!$$
   On $W = \mathbb{Z}/4\mathbb{Z} \twoheadrightarrow R = \mathbb{F}_2$ (`reps = [0, 1]`, $1 - 0 = 1 \in (\mathbb{Z}/4\mathbb{Z})^\times$) and $\Phi(X) = X^2(X - 1)^2 = X^4 + X^2 \in \mathbb{F}_2[X]$, `stepanov_count_sharp_boundary_z4_to_f2` certifies exact sharpness $2 \cdot 2 = 4 \le \deg\Phi = 4$ (and $4 \nleq 3$)!

---

## 22.2 `ExactRat1` Multivariate `gaussFiltration`, Quotient Auxiliary Forms, and Choice-Free `mem_gaussFiltration_sub_defect_div_three`

<!-- evidence:VOL2-CH22-CHOICE-FREE-GAUSS-FILTRATION-AND-DEFECT -->

1. **Exact Ceilings, $w$-Adic Filtrations, & Weighted `gaussFiltration` (`ratNatCeil`, `adicFiltration`, `adicFiltration_isRatFiltration`, `MvPoly1`, `gaussFiltration`)**:
   For $t \in \mathbb{Q}$ (`ExactRat1`), `ratNatCeil t` computes $\lceil\max(0, t)\rceil \in \mathbb{N}$ satisfying $t \le_{\mathbb{Q}} n \iff \lceil t\rceil_+ \le n$ (`ratNatCeil_le_iff`). Setting `adicFiltration R w t x` $:\equiv (w^{\lceil t\rceil_+} \mid x)$ (`RingDvd1`) defines a genuine `IsRatFiltration1` (`adicFiltration_isRatFiltration`), and `gaussFiltration R (adicFiltration R w) omega t F` requires every monomial exponent $\alpha$ of $F : \mathrm{MvPoly1}\ R$ to satisfy $w^{\lceil t - \omega(\alpha)\rceil_+} \mid \mathrm{coeff}_\alpha(F)$.
2. **Quotient Auxiliary Reduction, Extreme-Term Defect, & Choice-Free Minimization (`QuotientAuxFormData1`, `weight_zeroOrder_mul_card_le`, `defect_nonpos_of_extreme_term`, `ConstructiveRootLemmaOrbit1`, `mem_gaussFiltration_sub_defect_div_three`)**:
   - Reducing $F$ modulo $w^{l+1}$ into a univariate specialization $\Phi \in (R/(w^{l+1}))[X]$ of degree $\le l_{\mathrm{deg}}$ (`QuotientAuxFormData1`) and applying `stepanov_count` proves **`weight_zeroOrder_mul_card_le`** (`RootLemma.lean:880`) and **`defect_nonpos_of_extreme_term`** (`:942`) whenever shifted variable weights satisfy $\frac{1}{2} \le_{\mathbb{Q}} \omega_i' - \omega_i \le_{\mathbb{Q}} 1$;
   - Given `ConstructiveRootLemmaOrbit1`, if the violating support list `lowList` is empty then membership holds immediately; if `lowList = head :: tail` is non-empty, `minCandidateOnLow` constructively selects $(g_0, \alpha^*, l^*)$ minimizing $l + \omega(\alpha)$ via `rat_le_or_lt` (**`0` `Classical.choice`, `0` `LEM`**!), verifies $\omega_i' - \omega_i \in [\frac{1}{2}, 1]$ (`omega_rise_in_half_one_of_depth_and_defect`), and contradicts `defect_nonpos_of_extreme_term` to prove **`mem_gaussFiltration_sub_defect_div_three`** (`:991`)!

---

## 22.3 Soundness Controls: Pointwise-Only Vanishing, Non-Unit $\mathbb{Z}/4\mathbb{Z}$ Lifts, & Outside-$[\frac{1}{2}, 1]$ Defect Failure (`NC-24a` Part 2)

<!-- evidence:VOL2-CH22-NC24A2-POINTWISE-NONUNIT-AND-OUTSIDE-WINDOW -->

- **Pointwise Vanishing Without Order-$2$ Taylor Divisibility (`stepanov_count_fails_on_pointwise_only_f2_x_xMinus1`)**: $\Phi(X) = X(X - 1) \in \mathbb{F}_2[X]$ ($\deg = 2$) vanishes pointwise on $\mathbb{F}_2 = \{0, 1\}$, yet $X^2 \nmid X(X - 1)$ (`TaylorPowDividesAt ... 2 -> Empty`), blocking the false bound $2 \cdot 2 = 4 \le 2$;
- **Non-Residue-Distinct Lifts `[0, 2]` in $\mathbb{Z}/4\mathbb{Z}$ (`stepanov_count_fails_for_nonresidue_lifts_z4`)**: Over $\mathbb{Z}/4\mathbb{Z}$, $2 - 0 = 2 \notin (\mathbb{Z}/4\mathbb{Z})^\times$ has identical residue mod $2$, allowing $\Phi(X) = X^2$ ($\deg = 2$) to vanish to order $2$ at both $0$ and $2$ ($2 \cdot 2 = 4 > 2$);
- **Weight Rise Outside $[\frac{1}{2}, 1]$ Refutes Extreme-Term Defect Nonpositivity (`defect_nonpos_fails_outside_half_one_window`)**: When variable weight increments drop to $0 \notin [\frac{1}{2}, 1]$, the extreme-term defect equals $+2 >_{\mathbb{Q}} 0$, refuting `defect <=_Q 0 -> Empty`.

```en
import AlgebraicGeometry.SernauRootLemma

open HigherAlgebra
open AlgebraicGeometry

-- Sharp boundary certificate W = Z/4Z -> F_2, Phi = X^2(X-1)^2, E = 2 => 4 <= 4 and ¬(4 <= 3):
theorem live_sernau_stepanov_sharp_z4_f2 :
    Prod (Nat.leProp 4 4) (Nat.leProp 4 3 -> Empty) :=
  stepanov_count_sharp_boundary_z4_to_f2

-- Choice-free multivariate Gauss filtration shift by -defect / 3 (0 axioms, 0 Classical.choice):
theorem live_gauss_filtration_defect_shift
    (W R : CommRing1)
    (liftW : FiniteResidueLiftData1 W)
    (qPred2 : Nat)
    (w : crCar R)
    (emb : CommRingHom1 W R)
    (zeroOrder poleOrder : Nat -> Nat)
    (depth : Nat -> ExactRat1)
    (v0 : ExactRat1)
    (f : MvPoly1 R)
    (orb : ConstructiveRootLemmaOrbit1 W R liftW qPred2 w emb zeroOrder poleOrder depth v0 f)
    (hf :
      forall (g : Nat),
        gaussFiltration R (adicFiltration R w) depth v0
          (@ConstructiveRootLemmaOrbit1.polyTranslate W R liftW qPred2 w emb zeroOrder poleOrder depth v0 f orb g)) :
    gaussFiltration R (adicFiltration R w)
      (fun (v : Nat) => ratSub (depth v) (ratDivSucc (defectWeightFromOrders qPred2 zeroOrder poleOrder v) 2))
      v0 f :=
  mem_gaussFiltration_sub_defect_div_three W R liftW qPred2 w emb zeroOrder poleOrder depth v0 f orb hf
```

```en invalid
import AlgebraicGeometry.SernauRootLemma

open HigherAlgebra
open AlgebraicGeometry

-- NC-24a guard: outside the [1/2, 1] weight-rise window (collapsedZeroWeights = 0),
-- mvWeightRat of defectWeightFromOrders on [0, 1] is +2 > 0, so claiming <= 0 fails!
theorem invalid_defect_outside_half_one_window :
    RatLe (mvWeightRat (defectWeightFromOrders 0 unitZeroOrder zeroPoleOrder) (0 :: 1 :: [])) ratZero :=
  ()
```
