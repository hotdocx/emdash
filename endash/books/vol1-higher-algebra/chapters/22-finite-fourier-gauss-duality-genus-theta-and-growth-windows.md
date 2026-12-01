<a id="chapter-22"></a>

# 22. Finite Fourier–Gauss Duality (`by cas_gauss`), Weighted Genus Theta Independence, and Multi-Scale `GrowthSizeBound`

Complementing Chapter 20's Heisenberg–Weil representation ([#chapter-20](#chapter-20)) and Chapter 21's pointwise `ASK <= Main + Err` slope bound ([#chapter-21](#chapter-21)), **Engine 3** of the arithmetic harmonic-analysis pipeline ([Freitag–Kiehl 1988](#ref-freitag-kiehl), @weil[FK.I.12]; [Alpöge 2026](#ref-alpoge-rh), @rh[Formalism.ThetaLiftIndependence.Statement], @rh[Formalism.SizeWindowBrackets.GrowthBoundGivesRiemannHypothesis]) solves three constructive problems: (1) inverting finite-field Gauss operators on zero-sum vectors, (2) proving that stabilizer-weighted genus theta series do not depend on the choice of class representatives, and (3) isolating the prime-sum signal $G_{\mathrm{sig}}$ via 4-character translate averaging and cancelling `SizeWindows` scales!

In this chapter (`HigherAlgebra.FiniteFourierGaussAndGrowthWindows` + `SmithAlg.GaussGrowthCert` / `by cas_gauss`, `0` axioms), we prove all three engines constructively and verify exact cyclotomic Gauss certificates over $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$ inside `src/check.ts`!

---

## 22.1 Finite-Field Gauss Operator Inversion on Zero-Sum Vectors and Genus Theta-Lift Independence

<!-- evidence:VOL1-CH22-GAUSS-DUALITY-AND-GENUS-THETA -->

1. **Gauss Operator Inversion on Zero-Sum Vectors (`gaussOp_dual_comp_on_zero_sum`, @rh[Formalism.ThetaLiftIndependence.Statement], @weil[FK.I.12])**:
   For any nontrivial additive character $\psi \neq 1$ on $\mathbb{F}_q$, the Gauss operator $\mathcal{G}_\psi(v) = \sum_{b \in \mathbb{F}_q^\times} \psi(b)\rho(b^{-1})v$ and its dual $\mathcal{G}_\psi^*$ satisfy $(\mathcal{G}_\psi \circ \mathcal{G}_\psi^*)(v) = q \cdot v - \sum_{c \in \mathbb{F}_q^\times} \rho(c)v$. Whenever $\sum_{c \in \mathbb{F}_q^\times} \rho(c)v =_{\mathbb{Z}} 0$, the discrepancy vanishes identically and $(\mathcal{G}_\psi \circ \mathcal{G}_\psi^*)(v) =_{\mathbb{Z}} \lvert\mathbb{F}_q\rvert \cdot v$!
2. **Stabilizer-Weighted Genus Class-Representative Independence (`latLift_indep_of_class_reps`)**:
   Given any commutative ring `R : CommRing1`, any isometry relation `IsoEqv : Lat -> Lat -> Type`, any isometry-invariant theta series `theta : Lat -> crCar R`, and any stabilizer-index orbit weight `orbitWeight : Lat -> crCar R`, structural induction over `PairwiseIso1 IsoEqv reps1 reps2` proves `weightedGenusThetaSum R orbitWeight theta reps1 = weightedGenusThetaSum R orbitWeight theta reps2`!

---

## 22.2 Four-Character Translate Averaging and Multi-Scale `SizeWindows` Cancellation (`GrowthSizeBound`)

<!-- evidence:VOL1-CH22-TRANSLATE-MEAN-AND-GROWTH-SIZE-BOUND -->

To extract the target prime-sum ramp signal $s_{10} = G_{\mathrm{sig}}$ on $\mathbb{Z}/2\mathbb{Z} \times H$ from nuisance character components $(s_{00}, s_{01}, s_{11})$ (@rh[Formalism.SizeWindowBrackets.GrowthBoundGivesRiemannHypothesis]):

- **Four-Character Translate Isolation (`thick_part_translate_mean_four_char`)**: Forming the alternating combination $(G(0) + G(\psi_C)) - (G(\chi_C) + G(\chi_C\psi_C))$ cancels $s_{00}, s_{01}, s_{11}$ identically in `SignedInt`, leaving **`4 · s_{10}`**;
- **`GrowthInequalityForm` & `GrowthSizeBound` (`growth_inequality_form_of_hypotheses`, `growth_size_bound_of_size_windows`)**: Chaining $4 G_{\mathrm{sig}} \le \mathrm{ASK} + \mathrm{Err}_{\mathrm{mean}}$ with Chapter 21's $\mathrm{ASK} \le \mathrm{Main} + \mathrm{Err}_{\mathrm{ask}}$ yields $4 G_{\mathrm{sig}} \le \mathrm{Main} + (\mathrm{Err}_{\mathrm{ask}} + \mathrm{Err}_{\mathrm{mean}})$. Given any multi-scale bracket `W : SizeWindow1 x0 m0 k` satisfying $(x_0+1)(m_0+1) \le k \le 2(x_0+1)(m_0+1)$ and window bound $k \cdot G_x \le k \cdot B_{\mathrm{ramp}}$, chaining both halves of `W` gives $(x_0+1)(m_0+1)\cdot G_x \le 2(x_0+1)(m_0+1)\cdot B_{\mathrm{ramp}}$ and `hn_le_mul_pos_cancel` cancels $(x_0+1)(m_0+1) \ge 1$ to prove **$G_x \le 2 \cdot B_{\mathrm{ramp}}$**!

---

## 22.3 Certified Cyclotomic Gauss Duality (`by cas_gauss`) and Soundness Controls (`NC-22b` Part 2)

<!-- evidence:VOL1-CH22-CERTIFIED-GAUSS-AND-NC22B2 -->

Inside `Cat.SpectralSeq`, `SmithAlg.GaussGrowthCert` (`by cas_gauss`) verifies in $\mathbb{Z}[X]/(\Phi_p(X))$ inside `src/check.ts` (`0` let-redexes) that `vec` is nonzero with $\sum_{c \in \mathbb{F}_p^\times} v_c = 0$, every inverse in $\mathbb{F}_p^\times$ satisfies $b \cdot b^{-1} \equiv 1 \pmod p$, $(\mathcal{G}_\psi(\mathcal{G}_\psi^* v))(x) \equiv p \cdot v(x) \pmod{\Phi_p(X)}$ for all $x \in \mathbb{F}_p^\times$, $(G_0 + G_\psi) - (G_\chi + G_{\chi\psi}) = 4 s_{10}$, and $x_{\mathrm{scale}} m_{\mathrm{mult}} \le k_{\mathrm{win}} < 2 x_{\mathrm{scale}} m_{\mathrm{mult}}$:

| Theorem (`by cas_gauss`) | `[p, psi]` | `winSpec = [x, m, k]` | Certified `[p * v_1, 4 * s_10, x * m]` |
| --- | :---: | :---: | :---: |
| `gauss_f3_psi1_growth_cert` | `[3, 1]` | `[4, 3, 15]` ($12 \le 15 < 24$) | **`[3, 12, 12]`** |
| `gauss_f5_psi2_growth_cert` | `[5, 2]` | `[5, 4, 23]` ($20 \le 23 < 40$) | **`[10, 24, 20]`** |
| `gauss_f7_psi3_growth_cert` | `[7, 3]` | `[6, 5, 34]` ($30 \le 34 < 60$) | **`[7, 20, 30]`** |

- **`NC-22b` (Part 2) Negative Controls**: On the $\mathbb{F}_3^\times$-invariant vector $v_{\mathrm{inv}} = (1, 1)$ ($1 + 1 = 2 \neq 0$), `gaussOp_fails_on_invariant_vector` proves $(\mathcal{G}_\psi \mathcal{G}_\psi^* v_{\mathrm{inv}})_1 = 1 \neq 3 \cdot 1$, and `unweighted_genus_sum_rep_dependent` proves that omitting stabilizer multiplicity weights gives $1 + 2 = 3 \neq 5 = 1\cdot 1 + 2\cdot 2$!

```en
import HigherAlgebra.FiniteFourierGaussAndGrowthWindows

open HigherAlgebra

-- Cyclotomic F_5^x Gauss operator inversion (`by cas_gauss`) paired with
-- 0-axiom SizeWindows scale cancellation (`growth_size_bound_of_size_windows`):
theorem live_gauss_f5_psi2 :
    SmithAlg.GaussGrowthCert
      (5 :: 2 :: [])
      (Int.ofNat 2 :: inr 0 :: Int.ofNat 3 :: inr 3 :: [])
      (Int.ofNat 2 :: Int.ofNat 6 :: Int.ofNat 1 :: inr 2 :: [])
      (5 :: 4 :: 23 :: [])
      (Int.ofNat 10 :: Int.ofNat 24 :: Int.ofNat 20 :: []) := by
  cas_gauss

theorem live_growth_size_bound
    (xMinus1 mMinus1 kWindow gSigX bRampX : Nat)
    (W : SizeWindow1 xMinus1 mMinus1 kWindow)
    (hWinGrowth : Nat.leProp (hnNatMulAux kWindow gSigX) (hnNatMulAux kWindow bRampX)) :
    Nat.leProp gSigX (hnNatMulAux 2 bRampX) :=
  growth_size_bound_of_size_windows xMinus1 mMinus1 kWindow gSigX bRampX W hWinGrowth
```

```en invalid
import HigherAlgebra.FiniteFourierGaussAndGrowthWindows

open HigherAlgebra

-- NC-22b guard: non-zero-sum invariant vector [1, 1] on F_3^x fails Gauss p-inversion
-- and is deterministically rejected by `SmithAlg.GaussGrowthCert` / `by cas_gauss`!
theorem invalid_gauss_invariant_vec :
    SmithAlg.GaussGrowthCert
      (3 :: 1 :: [])
      (Int.ofNat 1 :: Int.ofNat 1 :: [])
      (Int.ofNat 5 :: Int.ofNat 3 :: inr 1 :: Int.ofNat 7 :: [])
      (4 :: 3 :: 15 :: [])
      (Int.ofNat 3 :: Int.ofNat 12 :: Int.ofNat 12 :: []) := by
  cas_gauss
```
