<a id="chapter-17"></a>

# Chapter 17. Block Laplace Determinants, Sylvester Resultants (`by cas_resultant`), Odd-Prime Lifting-the-Exponent, Interlaced Vandermonde Bounds, and Consecutive-Run Multiplicity

Extending Chapter 15's characteristic-free Hasse–Schmidt jet derivatives and discrete valuations ([#chapter-15](#chapter-15)), **Engine 2** of the arithmetic multiplicity tower ([Alpöge 2026](#ref-alpoge-rh), @rh[Formalism.ResultantValuation.ResultantConjugate], @rh[Formalism.ResultantValuation.WindowValuation], @rh[Formalism.LogVandermondeBounds.VandPlace], @rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun]; @stacks[00L1], @stacks[09CH]; @ega[IV.16.9]) transforms steep theta-series vanishing across consecutive cusp germs into the finite-place divisor gains consumed by @vol1[chapter-21]'s Smith–Bost slope cancellation!

In this chapter (`AlgebraicGeometry.ResultantsVandermondeMultiplicity` + `SmithAlg.ResultantLteCert` / `by cas_resultant`, `0` axioms), we prove $2 + 2$ **block Laplace determinant expansion**, **Bézout resultant common-evaluation bounds**, **odd-prime Lifting-the-Exponent (LTE)**, **interlaced Vandermonde inequalities**, and **`valuation_multiplicity_of_consecutive_run`**, paired with kernel-certified Sylvester resultants and the `NC-22b` failure of naive LTE at $p = 2$!

---

## 17.1 $2 + 2$ Block Laplace Expansion, Sylvester Resultant Bézout Bounds, and Odd-Prime Lifting-the-Exponent

<!-- evidence:VOL2-CH17-LAPLACE-BEZOUT-AND-ODD-LTE -->

1. **Block Laplace Expansion (`laplace_expansion_2plus2`, @rh[Formalism.ResultantValuation.ResultantConjugate], @stacks[00L1])**:
   Over every `CommRing1 R`, expanding a $4 \times 4$ matrix `M : Mat4Car R` along rows $\{0, 1\}$ decomposes $\det_4(M)$ into the signed sum of all $\binom{4}{2} = 6$ products of complementary $2 \times 2$ minors:
   $$
   \det_4(M) \;=\; m_{01} c_{23} - m_{02} c_{13} + m_{03} c_{12} + m_{12} c_{03} - m_{13} c_{02} + m_{23} c_{01};
   $$
2. **Bézout Resultant Common-Evaluation Bound (`resultant_bezout_common_eval_dvd`)**:
   Whenever $u(x) f(x) + v(x) g(x) = R \in A$ in a commutative ring equipped with `V : DiscreteValuation1 A`, evaluating at any $\alpha \in A$ and applying the ultrametric inequality proves $\min(v(f(\alpha)), v(g(\alpha))) \le v(R)$;
3. **Constructive Lifting-the-Exponent (`geom_sum_telescopes`, `lte_coprime_step`, `lte_odd_prime_step`, @rh[Formalism.ResultantValuation.WindowValuation])**:
   Factoring $u^m - 1 = (u - 1)\sum_{k=0}^{m-1} u^k$ proves both coprime valuation preservation $v_p(\sum_{k=0}^{m-1} u^k) = 0$ when $p \nmid m$ and the **odd-prime $p$-power step** $v_p(u^p - 1) = v_p(u - 1) + 1$ whenever $v_p(u - 1) \ge 1$ and $p \ge 3$ is odd, yielding $v_p(u^i - 1) = 1 + v_p(i)$ when $v_p(u - 1) = 1$!

---

## 17.2 Interlaced Log-Vandermonde Bounds and Consecutive-Run Valuation Multiplicity

<!-- evidence:VOL2-CH17-VANDERMONDE-AND-CONSECUTIVE-RUN -->

- **Interlaced Log-Vandermonde Inequalities (`vandN_succ_left`, `vandN_succ_right`, `vandN_rowPar_lower_bound`, `vandN_interlace_upper_bound`, @rh[Formalism.LogVandermondeBounds.VandPlace])**:
  Recursive symmetric pairwise distance sums satisfy exact head/tail splittings, cross-row lower bounds $c \cdot \lvert X\rvert \cdot \lvert Y\rvert \le \mathrm{vandCross}(d, Y, X)$, and interlaced gap telescoping $g_0 + g_1 \le (g_0 + g_{\mathrm{mid}}) + g_1$ saving a factor of $2$ over naive box bounds;
- **Consecutive-Run Valuation Multiplicity (`valuation_multiplicity_of_consecutive_run`, `consecutive_run_linear_divisor_gain`, @rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun], @stacks[09CH])**:
  Whenever steep theta vanishing against low-order Hilbert–Samuel sections satisfies $8 \cdot v(w) + 3 \cdot G_m \le 3 \cdot v(\theta)$, constructive `Nat` cancellation proves **both** $8 \cdot v(w) \le 3 \cdot v(\theta)$ **and** $v(w) + G_m \le v(\theta)$, with $G_m = \mathrm{sumRunGains}(\mathrm{gs}) \ge m_{\mathrm{min}} \cdot \lvert\mathrm{gs}\rvert$ growing linearly in the consecutive-run length!

---

## 17.3 Certified Sylvester Resultants (`by cas_resultant`) and Failure of Naive LTE at $p = 2$ (`NC-22b` Part 1)

<!-- evidence:VOL2-CH17-CERTIFIED-RESULTANTS-AND-NC22B1 -->

Inside `Cat.SpectralSeq`, `SmithAlg.ResultantLteCert` (`by cas_resultant`) certifies inside `src/check.ts` (`0` let-redexes) that $\operatorname{Res}(f,g) \neq 0$ equals the Sylvester determinant (verified via unimodular SNF $U S(f,g) V = \operatorname{diag}(s_1,\dots,s_{d+e})$), that strict-degree Bézout cofactors $\deg(u) < \deg(g), \deg(v) < \deg(f)$ satisfy $u(x)f(x) + v(x)g(x) = \operatorname{Res}(f,g)$ coefficient-by-coefficient, and that odd-prime LTE $v_p(u^i - 1) = 1 + v_p(i)$ holds:

| Certified Theorem (`by cas_resultant`) | $(f(x), g(x))$ | `lteSpec = [p, u, i]` | Certified `[Res(f,g), v_p(Res), v_p(u^i - 1)]` |
| --- | :---: | :---: | :---: |
| `res_quad_lin_p3_cert` | $(x^2 + 2,\; x - 1)$ | `[3, 4, 3]` | **`[3, 1, 2]`** ($v_3(4^3 - 1) = v_3(63) = 2 = 1 + v_3(3)$) |
| `res_quad_lin_p5_cert` | $(x^2 + 1,\; x - 2)$ | `[5, 6, 2]` | **`[5, 1, 1]`** ($v_5(6^2 - 1) = v_5(35) = 1 = 1 + v_5(2)$) |
| `res_two_quads_p7_cert` | $(x^2 - 2,\; x^2 + x + 1)$ | `[7, 8, 2]` | **`[7, 1, 1]`** ($v_7(8^2 - 1) = v_7(63) = 1 = 1 + v_7(2)$) |

- **`NC-22b` (Part 1 — Failure of Naive Odd-Prime LTE at $p = 2$, `lte_fails_at_prime_two`)**: For $u = 3 \in \mathbb{Z}$ and $i = 2$, `exactVal2 2 = 1` ($v_2(3 - 1) = 1$) and $1 + v_2(2) = 2$, **yet $3^2 - 1 = 8$ has `exactVal2 8 = 3 != 2` (`-> Empty`)** because $(3 - 1)^2 = 4$ contributes an extra $2$-adic power at $p = 2$!

```en
import AlgebraicGeometry.ResultantsVandermondeMultiplicity

open HigherAlgebra
open AlgebraicGeometry

-- Sylvester Bezout resultant & odd-prime p=3 LTE (`by cas_resultant`) paired with
-- 0-axiom consecutive-run valuation domination (`valuation_multiplicity_of_consecutive_run`):
theorem live_resultant_lte_p3 :
    SmithAlg.ResultantLteCert
      (Int.ofNat 2 :: Int.ofNat 0 :: Int.ofNat 1 :: [])
      (inr 0 :: Int.ofNat 1 :: [])
      (3 :: 4 :: 3 :: [])
      (Int.ofNat 3 :: Int.ofNat 1 :: Int.ofNat 2 :: []) := by
  cas_resultant

theorem live_consecutive_run_dom
    (vw vTheta runGain : Nat)
    (hWin : Nat.leProp (Nat.add (hnNatMulAux 8 vw) (hnNatMulAux 3 runGain)) (hnNatMulAux 3 vTheta)) :
    Prod
      (Nat.leProp (hnNatMulAux 8 vw) (hnNatMulAux 3 vTheta))
      (Nat.leProp (Nat.add vw runGain) vTheta) :=
  valuation_multiplicity_of_consecutive_run vw vTheta runGain hWin
```

```en invalid
import AlgebraicGeometry.ResultantsVandermondeMultiplicity

open AlgebraicGeometry

-- NC-22b guard: prime p = 2 (`v_2(3^2 - 1) = 3 != 1 + v_2(2) = 2`) violates odd-prime
-- LTE and is deterministically rejected by `SmithAlg.ResultantLteCert` / `by cas_resultant`!
theorem invalid_lte_at_prime_two :
    SmithAlg.ResultantLteCert
      (Int.ofNat 2 :: Int.ofNat 0 :: Int.ofNat 1 :: [])
      (inr 0 :: Int.ofNat 1 :: [])
      (2 :: 3 :: 2 :: [])
      (Int.ofNat 3 :: Int.ofNat 0 :: Int.ofNat 2 :: []) := by
  cas_resultant
```
