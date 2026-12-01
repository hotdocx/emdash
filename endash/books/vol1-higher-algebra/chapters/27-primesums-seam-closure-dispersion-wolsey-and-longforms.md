<a id="chapter-27"></a>

# 27. Generalized Residue-Class Prime Remainders, `PrimeSums` Seam Closure, Hilbert–Schmidt Dispersion + Wolsey Greedy Covering, and `LongForms` Basis Completion

In [Chapter 25](#chapter-25) and [Chapter 26](#chapter-26), we established Sernau's centered prime remainder $R_{d,q}(x)$ (`primeRemainderReal`), Mertens's upper bound (`sum_vonMangoldt_div_le`), $\frac{26}{y}$ floor interpolation (`primeRemainder_sub_primeRemainder_floor_le`), and Sernau's norm-witness `star_inequality` ([Sernau 2026](#ref-sernau-grh), explicitly scoped to **Dirichlet GRH** `New.grh` / `DirichletLNonvanishingRightOfHalf`, never unrestricted non-abelian Dedekind zeta functions). Wave 17's initial spine left two algebraic-analytic bridge seams open (`transportPrimeClassBound` restricting `eventually_primeRemainder_le_rpow` to $d = 9240 k - 1$, and `oneSidedDataFromStarAndFiltration` packaging the double-sum reduction from `star_inequality` + `gaussFiltration` to `OneSidedPrimeData1`).

In `HigherAlgebra.CenteredPrimeRemainderOneSided` and `HigherAlgebra.PrimeSumsDispersionWolsey` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0` TCB delta over the Wave 18A Glued-NbE baseline; @vol0[chapter-30], @vol0[chapter-33], @ha[1.4.4.3], @kerodon[019K], @rh[Reduction.PrimeSums], @rh[Reduction.OneSidedBound], @rh[Determinant.Twist.EnoughForms], @rh[Determinant.Twist.LongForms]), we close **both** seams with external `0`-axiom theorems and formalize the Hilbert–Schmidt dispersion, Wolsey submodular greedy covering, and `LongForms` basis-completion engines of `lsernau/grh-lean`:

1. **Generalized `(d, q0)` Half-Period Parity, Imprimitive `0 < Re(s)` Guard, & Exact Chowla–Selberg $c_1$ Sign (`dvd_two_mul_succ_and_not_dvd_succ_of_cong`, `eventually_primeRemainder_le_rpow`, `imprimitive_euler_nonvanishing_right_of_imag_axis`, `c1_chowla_selberg_sign_relation`)**: Eliminating Seam #1 completely across **arbitrary** primes $d \equiv d_0 \pmod{q_0}$ satisfying $q_0 \mid 2(d + 1)$ and $q_0 \nmid (d + 1)$;
2. **`PrimeSums` Double-Sum Cancellation & External `oneSidedPrimeData_of_star_and_gaussFiltration` (`totalRemainder_eq_primeRemainder_diff`, `mainAmount_ge_x4_f_a_nonneg`, `primeRemainder_le_of_totalRemainder_and_star`, `oneSidedPrimeData_of_star_and_gaussFiltration`)**: Eliminating Seam #2 completely;
3. **Hilbert–Schmidt Dispersion + Wolsey Greedy Contraction & `LongForms` Height Closure (`hs_dispersion_step`, `wolsey_greedy_iterated_codim_le`, `enough_forms_of_hs_dispersion`, `mul_completion_cost_le`, `long_forms_height_closure`)**: Proving $(1 - \gamma)^l$ codimension contraction ([Wolsey 1982](#ref-wolsey-1982)) and Theorem C's basis-completion height inequality.

---

## 27.1 Generalized `(d, q0)` `OneSidedBound`, Imprimitive `0 < Re(s)`, and `PrimeSums` Seam Closure

<!-- evidence:VOL1-CH27-GEN-CONG-EULER-AND-PRIMESUMS-SEAM-CLOSURE -->

1. **Arbitrary `(d, q0)` Half-Period Parity & Seam #1 Elimination (`dvd_two_mul_succ_and_not_dvd_succ_of_cong`, `eventually_primeRemainder_le_rpow`)**:
   Whenever $q_0 \mid 2(d_0 + 1)$, $q_0 \nmid (d_0 + 1)$, and $d \equiv d_0 \pmod{q_0}$ (`z3NatModEq q0 d d0`), modular congruence transport proves $q_0 \mid 2(d + 1)$ and $q_0 \nmid (d + 1)$ (`dvd_two_mul_succ_and_not_dvd_succ_of_cong`). Generalizing `eventually_primeRemainder_le_rpow` to accept any `(d, q0)` satisfying `z3GenCongType d q0` retires `transportPrimeClassBound` completely.
2. **Imprimitive Euler-Factor Non-Vanishing for `0 < Re(s)` & Chowla–Selberg $c_1$ Sign (`imprimitive_euler_nonvanishing_right_of_imag_axis`, `c1_chowla_selberg_sign_relation`, @rh[New.zeros_on_line], @rh[Reduction.Zeros.PrimeError])**:
   For $0 < \operatorname{Re}(s)$, strict norm contraction $\lvert\chi(p)p^{-s}\rvert^2 <_{\mathbb{Q}} 1$ forces $0 <_{\mathbb{Q}} \lvert 1 - \chi(p)p^{-s}\rvert^2$ (`imprimitive_euler_nonvanishing_right_of_imag_axis`). Simultaneously, for $c_1 = -1 - \gamma + \operatorname{Re}(L'/L(1, \chi_K))$ (`c1FromGammaAndLogDeriv`), `c1_chowla_selberg_sign_relation` proves `-1 - c_1 =_Q gamma - Re(L'/L(1, chi_K))` while refuting the naive sign `gamma - c_1` by $1 + \gamma \ge 1 > 0$.
3. **`PrimeSums` Double-Sum Identity & Seam #2 Elimination (`f_eq_card_aPlaces_mul`, `sum_log_weight_eq`, `card_aPlaces_mul_mainPrimeSum_eq`, `totalRemainder_eq_primeRemainder_diff`, `jetSize_sub_primeSum_bounds`, `mainAmount_ge_x4_f_a_nonneg`, `primeRemainder_le_of_totalRemainder_and_star`, `PrimeScaleCalibration1`, `oneSidedPrimeData_of_star_and_gaussFiltration`)**:
   Splitting the bipartite place weights across $\Phi_a$ ($q = 1$) and $\Phi_b$ ($q = q_0$) cancels the main logarithmic terms identically (`PrimeSums.lean`), yielding:
   $$\mathrm{totalRemainder} =_{\mathbb{Q}} a \Bigl(\lvert\Phi_b\rvert\bigl(R_{d,q_0}(x) - R_{d,q_0}(x_1)\bigr) + \lvert\Phi_a\rvert R_{d,1}(x_1)\Bigr), \qquad \mathcal{M} \ge_{\mathbb{Q}} x^4 f a \ge_{\mathbb{Q}} 0.$$
   Combining `totalRemainder_eq_primeRemainder_diff` with [Chapter 26](#chapter-26)'s `star_inequality` and Volume II Chapter 22's `mem_gaussFiltration_sub_defect_div_three` proves the external `0`-axiom theorem **`oneSidedPrimeData_of_star_and_gaussFiltration`**, retiring `oneSidedDataFromStarAndFiltration` from the Dirichlet GRH bridge!

---

## 27.2 Hilbert–Schmidt Dispersion, Submodular Wolsey Greedy Covering, and `LongForms` Closure

<!-- evidence:VOL1-CH27-HS-DISPERSION-WOLSEY-AND-LONGFORMS -->

1. **Cauchy–Schwarz Dispersion & Iterated Submodular Greedy Contraction (`am_gm_alpha_one_eps`, `hs_dispersion_step`, `spread_greedy_step_codim_le`, `wolsey_greedy_iterated_codim_le`, `enough_forms_of_hs_dispersion`, @rh[Determinant.Twist.EnoughForms])**:
   From Frobenius/Hilbert–Schmidt trace-norm dispersion (`hs_dispersion_step`) and single-step quotient-rank gain $\ge \gamma \cdot \mathrm{codim}(W)$ (`spread_greedy_step_codim_le`), $l$-fold iteration of Wolsey's submodular greedy step ([Wolsey 1982](#ref-wolsey-1982)) proves $\mathrm{codim}(W_l) \le_{\mathbb{Q}} (1 - \gamma)^l \cdot d_t$ (`wolsey_greedy_iterated_codim_le`), yielding $n \ge (1 - 4/b^2)\,d_t$ linearly independent target forms (`enough_forms_of_hs_dispersion`, `EnoughForms.lean`).
2. **Basis-Completion Cost & `LongForms` Theorem C (`mul_completion_cost_le`, `long_forms_height_closure`, @rh[Determinant.Twist.LongForms])**:
   Completing $n$ independent forms to $d_t = n + n_{\mathrm{comp}}$ with $n_{\mathrm{comp}} \le \frac{4}{b^2} d_t$ and per-vector archimedean/denominator cost $2 x_1^2 b^2 + b \le \frac{b^3}{4}$ (`mul_completion_cost_le`) bounds total completion loss by $d_t \cdot b \le_{\mathbb{Q}} d_t \cdot f a (\log b)^4$, so [Chapter 26](#chapter-26)'s `covolume_add_index_nonneg` yields **`long_forms_height_closure`**:
   $$d_t \cdot \bigl(\mathrm{mainAmount} - 3 f a (\log b)^4\bigr) \le_{\mathbb{Q}} c + 2\delta!$$

---

## 27.3 Soundness Controls: Imaginary-Axis Euler Vanishing (`Re(s) = 0`) & Non-Submodular Greedy Failure (`NC-25c` Part 1)

<!-- evidence:VOL1-CH27-NC25C1-IMAG-AXIS-EULER-AND-NONSUBMODULAR-GREEDY -->

- **Imaginary-Axis Vanishing of Imprimitive Euler Factors (`imag_axis_imprimitive_euler_vanishes`)**: At $\operatorname{Re}(s) = 0$ with nonzero height $s_k = (0, k_0 + 1) \neq 0$, whenever $p^{-s_k} = 1$ and $\chi_0(p) = 1$ (`z = complexRatOne`), the imprimitive Euler factor $1 - \chi_0(p)p^{-s_k}$ vanishes identically (`ComplexRatEq (imprimitiveEulerFactor complexRatOne) complexRatZero`) despite $s_k \neq 0$—proving why $0 < \operatorname{Re}(s)$ is mandatory in imprimitive Dirichlet strip reflection!
- **Greedy Contraction Fails Without Submodularity (`synergisticRank`, `synergisticCodim`, `greedy_contraction_fails_without_submodularity`)**: On a 2-element synergistic rank function with $r(\varnothing) = r(\{0\}) = r(\{1\}) = 0$ and $r(\{0, 1\}) = 2$ (violating submodularity $0 + 0 < 2 + 0$), every single-element greedy step achieves zero rank drop and violates $(1 - \frac{1}{2})^1 \cdot 2 = 1$ (`2 <=_Q 1 -> Empty`).

```en
import HigherAlgebra.PrimeSumsDispersionWolsey

open HigherAlgebra

-- 1. Imprimitive Euler factor 1 - z is strictly nonzero whenever |z|^2 < 1 (0 < Re(s)):
theorem live_imprimitive_euler_nonvanishing
    (z : ComplexRat1)
    (hLt : Rlt1 (complexRatNormSq z) ratOne) :
    ComplexRatEq (imprimitiveEulerFactor z) complexRatZero -> Empty :=
  (imprimitive_euler_nonvanishing_right_of_imag_axis z hLt).snd

-- 2. Exact Chowla-Selberg c_1 sign identity -1 - c_1 =_Q gamma - Re(L'/L(1, chi_K)):
theorem live_c1_chowla_selberg_sign (gamma reL : ExactRat1) (hG : Rle1 ratZero gamma) :
    Req1 (chowlaSelbergExpArg (c1FromGammaAndLogDeriv gamma reL)) (ratSub gamma reL) :=
  (c1_chowla_selberg_sign_relation gamma reL hG).fst
```

```en invalid
import HigherAlgebra.CenteredPrimeRemainderOneSided

open HigherAlgebra

-- NC-25c guard: on Re(s) = 0 where p^{-s} = 1, |1 - 1|^2 = 0, so claiming 0 < |1 - 1|^2 is rejected!
theorem invalid_imag_axis_euler_nonzero :
    RatLt ratZero (complexRatNormSq (imprimitiveEulerFactor complexRatOne)) :=
  ()
```
