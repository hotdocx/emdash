<a id="chapter-25"></a>

# 25. Centered Arithmetic Prime Remainder $R_{d,q}(x)$, Refining Rational Logarithms, Mertens's Upper Bound, and the Two-Scale `OneSidedBound` Reduction

In Chapter 23 ([#chapter-23](#chapter-23)), we repaired critical-strip Dirichlet $\eta(s)$ via forward Taylor accumulation `complexRatExpTaylor`, telescoping artanh rational logarithms `ratLogNat`, and universal-cutoff convergence (`not_isNontrivialZetaZero_three_quarters`), alongside the uncentered Cesàro prime-power ramp `arithRampRat`. As demonstrated in [Sernau 2026](#ref-sernau-grh) (`PrimeError.lean`, `OneSidedBound.lean`, `Criterion.lean`), however, the **uncentered** prime-power ramp grows linearly as $\Omega(y)$ and cannot satisfy a sublinear $O(y^\theta)$ bound ($\theta < 1$); subtracting the main logarithmic term $-\frac{\log x}{\varphi(q)} - c_{d,q}$ and coupling rational logarithm precision $j(x, m) \to \infty$ to the Cauchy modulus $m$ is essential.

In `HigherAlgebra.CenteredPrimeRemainderOneSided` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0 LOC` TCB delta), we construct Sernau's **centered arithmetic prime remainder** `primeRemainderRat` / `primeRemainderReal` (@ha[1.4.4.2], @kerodon[019K], @rh[Reduction.Zeros.PrimeError]) and prove the complete arithmetic-analytic reduction to `LFunction_ne_zero_of_primeRemainder_le` (@rh[Reduction.OneSidedBound], @rh[Reduction.Zeros.Criterion]):

1. **Refining-Precision Centered Prime Remainder (`chiKRat`, `lambdaKResidueRat`, `primeRemainderRat`, `primeRemainderReal`)**: Retiring any frozen `j = 2` logarithm approximation by coupling $j(x, m) = (m + 1)(\lfloor\max(1, x)\rfloor + 1)^2$ to the `CauchyReal1` modulus $m$;
2. **Constructive Mertens First-Theorem Upper Bound (`sum_vonMangoldt_div_le`, @rh[Reduction.Zeros.PrimeError])**: Proving $\sum_{1 \le n \le N} \frac{\Lambda_j(n)}{n} \le_{\mathbb{Q}} 2\,\mathrm{ratLogNat}\ j\ N$ for **all** $j, N : \mathbb{N}$ via Bézout-free Gauss–Euclid prime-power uniqueness, symmetric-pair artanh superadditivity, and divisor-sum floor inversion;
3. **Floor Interpolation $\frac{26}{y}$, Even-Modulus $18480$ Half-Period Parity, & Two-Scale `OneSidedBound` (`primeRemainder_sub_primeRemainder_floor_le`, `dvd_two_mul_succ_and_not_dvd_succ`, `eventually_primeRemainder_le_rpow`)**: Bridging integer scales $n \in \mathbb{N}$ to real scales $y \ge_{\mathbb{Q}} 2$ and feeding Landau's polar criterion for **Dirichlet GRH** nonvanishing (`LFunction_ne_zero_of_primeRemainder_le`).

---

## 25.1 Quadratic Residue Weights, Refining-Precision `primeRemainderReal`, and Mertens's Upper Bound

<!-- evidence:VOL1-CH25-CENTERED-PRIMEREMAINDER-AND-MERTENS -->

1. **Constructive Quadratic Character & Centered Remainder (`chiKRat`, `one_sub_chiK_bounds`, `lambdaKResidueRat`, `primeRemainderRat`, `primeRemainderReal`, `primeRemainder_eq_sum_posPart`)**:
   - `chiKRat d n` evaluates the quadratic residue character modulo $2d + 3 \ge 3$ in $\{-1, 0, +1\} \subset \mathbb{Q}$, satisfying $0 \le_{\mathbb{Q}} 1 - \chi_d(n) \le_{\mathbb{Q}} 2$ (`one_sub_chiK_bounds`) and $0 \le_{\mathbb{Q}} \lambda_{d,q}^{(j)}(n) \le_{\mathbb{Q}} 2\Lambda_j(n)$ on residue class $n \equiv 1 \pmod q$ (`lambdaKResidueRat`);
   - Defining the centered rational remainder (`PrimeError.lean:65`)
     $$R_{d,q}^{(j)}(x) := \sum_{1 \le n \le \lfloor x\rfloor} \lambda_{d,q}^{(j)}(n)\Bigl(\frac{1}{n} - \frac{1}{x}\Bigr) - \frac{\mathrm{ratLogPosApprox}\ j\ x}{\varphi(q)} - c_{d,q},$$
     `primeRemainder_eq_sum_posPart` proves equivalence with the ambient positive-part sum $\sum_{1 \le n \le M} \lambda_{d,q}^{(j)}(n)\max(0, \frac{1}{n} - \frac{1}{x})$ for every $M \ge \lfloor x\rfloor$, while the telescoping artanh tail bound from Chapter 23 ([#chapter-23](#chapter-23)) proves Cauchy regularity of `primeRemainderReal` across $j(x, m) \to \infty$!
2. **Constructive Mertens Upper Bound (`sumVonMangoldtDivRat`, `sum_vonMangoldt_div_le`)**:
   Combining divisor-sum floor inversion $\sum_{n \le M} f(n)\lfloor M/n\rfloor =_{\mathbb{Q}} \sum_{m \le M}\sum_{d \mid m} f(d)$, unique prime-power valuation additivity $\sum_{d \mid m} \Lambda_0(d) \le_{\mathbb{Q}} \mathrm{ratLogNat}\ 0\ m$, geometric precision ratio $\Lambda_j(n) \le_{\mathbb{Q}} \frac{25}{24}\Lambda_0(n)$, and the three-regime ratio comparison ($N \le 25$, $26 \le N \le 64$, $N \ge 65$ via $2N$ floor doubling) proves universally:
   $$\sum_{1 \le n \le N} \frac{\Lambda_j(n)}{n} \le_{\mathbb{Q}} 2 \cdot \mathrm{ratLogNat}\ j\ N!$$

---

## 25.2 Symbolic $18480 = 2 \cdot 9240$ Parity, $\frac{26}{y}$ Floor Interpolation, and Two-Scale `OneSidedBound`

<!-- evidence:VOL1-CH25-MOD18480-INTERPOLATION-AND-ONESIDED-BOUND -->

1. **Symbolic Even-Modulus Half-Period Congruence (`base9240`, `modulusBase18480`, `dvd_two_mul_succ_and_not_dvd_succ`)**:
   Factoring `base9240` $= 8 \cdot 1155 = 9240$ and `modulusBase18480` $= 2 \cdot 9240 = 18480$ symbolically without unary Peano unfolding, `dvd_two_mul_succ_and_not_dvd_succ` proves for every $m \ge 1$ and $q_0 = 2(9240 m)$, $d = 9240 m - 1$ (`OneSidedBound.lean:185`) that $q_0 \mid 2(d + 1)$ while $q_0 \nmid (d + 1)$!
2. **Dyadic Chebyshev Bound, $\frac{26}{y}$ Floor Interpolation, & Sublinear Two-Scale Reduction (`primeRemainder_sub_primeRemainder_floor_le`, `natFloor_rpow_le_two_mul_rpow`, `OneSidedPrimeData1`, `Data_primeRemainder_le`, `eventually_primeRemainder_natCast_le`, `eventually_primeRemainder_le_rpow`, `LFunction_ne_zero_of_primeRemainder_le`)**:
   - Pascal-factorial binomial divisibility $\binom{2m}{m} (m!)^2 = (2m)!$ and $\binom{2m}{m} \le 2^{2m}$ establish the dyadic Chebyshev bound $\sum_{1 \le n \le N} \lambda_{d,q}^{(j)}(n) \le_{\mathbb{Q}} 26 N$, whence for all $y \ge_{\mathbb{Q}} 2$:
     $$R_{d,q}^{(j)}(y) - R_{d,q}^{(j)}(\lfloor y\rfloor) \le_{\mathbb{Q}} \Bigl(\frac{1}{\lfloor y\rfloor} - \frac{1}{y}\Bigr) \cdot 26\lfloor y\rfloor \le_{\mathbb{Q}} \frac{26}{y};$$
   - Combining `Data_primeRemainder_le` $\to$ `eventually_primeRemainder_natCast_le` ($(64\varphi(q_0) + 3) n^{-1/2 + 6\delta}$) with `natFloor_rpow_le_two_mul_rpow` ($\lfloor y\rfloor^t \le_{\mathbb{R}} 2 y^t$ for $-1 \le_{\mathbb{Q}} t \le_{\mathbb{Q}} 0$) and explicit $\delta = \min(\frac{1}{200}, \frac{\varepsilon}{7})$ proves **`eventually_primeRemainder_le_rpow`** ($R_{d,q}(y) \le_{\mathbb{R}} y^{-1/2 + \varepsilon}$ for $y \ge 2 + N_0 + Y_0$), feeding **`LFunction_ne_zero_of_primeRemainder_le`** (@rh[Reduction.Zeros.Criterion]).

---

## 25.3 Soundness Controls: Linear $\Omega(y)$ Divergence of Uncentered Ramps & Odd-Modulus Failure (`NC-24b` Part 1)

<!-- evidence:VOL1-CH25-NC24B1-UNCENTERED-CESARO-AND-ODD-MODULUS -->

- **Uncentered Cesàro Ramp Diverges as $\Omega(y)$ (`uncenteredCesaroRampRat`, `uncentered_cesaro_ramp_linear_lower_bound`, `uncentered_cesaro_fails_sublinear_rpow`)**: Without the $-\frac{\log x}{\varphi(q)} - c_{d,q}$ centering term, the $n = 2$ prime summand alone forces `uncenteredCesaroRampRat j y` $\ge_{\mathbb{Q}} \frac{1}{3}(y - 2)$ for all $y \ge 2$ (`uncentered_cesaro_ramp_linear_lower_bound`). At $y = 49$ (`y49`, $\sqrt{y} = 7$), $\frac{47}{3} > 14 = 2 y^{1/2}$ refutes `Rle1 (uncenteredCesaroRampRat 0 y49) (ratMul (ratOfNat 2) (ratOfNat 7)) -> Empty`!
- **Odd Modulus $q_0 = 3$ Fails Half-Period Parity (`dvd_two_mul_succ_fails_for_odd_q0`)**: Because $\gcd(2, 3) = 1$, $3 \mid 2(d + 1)$ forces $3 \mid (d + 1)$, proving no $d \in \mathbb{N}$ can satisfy $q_0 \mid 2(d + 1)$ and $q_0 \nmid (d + 1)$ at odd $q_0 = 3$.

```en
import HigherAlgebra.CenteredPrimeRemainderOneSided

open HigherAlgebra

-- Constructive Mertens upper bound at N = 6 across ALL rational-log precisions j:
theorem live_mertens_upper_bound_6 (j : Nat) :
    Rle1 (sumVonMangoldtDivRat j 6) (ratMul (ratOfNat 2) (ratLogNat j 6)) :=
  sum_vonMangoldt_div_le j 6

-- Symbolic 18480 = 2 * 9240 half-period congruence at m = 1 (d = 9239):
theorem live_mod18480_half_period :
    Prod
      (NatDvd1 (hnNatMulAux 2 base9240) (hnNatMulAux 2 (Nat.succ (q2NatSub base9240 1))))
      (NatDvd1 (hnNatMulAux 2 base9240) (Nat.succ (q2NatSub base9240 1)) -> Empty) :=
  dvd_two_mul_succ_and_not_dvd_succ 1 (Nat.le_refl 1)
```

```en invalid
import HigherAlgebra.CenteredPrimeRemainderOneSided

open HigherAlgebra

-- NC-24b guard: uncentered Cesaro ramp at y = 49 is >= 47/3 > 14 = 2 * sqrt(49)
-- (`uncentered_cesaro_fails_sublinear_rpow`), so claiming `Rle1` trivially is rejected!
theorem invalid_uncentered_sublinear_at_49 :
    Rle1 (uncenteredCesaroRampRat 0 y49) (ratMul (ratOfNat 2) (ratOfNat 7)) :=
  fun (u v : ExactRat1) (_ : u = uncenteredCesaroRampRat 0 y49) (_ : v = ratMul (ratOfNat 2) (ratOfNat 7)) => ()
```
