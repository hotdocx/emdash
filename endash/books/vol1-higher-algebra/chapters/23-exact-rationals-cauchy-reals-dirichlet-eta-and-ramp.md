<a id="chapter-23"></a>

# 23. Exact Rationals `ExactRat1`, Bishop Regular Cauchy Reals `CauchyReal1`, Paired Dirichlet $\eta(s)$, and the Arithmetic von Mangoldt Ramp

Chapters 19–22 (@vol1[chapter-19]–@vol1[chapter-22]) developed exact integer and DVR algebra for Harder–Narasimhan slopes, Rallis seesaws, Smith Normal Forms, and finite-field Fourier–Gauss operators. To formulate analytic critical-strip zero-freeness and growth envelopes constructively—without classical Excluded Middle (`LEM`), `Classical.choice`, or uninterpreted coordinate pairs—we construct in `HigherAlgebra.CauchyRealComplexEta` (`0` kernel axioms, `0` `Classical.choice`, `0 LOC` TCB delta) the exact rational field `ExactRat1`, **Bishop regular Cauchy reals** `CauchyReal1` ([Bishop 1967](#ref-bishop-1967); @ha[1.4.4.1]), constructive complex numbers `Complex1 := CauchyReal1 × CauchyReal1`, the convergent paired alternating **Dirichlet eta function** $\eta(s)$ on $0 <_{\mathbb{R}} \operatorname{Re}(s) <_{\mathbb{R}} 1$, and the trial-division **von Mangoldt Cesàro ramp** $G_{\mathrm{arith}}(y) = \sum_{n \le y} \Lambda(n)\bigl(\frac{y}{n} - 1\bigr)$!

---

## 23.1 Exact Rationals `ExactRat1`, Slack Cancellation, and Bishop Tightness of `CauchyReal1`

<!-- evidence:VOL1-CH23-EXACT-RATIONALS-AND-CAUCHY-TIGHTNESS -->

1. **Structural Positivity of Denominators (`ExactRat1` & `rat_le_of_all_pos_slack`)**:
   Every rational `q = (num, denPred) : ExactRat1` represents $\frac{\mathrm{num}}{\mathrm{denPred} + 1} \in \mathbb{Q}$ with structurally positive denominator $\mathrm{ratDen}(q) = \mathrm{denPred} + 1 \ge 1$. Cross-multiplied order `RatLe p q` and strict order `RatLt p q` enjoy decidable trichotomy `rat_le_or_lt`, scale cancellation, and the Archimedean slack-elimination principle **`rat_le_of_all_pos_slack`**: if $p \le_{\mathbb{Q}} q + \frac{c}{m + 1}$ holds for all $m \in \mathbb{N}$, then $p \le_{\mathbb{Q}} q$!
2. **Bishop Regular Cauchy Reals and Constructive Tightness (`CauchyReal1`, `real_eq_of_not_lt_and_not_gt`, @rh[CharacterBoxes.ClaimStrip])**:
   A regular Cauchy real `x : CauchyReal1` is a sequence `seq : Nat -> ExactRat1` with explicit modulus $\lvert x_m - x_n\rvert \le_{\mathbb{Q}} \frac{1}{m+1} + \frac{1}{n+1}$. Order $x \le_{\mathbb{R}} y$ (`RealLe x y`) means $\forall k,\; x_k \le_{\mathbb{Q}} y_k + \frac{2}{k+1}$, equality $x =_{\mathbb{R}} y$ (`RealEq x y`) is mutual `RealLe`, and strict apartness/order $x <_{\mathbb{R}} y$ (`RealLt x y`) is $\Sigma n \in \mathbb{N},\; x_n + \frac{2}{n+1} <_{\mathbb{Q}} y_n$.
   - **`realLt_not_le`**: $x <_{\mathbb{R}} y$ and $y \le_{\mathbb{R}} x$ are constructively incompatible (`Empty`) via `rat_le_of_all_pos_slack`;
   - **Bishop Tightness (`real_eq_of_not_lt_and_not_gt`)**: Because `rat_le_or_lt` is decidable on `ExactRat1` at every modulus index $k$, refuting both strict inequalities $(y <_{\mathbb{R}} x \to \mathsf{Empty})$ and $(x <_{\mathbb{R}} y \to \mathsf{Empty})$ constructively proves **$x =_{\mathbb{R}} y$** for **arbitrary (including *a priori* irrational) Cauchy reals** with **`0` `LEM` and `0` `Classical.choice`**!

---

## 23.2 Constructive Rational Abscissa Separation, Paired Dirichlet $\eta(s)$, and the von Mangoldt Ramp

<!-- evidence:VOL1-CH23-RATIONAL-SEPARATOR-ETA-AND-RAMP -->

1. **Constructive Rational Abscissa Separator (`extract_rational_abscissa_separator`, @rh[CharacterBoxes.ZeroFreeAllOfTopG])**:
   Given any complex strip point `s = (σ, t) : Complex1` (retaining arbitrary Cauchy imaginary height $t \in \mathbb{R}_{\mathrm{Cauchy}}$) with $\frac{1}{2} <_{\mathbb{R}} \sigma$, `extract_rational_abscissa_separator` explicitly constructs $(\theta, \varepsilon) \in \mathbb{Q}^2$ from the strict-inequality modulus index $n$ such that:
   $$0 <_{\mathbb{Q}} \varepsilon, \qquad \frac{1}{2} + 2\varepsilon <_{\mathbb{Q}} \theta, \qquad \text{and} \qquad \mathrm{realOfRat}(\theta) <_{\mathbb{R}} \sigma.$$
2. **Convergent Paired Dirichlet $\eta(s)$ on $0 <_{\mathbb{R}} \operatorname{Re}(s) <_{\mathbb{R}} 1$ (`IsNontrivialZetaZero`, `eta_real_strip_pos`, & `not_isNontrivialZetaZero_three_quarters`)**:
   Whereas the raw Dirichlet series $\sum_{n \ge 1} n^{-s}$ diverges on $\operatorname{Re}(s) \le 1$, the alternating **Dirichlet eta function** $\eta(s) = \sum_{k \ge 1}\bigl((2k-1)^{-s} - (2k)^{-s}\bigr)$ converges across the entire open critical strip `IsOpenCriticalStrip s` ($0 <_{\mathbb{R}} \operatorname{Re}(s) <_{\mathbb{R}} 1$); when classical $\zeta(s)$ is referenced on the strip via $\eta(s) = (1 - 2^{1-s})\zeta(s)$ ([DLMF 25.2.3](https://dlmf.nist.gov/25.2#E3)), that analytic-continuation identification is typed explicitly in `ClassicalZetaEtaStripEquivalence`. Constructing telescoping artanh rational logarithms `ratLogNat` (`ratLogNat_telescoping_tail_bound`), forward Taylor complex exponentials `complexRatExpTaylor` ($T_2(1) = \frac{5}{2}$, `taylor_exp_one_deg2_eq_five_halves`), and universal-cutoff paired sums `etaRatPairedSum` yields the `ComplexEq`-invariant predicate **`IsNontrivialZetaZero`**, **`eta_real_strip_pos`** (wired directly to `etaRatPairedSum`), and the internal non-vanishing theorems **`not_isNontrivialZetaZero_real_strip`** and **`not_isNontrivialZetaZero_three_quarters`** ($\frac{3}{4} + 0i$ is provably not a zero)!
3. **Constructive Prime-Power Detection & Arithmetic von Mangoldt Ramp (`primePowerBase`, `vonMangoldtRat`, `arithRampRat`)**:
   Fuel-bounded exact division `exactDivByFuel` and trial-division `primePowerBase` detect prime powers $n = p^k$ ($k \ge 1$), defining $\Lambda_{\mathbb{Q}}(n) = \log p$ on prime powers and $0$ otherwise (`vonMangoldtRat`), and summing the arithmetic Cesàro ramp $G_{\mathrm{arith}}(y) = \sum_{n \le y} \Lambda_{\mathbb{Q}}(n)\bigl(\frac{y}{n} - 1\bigr)$ (`arithRampRat`).

---

## 23.3 Soundness & Anti-Collapse Controls (`NC-23a` Part 2)

<!-- evidence:VOL1-CH23-NC23A2-ONESIDED-EULER-AND-PRIMEPOWER -->

- **Necessity of Two-Sided Tightness (`quarter_not_gt_half_and_not_eq_half`)**: At $\sigma = \frac{1}{4}$, $\neg(\frac{1}{2} <_{\mathbb{R}} \frac{1}{4})$ holds, yet $\frac{1}{4} =_{\mathbb{R}} \frac{1}{2} \to \mathsf{Empty}$, demonstrating that refuting the right half-plane alone cannot conclude $\operatorname{Re}(s) =_{\mathbb{R}} \frac{1}{2}$ without functional-equation reflection;
- **Pole Factor $1 - 2^{1-s}$ at $s = 1$ vs. Strip Non-Vanishing (`euler_factor_vanishes_at_one_vs_strip`, `euler_factor_strictly_negative_at_half_all_j`, & `euler_factor_complex_strip_nonvanishing`)**: `eulerFactorTwoApprox` vanishes identically at $s = 1$ across all Taylor degrees $j$ (cancelling the simple pole of $\zeta(s)$), is **strictly negative** ($\le -\frac{1}{3} < 0$ for all $j$, converging to $1 - \sqrt{2} < 0$, hence nonzero) at $s = \frac{1}{2}$, and has squared modulus bounded uniformly away from $0$ across $\operatorname{Re}(s) <_{\mathbb{R}} 1$, showing why $\operatorname{Re}(s) <_{\mathbb{R}} 1$ is essential when relating $\zeta$-zeros to $\eta$-zeros;
- **Prime-Power Support Certificate (`primePowerBase_support_certificate`)**: Kernel-checks that `primePowerBase` evaluates to `some 2, some 3, some 2, some 5, none, some 7, some 2, some 3, none, none` across $2, 3, 4, 5, 6, 7, 8, 9, 10, 12$!

```en
import HigherAlgebra.CauchyRealComplexEta

open HigherAlgebra

-- Choice-free Bishop tightness of constructive Cauchy real equality (`0` axioms, `0` LEM):
theorem live_bishop_cauchy_tightness
    (x y : CauchyReal1)
    (hNotGt : RealLt y x -> Empty)
    (hNotLt : RealLt x y -> Empty) :
    RealEq x y :=
  real_eq_of_not_lt_and_not_gt x y hNotGt hNotLt

-- Constructive rational separator `1/2 + 2*eps <_Q theta <_R Re(s)`:
theorem live_abscissa_separator
    (s : Complex1)
    (hHalfLt : RealLt realHalf s.fst) :
    Sigma (theta : ExactRat1),
      Sigma (eps : ExactRat1),
        Prod
          (RatLt ratZero eps)
          (Prod
            (RatLt (ratAdd ratHalf (ratAdd eps eps)) theta)
            (RealLt (realOfRat theta) s.fst)) :=
  extract_rational_abscissa_separator s hHalfLt
```

```en invalid
import HigherAlgebra.CauchyRealComplexEta

open HigherAlgebra

-- NC-23a guard: off-line `realQuarter` (1/4) is distinct from `realHalf` (1/2)
-- and is deterministically rejected by the trusted kernel!
theorem invalid_quarter_eq_half : RealEq realQuarter realHalf :=
  realEq_refl realQuarter
```
