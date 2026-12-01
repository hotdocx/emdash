<a id="chapter-24"></a>

# 24. Unconditional Odd-Prime Binomial Lifting-the-Exponent, General Finite-Group Gauss Inversion, and Rational `GrowthSizeBound`

In Chapters 21–22 (@vol1[chapter-21], @vol1[chapter-22]), Smith Normal Form slope shifts and Fourier–Gauss growth bounds were established first over $2 \times 2$ DVR matrices, $\mathbb{F}_3^\times$ zero-sum pairs, and error-free integer `SizeWindows`. In `AlgebraicGeometry.GenuineLteValMultGaussGrowth` (`0` axioms, `0` `Classical.choice`, `0 LOC` TCB delta), we lift all three engines to their **full universally quantified arithmetic forms** (@ha[5.2.1.5]):

1. **Unconditional Odd-Prime Lifting-the-Exponent (`lte_unit_int_odd_prime`, @rh[Formalism.ResultantValuation.WindowValuation])**: Proved directly over $\mathbb{N}/\mathbb{Z}$ from binomial absorption $k \binom{p}{k} = p \binom{p-1}{k-1}$ and Euclid's lemma—with **zero** caller-supplied step-law structures;
2. **General Finite-Group Gauss Operator Inversion (`gaussOp_dual_comp_general_finite_group`, @rh[Formalism.ThetaLiftIndependence.Statement], @weil[FK.I.12])**: Proved for **arbitrary** finite unit groups `units : List U` ($q = \lvert\mathrm{units}\rvert + 1$, covering every $\mathbb{F}_q^\times$);
3. **Rational `GrowthSizeBound` with Additive Error (`rational_growth_size_bound_with_additive_err`, @rh[Formalism.SizeWindowBrackets.GrowthBoundGivesRiemannHypothesis])**: Cancelling `SizeWindow1` brackets over Chapter 23's `ExactRat1` (#chapter-23) while tracking additive $\frac{\mathrm{errRat}}{(x_0+1)(m_0+1)}$ remainder terms!

---

## 24.1 Binomial Prime Divisibility $p \mid \binom{p}{k}$ and Unconditional Odd-Prime LTE

<!-- evidence:VOL1-CH24-UNCONDITIONAL-ODD-PRIME-LTE -->

Let `p : Nat` satisfy `IsOddPrimeNat p` ($p \ge 3$, prime divisibility splitting `euclidSplit : NatDvd p (a * b) -> Sum (NatDvd p a) (NatDvd p b)`):

1. **Binomial Absorption & Prime Interior Divisibility (`choose_mul_absorption`, `p_dvd_choose_prime`)**:
   Proving $(k + 1)\binom{n+1}{k+1} = (n + 1)\binom{n}{k}$ by structural induction on $(n, k)$ implies $k \mid p \binom{p-1}{k-1}$ for $1 \le k < p$. Since $1 \le k < p$ precludes $p \mid k$, `IsPrimeNat.euclidSplit` forces **$p \mid \binom{p}{k}$ for every $1 \le k < p$**!
2. **Exact $p$-Adic Valuation & Unconditional Odd-Prime LTE (`lte_coprime_exp_odd`, `lte_prime_pow_step_odd`, `lte_unit_int_odd_prime`)**:
   Writing $u = 1 + y$ with `ExactPadicValNat p y (k_0 + 1)` ($p^{k_0+1} \parallel (u - 1)$):
   - Expanding $\frac{(1 + y)^p - 1}{y} = p + \sum_{j=2}^{p-1}\binom{p}{j} y^{j-1} + y^{p-1}$ shows that every middle term is divisible by $p \cdot y$ ($v_p \ge k_0 + 2$) and, because **$p \ge 3$**, the top term $y^{p-1}$ has valuation $(p-1)(k_0 + 1) \ge 2(k_0 + 1) \ge k_0 + 2$, so $p \parallel \frac{u^p - 1}{u - 1}$ (`lte_prime_pow_step_odd`);
   - Combining coprime-exponent preservation (`lte_coprime_exp_odd`, for $p \nmid m$) with induction on $e = v_p(i)$ proves **`lte_unit_int_odd_prime`**:
     $$v_p\bigl(u^{m p^e} - 1\bigr) = v_p(u - 1) + e = (k_0 + 1) + v_p(i)!$$

---

## 24.2 General Finite-Group Gauss Inversion and Rational `GrowthSizeBound` with Additive Error

<!-- evidence:VOL1-CH24-GENERAL-GAUSS-AND-RATIONAL-GROWTH -->

1. **General Finite-Group Gauss Operator Inversion (`gaussOp_dual_comp_general_finite_group`, @rh[Formalism.ThetaLiftIndependence.Statement], @weil[FK.I.12])**:
   Over **any** finite carrier `U` with sound equality test `eqb : U -> U -> Bool` and unit list `units : List U` ($q := \lvert\mathrm{units}\rvert + 1$), character orthogonality expands $(\mathcal{G}_\psi \circ \mathcal{G}_\psi^*)(v)(a)$ into the diagonal-minus-off-diagonal kernel `generalGaussDualComp` ($(q-1)v(a) - \sum_{b \neq a} v(b)$). Adding $\sum_{b \in \mathrm{units}} v(b) =_{\mathbb{Z}} 0$ (`gaussKernelSum_plus_sum`) proves universally that whenever `countMatch eqb a units = 1` and `sintEq (sintSumOver v units) sintZero`,
   $$(\mathcal{G}_\psi \circ \mathcal{G}_\psi^*)(v)(a) =_{\mathbb{Z}} q \cdot v(a)!$$
2. **Rational Multi-Scale `SizeWindow1` Cancellation with Additive Error (`rational_growth_size_bound_with_additive_err`)**:
   Given `W : SizeWindow1 x0 m0 k` ($S := (x_0 + 1)(m_0 + 1) \le k \le 2S$), non-negative `bRat, errRat : ExactRat1`, and $k \cdot g_{\mathbb{Q}} \le_{\mathbb{Q}} k \cdot b_{\mathbb{Q}} + \mathrm{err}_{\mathbb{Q}}$, splitting on `rat_le_or_lt gRat ratZero` (handling signed `gRat` cleanly!) and cancelling $S \ge 1$ proves:
   $$g_{\mathbb{Q}} \le_{\mathbb{Q}} 2 b_{\mathbb{Q}} + \frac{\mathrm{err}_{\mathbb{Q}}}{(x_0 + 1)(m_0 + 1)}!$$

---

## 24.3 Soundness Controls: $p = 2$ LTE Counterexample and $\mathbb{F}_5^\times$ Non-Zero-Sum Refutation (`NC-23b` Part 1)

<!-- evidence:VOL1-CH24-NC23B1-PRIME-TWO-LTE-AND-F5-GAUSS -->

- **Concrete $p = 2$ Counterexample vs. $p = 3$ Success (`lte_prime_two_counterexample_u3`)**: Evaluating the fuel-bounded $p$-adic valuation `intValP` directly on $u = 3$ at $p = 2$ gives $v_2(3^2 - 1) = v_2(8) = 3 \neq 1 + 1 = v_2(3 - 1) + v_2(2)$ (`3 = 2 -> Empty`, because at $p = 2$ the top term $y^{p-1} = y^1$ collides with $p$ at valuation $2$!), whereas on $u = 4$ at odd prime $p = 3$ (`oddPrimeThree`), `lte_unit_int_odd_prime` proves $v_3(4^3 - 1) = v_3(63) = 2 = v_3(4 - 1) + v_3(3)$;
- **Non-Zero-Sum Failure over $\mathbb{F}_5^\times$ (`gaussOp_general_fails_on_nonzero_sum_f5`)**: Over `f5Units = [1, 2, 3, 4]` ($q = 5$), the constant vector $(1, 1, 1, 1)$ satisfies $(\mathcal{G}_\psi \circ \mathcal{G}_\psi^*)(1)(1) = 4 - 3 = 1 \neq 5 \cdot 1$, while zero-sum `f5ZeroSumVec` $(1, -1, 0, 0)$ satisfies $(\mathcal{G}_\psi \circ \mathcal{G}_\psi^*)(v)(1) =_{\mathbb{Z}} 5$!

```en
import AlgebraicGeometry.GenuineLteValMultGaussGrowth

open HigherAlgebra
open AlgebraicGeometry

-- Universal finite-group Gauss operator inversion instantiated on F_5^x (`q = 5`):
theorem live_general_f5_gauss_inversion :
    sintEq
      (generalGaussDualComp natEqb f5Units f5ZeroSumVec 1)
      (sintScaleNat 5 (f5ZeroSumVec 1)) :=
  gaussOp_dual_comp_general_finite_group
    natEqb natEqb_sound f5Units f5ZeroSumVec 1 rfl rfl

-- Rational `GrowthSizeBound` cancelling `SizeWindow1` scales with additive error:
theorem live_rational_growth_size_bound
    (x0 m0 k : Nat)
    (gRat bRat errRat : ExactRat1)
    (W : SizeWindow1 x0 m0 k)
    (hb : RatLe ratZero bRat)
    (he : RatLe ratZero errRat)
    (hWin : RatLe (ratMul (ratOfNat k) gRat) (ratAdd (ratMul (ratOfNat k) bRat) errRat)) :
    RatLe gRat (ratAdd (ratAdd bRat bRat) (ratDivSucc errRat (denMulPred x0 m0))) :=
  rational_growth_size_bound_with_additive_err x0 m0 k gRat bRat errRat W hb he hWin
```

```en invalid
import AlgebraicGeometry.GenuineLteValMultGaussGrowth

open AlgebraicGeometry

-- NC-23b guard: odd-prime binomial LTE fails at p = 2 on u = 3 (v_2(8) = 3 ≠ 2)
-- and is deterministically rejected by the trusted kernel!
theorem invalid_lte_at_prime_two :
    intValP 2 (q2NatSub (natPow 3 2) 1) =
      Nat.add (intValP 2 (q2NatSub 3 1)) (intValP 2 2) :=
  rfl
```
