<a id="chapter-21"></a>

# 21. Universal Distinct-Root Hasse Multiplicity and Universal Odd-$\mathbb{F}_q$ Weierstrass Stepanov Curves

In Chapter 15 ([#chapter-15](#chapter-15)), we proved single-point characteristic-free Hasse–Schmidt multiplicity $(x - a)^m \mid p(x) \iff \forall k < m,\;\mathcal{D}^{(k)}p(a) = 0$ (`hasse_vanishes_implies_linearPow`), and in Chapter 16 ([#chapter-16](#chapter-16)), `ThetaAlg.StepanovCert` (`by cas_stepanov`) certified concrete Stepanov auxiliary polynomials for specified elliptic curves at $p \in \{3, 5, 7, 11\}$.

In `AlgebraicGeometry.UniversalHasseStepanov` (`0` axioms, `0` `Classical.choice`, `0 LOC` TCB delta), we prove **universally** over general commutative rings, general fields, and **arbitrary odd finite fields $\mathbb{F}_q$ ($q = 2r + 1 \ge 3$)**:

1. **Universal Distinct-Root Hasse Multiplicity (`universal_hasse_distinct_roots_multiplicity_bound` & `universal_hasse_distinct_roots_over_field`, @stacks[09CH])**: Eliminating any caller-supplied `MultiplicityFactorChain`;
2. **Universal Odd-$\mathbb{F}_q$ Weierstrass Stepanov Bound (`universal_odd_char_weierstrass_stepanov_bound`, @stacks[03W2], [Stepanov 1969](#ref-stepanov-1969), [Bombieri 1973](#ref-bombieri-1973))**: Constructing $Q(x) = 2 f(x)(f(x)^r - 1) - f'(x)(x^q - x)$ symbolically for **every** `OddFiniteField1` and **every** Weierstrass cubic $y^2 = f(x) = x^3 + ax + b$, proving $\deg Q = \frac{3q+3}{2}$, nonzero leading coefficient $2 \in \mathbb{F}_q^\times$, and $\mathcal{D}^{(0)}Q(x_0) = \mathcal{D}^{(1)}Q(x_0) = 0$ on nonzero-square points;
3. **Counting-Field Quadratic Twist Point-Sum Law (`quadratic_twist_point_sum_over_fq`)**: Proving $\#E(\mathbb{F}_q) + \#E^{(d_q)}(\mathbb{F}_q) = 2q + 2$ for a nonsquare $d_q \in \mathbb{F}_q^\times \setminus (\mathbb{F}_q^\times)^2$ inside the counting field $\mathbb{F}_q$ itself!

---

## 21.1 Unit-Difference Quotient Transfer and Universal Distinct-Root Hasse Multiplicity (`@stacks[09CH]`)

<!-- evidence:VOL2-CH21-UNIVERSAL-HASSE-DISTINCT-ROOTS -->

1. **Hasse Leibniz Quotient Transfer (`hasseDeriv1_mul_eval`, `hasseDeriv_succ_bezout_eval`, `hasse_vanishes_quotient_at_unit_diff_root`)**:
   Over any `CommRing1 R`, dividing $p(x) = q(x)(x - a) + p(a)$ along a root $p(a) = 0$ satisfies the characteristic-free Hasse Bézout identity $\mathcal{D}^{(k+1)}p(b) = \mathcal{D}^{(k+1)}q(b)\cdot(b - a) + \mathcal{D}^{(k)}q(b)$. Whenever $b - a \in R^\times$ (`IsUnitElem1 R (b - a)`), induction on $k < m$ cancels $b - a$ (`unit_cancel_mul_zero`) to transfer `HasseVanishesBelow R p b m` onto the iterated quotient `polyIterDivLinear R a p m`!
2. **Universal Multiplicity Bound (`universal_hasse_distinct_roots_multiplicity_bound` & `universal_hasse_distinct_roots_over_field`)**:
   Tracking `PolyCoeffBound` and `PolyIsNonzero` across each root in `roots : List (crCar R)` proves **`m * |roots| <= degP`** over every `CommRing1` under `PairwiseUnitDiff`—and hence **universally over every `Field1 K` under `PairwiseDistinct roots`**, with **zero** `MultiplicityFactorChain` premise!

---

## 21.2 Universal Odd-$\mathbb{F}_q$ Weierstrass Stepanov Polynomial and Counting-Field Quadratic Twists (`@stacks[03W2]`)

<!-- evidence:VOL2-CH21-UNIVERSAL-ODD-FQ-STEPANOV-AND-TWISTS -->

Let `K : OddFiniteField1` be any odd finite field of cardinality $q = 2r + 1$ ($r = \mathrm{rPred} + 1 \ge 1$, `2 * twoInv = 1`, $q \cdot 1 = 0$, $x^q = x$ for all $x \in K$), and let $f(x) = x^3 + ax + b$ (`weierstrassCubic`):

1. **Euler's Square Criterion & Stepanov's Explicit Auxiliary Polynomial (`euler_square_criterion_odd_fq`, `stepanovAuxPoly`, `stepanovAuxPoly_deg_and_lead`, `stepanovAuxPoly_hasse_vanishes_order2`)**:
   - If $f(x_0) = y_0^2 \neq 0$, then $f(x_0)^r = y_0^{2r} = y_0^{q-1} = 1$ (`euler_square_criterion_odd_fq`);
   - Defining **`stepanovAuxPoly`** $Q(x) := 2 f(x)\bigl(f(x)^r - 1\bigr) - f'(x)(x^q - x)$:
     - Since $\deg(2 f^{r+1}) = 3r + 3$, $\deg(f'(x) x^q) = 2 + (2r + 1) = 2r + 3 < 3r + 3$ (for all $r \ge 1$!), the top degree-$3r+3$ coefficient of $Q(x)$ is $2 \cdot 1^{r+1} = 2 \neq 0$ (`stepanovAuxPoly_deg_and_lead`), proving **`PolyIsNonzero`** and **`PolyHasDegAtMost ... (3r + 3)`**!
     - At every $x_0 \in \mathbb{F}_q$ with `IsNonzeroSquare` $f(x_0)$, $Q(x_0) = 0$ and, because $\mathcal{D}^{(1)}(x^q - x)(x_0) = q x_0^{q-1} - 1 = -1$ cancels $2 r f(x_0)^r f'(x_0) = (q - 1)\cdot 1 \cdot f'(x_0) = -f'(x_0)$ identically, **$\mathcal{D}^{(1)}Q(x_0) = 0$** (`stepanovAuxPoly_hasse_vanishes_order2`)!
2. **Universal Stepanov Multiplicity Bound & Quadratic Twist Sum (`universal_odd_char_weierstrass_stepanov_bound`, `twist_nonsquare_excludes_simultaneous_squares`, `quadratic_twist_point_sum_over_fq`)**:
   Applying `universal_hasse_distinct_roots_over_field` at $m = 2$ proves universally **`2 * |S_sq| <= 3r + 3 = (3q + 3)/2`**, while for any counting-field nonsquare $d_q \notin (\mathbb{F}_q^\times)^2$, partitioning each $x \in \mathbb{F}_q$ by $f(x) = 0$ ($1 + 1 = 2$ affine points) vs. $f(x) \neq 0$ ($2 + 0$ or $0 + 2$ affine points) plus the two points at infinity proves **`#E(F_q) + #E^(d_q)(F_q) = 2q + 2`**!

---

## 21.3 Soundness Controls: Repeated Roots, $\mathbb{Z}/4\mathbb{Z}$ Zero Divisors, & Nonsquare Splitting in $\mathbb{F}_{p^2}$ (`NC-23b` Part 2)

<!-- evidence:VOL2-CH21-NC23B2-REPEATED-MOD4-AND-F9-SPLIT -->

- **Repeated-Root Failure (`hasse_distinct_bound_fails_with_repeated_root`)**: Without `PairwiseDistinct`, $f(x) = x^2 \in \mathbb{F}_3[x]$ ($\deg = 2$) vanishes to Hasse order $m = 2$ on the repeated list `[0, 0]`, violating $2 \cdot 2 \le 2$;
- **Non-Unit Root Difference mod $4$ (`hasse_distinct_bound_fails_for_nonunit_diff_mod4`)**: Over `Z4CommRing1` ($\mathbb{Z}/4\mathbb{Z}$, @stacks[09CH]), $f(x) = x^2$ ($\deg = 2$) vanishes to Hasse order $m = 2$ at **both** distinct elements $0$ and $2$ ($2^2 \equiv 0, 2\cdot 2 \equiv 0 \pmod 4$) because $2 - 0 = 2 \notin (\mathbb{Z}/4\mathbb{Z})^\times$, giving $2 \cdot 2 = 4 > 2 = \deg(x^2)$!
- **Fixed $\mathbb{F}_p$-Nonsquare Splits in $\mathbb{F}_{p^2}$ (`fixed_fp_nonsquare_becomes_square_in_fp2`)**: Proves $2 \notin (\mathbb{F}_3^\times)^2$, yet in `F9CommRing1` $= \mathbb{F}_3[u]/(u^2 - 2)$, $(0, 1)^2 = (2, 0)$ IS a nonzero square—demonstrating why quadratic twists over extension towers $\mathbb{F}_{p^k}$ must choose a nonsquare $d_{p^k}$ inside each counting field $\mathbb{F}_{p^k}$!

```en
import AlgebraicGeometry.UniversalHasseStepanov

open HigherAlgebra
open AlgebraicGeometry

-- Universal distinct-root Hasse multiplicity bound over ANY Field1 K (0 axioms):
theorem live_universal_hasse_over_field
    (K : Field1)
    (p : Poly1 (@Field1.ring K))
    (degP m : Nat)
    (roots : List (crCar (@Field1.ring K)))
    (hDeg : PolyHasDegAtMost (@Field1.ring K) p degP)
    (hNz : PolyIsNonzero (@Field1.ring K) p)
    (hDist : PairwiseDistinct roots)
    (hVan : HasseVanishesOnAll (@Field1.ring K) p m roots) :
    Nat.leProp (hnNatMulAux m (locusCount (crCar (@Field1.ring K)) roots)) degP :=
  universal_hasse_distinct_roots_over_field K p degP m roots hDeg hNz hDist hVan
```

```en invalid
import AlgebraicGeometry.UniversalHasseStepanov

open AlgebraicGeometry

-- NC-23b guard: in Z/4Z, 2 * |[0, 2]| = 4 <= deg(x^2) = 2 is false because 2 - 0 is not a unit!
theorem invalid_z4_nonunit_diff_bound :
    Nat.leProp (hnNatMulAux 2 (locusCount Z4Car z4ZeroTwoRoots)) 2 :=
  ()
```
