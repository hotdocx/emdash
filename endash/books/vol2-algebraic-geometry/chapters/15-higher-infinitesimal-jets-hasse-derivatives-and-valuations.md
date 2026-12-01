<a id="chapter-15"></a>

# Chapter 15. Higher Infinitesimal Thick-Disks $\mathbb{D}_m$, Characteristic-Free Hasse–Schmidt Derivatives, and Discrete Valuations

Chapter 6 introduced the first-order formal disk $\mathbb{D}_1(R) := \mathrm{Spec}(R[\varepsilon]/(\varepsilon^2)) \simeq \{d \in R \mid d^2 = 0\}$ and synthetic tangent bundle $TX := X^{\mathbb{D}_1}$ (@vol2[chapter-6], @ega[IV.16.5], @sga[1.I.4], @stacks[0B2C]). Yet in positive characteristic $p > 0$—both across Grothendieck's principal parts $\mathcal{P}^m_{X/S}$ (*EGA IV* §16.8, @ega[IV.16.8]; *SGA 7* XVII, @sga[7.XVII.2]; @stacks[09CH]) and in Stepanov's hyper-derivative method for curves over $\mathbb{F}_q$—naive iterated calculus derivatives $\frac{d^k f}{dx^k}$ collapse identically once $k \ge p$ because $p! = 0$! Probing higher-order tangency without dividing by $k!$ requires **higher infinitesimal thick-disks $\mathbb{D}_m = \mathrm{Spec}(\mathbb{Z}[\varepsilon]/(\varepsilon^{m+1}))$** and **Hasse–Schmidt divided-power derivatives $\mathcal{D}^{(k)}$**.

> **Alignment Box 15.1 — Ten-Source Synthesis: Higher Jet Algebras $J_m(R)$, Characteristic-Free Hasse–Schmidt Calculus, & Discrete Valuations (@ega[IV.16.8], @sga[7.XVII.2], @stacks[09CH] / @stacks[00I8], @rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun]).**
>
> - **Classical Factorial Taylor Series vs. Synthetic Jet Algebras & Divided-Power Hasse Derivatives:**
>   Over $\mathbb{F}_2$, $f(x) = (x - 1)^2 = x^2 + 1$ satisfies $f(1) = f'(1) = f''(1) = 0$ under naive derivatives, falsely suggesting multiplicity $\ge 3$. Evaluating $f(a + \varepsilon)$ directly inside the second-order jet ring $J_2(R) := R[\varepsilon]/(\varepsilon^3)$ (`Jet2Ring1 R`) extracts $f(a + \varepsilon) = f(a) + \mathcal{D}^{(1)}f(a)\,\varepsilon + \mathcal{D}^{(2)}f(a)\,\varepsilon^2$ (`jet2_taylor_eval_eq_hasse`) with **zero denominators**, yielding $\mathcal{D}^{(2)}f(1) = 1 \neq 0$ in $\mathbb{F}_2$!
> - **Constructive Realization in `endash` (`AlgebraicGeometry.InfinitesimalJetsHasseValuations`, `0` axioms):**
>   1. **Second-Order Jet Ring & Truncation Tower (`Jet2Ring1`, `jet2ToDualHom1`, `jet2AugHom1`, `jet_tower_aug_factors`):**
>      Constructs $J_2(R) = R[\varepsilon]/(\varepsilon^3)$ as a full `CommRing1` with $\varepsilon^2 = (0,(0,1)) \neq 0$ (`jet2_eps_sq_nonzero_int`), $\varepsilon^3 = 0$ (`jet2Eps_cube_zero`), functorial projections $J_2(R) \twoheadrightarrow J_1(R) \twoheadrightarrow R$, and cube-zero evaluation `jet2EvalAtCubeZero` on $\mathbb{D}_2(R) := \{d \in R \mid d^3 = 0\}$;
>   2. **Horner-Inductive Hasse–Schmidt Derivatives & Universal Vandermonde Iteration (`hasseDeriv`, `hasseDeriv2_mul_eval`, `hasseDeriv_iter_vandermonde`):**
>      Proves second-order Leibniz $\mathcal{D}^{(2)}(fg) = \mathcal{D}^{(2)}f\cdot g + \mathcal{D}^{(1)}f\cdot\mathcal{D}^{(1)}g + f\cdot\mathcal{D}^{(2)}g$ and **universal Vandermonde composition** $\mathcal{D}^{(i)}(\mathcal{D}^{(j)} p)(a) = \binom{i+j}{i}\,\mathcal{D}^{(i+j)}p(a)$ for **all** $i, j \in \mathrm{Nat}$ over **every** commutative ring $R$;
>   3. **Exact Characteristic-Free Multiplicity & Constructive Discrete Valuations (`hasse_vanishes_implies_linearPow`, `linearPow_implies_hasseDeriv_vanishes`, `DiscreteValuation1`, `dvr_domain_nonzero_mul`):**
>      Proves Bézout division $p(x) = p(a) + (x - a)q(x)$ (`polyDivLinear_bezout`), both directions of $(x - a)^m \mid p(x) \iff \forall k < m,\;\mathcal{D}^{(k)}p(a) = 0$ (@rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun]), $t$-adic agreement `f2TAdic_ge_two_iff_hasse01_zero`, and integral-domain cancellation for every `DiscreteValuation1 R` (@stacks[00I8], @ega[II.7.1])!

## 15.1 Second-Order Jet Rings $J_2(R) = R[\varepsilon]/(\varepsilon^3)$, Thick-Disks $\mathbb{D}_2$, and Synthetic Taylor Expansion

<!-- evidence:VOL2-CH15-JET2-TOWER-AND-THICK-DISK -->

For any `CommRing1` $R$, `Jet2Ring1 R` equips $R \times (R \times R)$ with truncated degree-2 Cauchy multiplication $(a_0, a_1, a_2)\cdot(b_0, b_1, b_2) = (a_0 b_0,\, a_0 b_1 + a_1 b_0,\, a_0 b_2 + a_1 b_1 + a_2 b_0)$ (@ega[IV.16.8], @sga[7.XVII.2]). Truncation `jet2ToDualHom1 : J_2(R) -> DualNumbers1 R` forgets $a_2$, composing with first-order projection to `jet2AugHom1` (`jet_tower_aug_factors`) with section `jet2ZeroSecHom1`. Evaluating any polynomial `p : Poly1 R` at $a + \varepsilon \in J_2(R)$ proves `jet2_taylor_eval_eq_hasse`:
$$
p(a + \varepsilon) \;=\; \bigl(p(a),\; \bigl(\mathcal{D}^{(1)}p(a),\; \mathcal{D}^{(2)}p(a)\bigr)\bigr) \;\in\; J_2(R).
$$

## 15.2 Leibniz, Vandermonde Iteration $\mathcal{D}^{(i)}\mathcal{D}^{(j)} = \binom{i+j}{i}\mathcal{D}^{(i+j)}$, Valuations, and `NC-21a` Controls

<!-- evidence:VOL2-CH15-HASSE-DERIVATIVES-VANDERMONDE-AND-VALUATIONS -->

<!-- evidence:VOL2-CH15-NC21A2-CHAR2-COLLAPSE-AND-Z6-REFUTATION -->

Defining `hasseDeriv R k p` via Pascal–Horner recursion (`c :: cs` $\mapsto$ $x\,\mathcal{D}^{(k)}(\mathrm{cs}) + \mathcal{D}^{(k-1)}(\mathrm{cs})$) avoids every factorial division (@stacks[09CH]):

- **Vandermonde Iteration & Exact Multiplicity**: `hasseDeriv_iter_vandermonde` proves $\mathcal{D}^{(i)}(\mathcal{D}^{(j)} p)(a) = \binom{i+j}{i}\,\mathcal{D}^{(i+j)}p(a)$ for all $i, j \in \mathrm{Nat}$, while `hasse_vanishes_implies_linearPow` and `linearPow_implies_hasseDeriv_vanishes` establish $p(x) = (x - a)^m q_m(x) \iff \forall k < m,\;\mathcal{D}^{(k)}p(a) = 0$ in all characteristics!
- **Soundness Controls (`NC-21a` Part 2)**:
  1. **`naive_deriv2_char2_collapses_vs_hasse`**: On $f(x) = (x - 1)^2 = 1 + x^2 \in \mathbb{F}_2[x]$, naive derivatives satisfy $f(1) = \mathrm{false}$, $f'(1) = \mathrm{false}$, and $f''(1) = \mathrm{false}$, whereas Hasse $\mathcal{D}^{(2)}f(1) = \mathrm{true} \neq \mathrm{false}$ refutes multiplicity $\ge 3$!
  2. **`thickDisk2_not_equiv_disk1_on_jet2F2`**: On $T = J_2(\mathbb{F}_2) = \mathbb{F}_2[\varepsilon]/(\varepsilon^3)$, $\mathbb{D}_2(T) \simeq \mathrm{Bool} \times \mathrm{Bool}$ ($4$ points) whereas $\mathbb{D}_1(T) \simeq \mathrm{Bool}$ ($2$ points), refuting $\mathbb{D}_2(T) \simeq \mathbb{D}_1(T) \to \mathrm{Empty}$!
  3. **`z6_refutes_discreteValuation`**: Because $2 \cdot 3 = 0$ in $\mathbb{Z}/6\mathbb{Z} \cong \mathbb{F}_2 \times \mathbb{F}_3$ with $2 \neq 0$ and $3 \neq 0$, `dvr_domain_nonzero_mul` refutes any `DiscreteValuation1 Z6SetCommRing1`!

```en
import AlgebraicGeometry.InfinitesimalJetsHasseValuations

open AlgebraicGeometry
open HigherAlgebra

-- Synthetic Taylor jet bridge p(a + eps) = (p(a), (D^(1)p(a), D^(2)p(a))) in J_2(R),
-- plus NC-21a char-2 separation on f(x) = (x - 1)^2 in F_2[x]:
theorem live_jet2_taylor_bridge (R : CommRing1) (a : crCar R) (p : Poly1 R) :
    polyEval (Jet2Ring1 R) (polyMapHom R (Jet2Ring1 R) (jet2ZeroSecHom1 R) p) (a, (crOne R, crZero R)) =
      (polyEval R p a, (polyEval R (hasseDeriv R 1 p) a, polyEval R (hasseDeriv R 2 p) a)) :=
  jet2_taylor_eval_eq_hasse R a p

theorem live_hasse2_survives_char2 :
    Prod
      (polyEval F2CommRing1 (naiveDeriv2 F2CommRing1 f2XMinus1Sq) true = false)
      (polyEval F2CommRing1 (hasseDeriv F2CommRing1 2 f2XMinus1Sq) true = true) :=
  (naive_deriv2_char2_collapses_vs_hasse.snd.snd.fst,
   naive_deriv2_char2_collapses_vs_hasse.snd.snd.snd.fst)
```

```en invalid
import AlgebraicGeometry.InfinitesimalJetsHasseValuations

open AlgebraicGeometry
open HigherAlgebra

-- NC-21a guard: unlike naive f''(1) = 0 in F_2, Hasse D^(2)((x - 1)^2)(1) = true != false!
theorem invalid_hasse2_vanishes_on_sq_char2 :
    polyEval F2CommRing1 (hasseDeriv F2CommRing1 2 f2XMinus1Sq) true = false :=
  rfl
```
