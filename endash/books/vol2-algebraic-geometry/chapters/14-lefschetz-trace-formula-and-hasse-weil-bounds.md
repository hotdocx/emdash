<a id="chapter-14"></a>

# Chapter 14. The Grothendieck–Lefschetz Trace Formula and Certified Elliptic Hasse–Weil Bounds (`by cas_lefschetz`)

Chapter 5 proved Hasse–Weil Zeta rationality and the functional equation on genus-0 $\mathbb{P}^1/\mathbb{F}_q$ (@vol2[chapter-5], @stacks[020M]), where $H^1 = 0$. On a smooth projective curve $E / \mathbb{F}_p$ of genus $g \ge 1$, Weil ([Weil 1949](#ref-weil-1949)), Grothendieck (*SGA 5*, [Grothendieck SGA 1–7](#ref-sga), @sga[5.III.4]; @stacks[03SL]), and Deligne ([Freitag–Kiehl 1988](#ref-freitag-kiehl), @weil[thm_fk404_deligne_weil_conjecture]) express $\lvert E(\mathbb{F}_{p^m})\rvert$ as the **alternating Lefschetz Frobenius supertrace**
$$
\lvert E(\mathbb{F}_{p^m})\rvert \;=\; \sum_{i=0}^2 (-1)^i \mathrm{Tr}\bigl(\mathrm{Frob}_p^m \mid H^i(E_{\overline{\mathbb{F}_p}})\bigr) \;=\; 1 - (\alpha^m + \bar{\alpha}^m) + p^m,
$$
encoding $Z_{E/\mathbb{F}_p}(t) = \frac{1 - a_p t + p t^2}{(1 - t)(1 - p t)}$ where $a_p = \alpha + \bar{\alpha} = p + 1 - \lvert E(\mathbb{F}_p)\rvert$ satisfies **Hasse–Weil's Riemann Hypothesis $\lvert a_p\rvert \le 2\sqrt{p}$** ($4p - a_p^2 \ge 0$)!

> **Alignment Box 14.1 — Nine-Source Synthesis: Lefschetz Supertrace, Newton–Lefschetz Recurrence, & LCF Hasse–Weil Certificates (@weil[thm_fk404_deligne_weil_conjecture] / @weil[FK.III.3], @sga[5.III.4] / @stacks[03SL], @ega[III.2.4]).**
>
> - **$\ell$-Adic Étale Cohomology vs. Constructive Supertrace + Zero-Redex LCF Point/Discriminant/4-Square Certificates:**
>   In `AxiomMath/Weil`, `@weil[thm_fk404_deligne_weil_conjecture]` connects $\ell$-adic six-functor traces to Zeta rationality and eigenvalue bounds. In `endash`, we pair the **general homological Lefschetz supertrace conservation theorem** and **denominator-free Poincaré functional equation** with **`WeilAlg.WeilTraceCert` (`by cas_lefschetz`)** inside `src/check.ts`!
> - **Synthetic + LCF-Certified Realization in `endash` (`AlgebraicGeometry.LefschetzWeilTrace` + `src/cas/lefschetz_weil.ts` + `src/stdlib/lefschetz_bridge.ts`, `0` axioms):**
>   1. **Graded Lefschetz Supertrace Conservation (`lefschetz_supertrace_three_term`):**
>      Proves $\mathrm{Tr}(F \mid C^0) - \mathrm{Tr}(F \mid C^1) + \mathrm{Tr}(F \mid C^2) = \mathrm{Tr}(F \mid H^0) - \mathrm{Tr}(F \mid H^1) + \mathrm{Tr}(F \mid H^2)$ for any endomorphism-compatible 3-term cochain complex;
>   2. **Poincaré Functional Equation & Quadratic Newton–Lefschetz Identity (`weil_curve_reciprocal_functional_eq`, `newton_lefschetz_quadratic_trace`):**
>      Proves $P_1^{\mathrm{hom}}(S, p T) = p \cdot P_1^{\mathrm{hom}}(T, S)$ for $P_1^{\mathrm{hom}}(T, S) = S^2 - a_p T S + p T^2$ and $\alpha^2 + \beta^2 = a_p^2 - 2p$ over *every* commutative ring;
>   3. **Trusted-Kernel Elliptic Frobenius Verifier (`WeilAlg.WeilTraceCert`, `by cas_lefschetz`):**
>      Verifies primality of $p$, **Tate's universal Weierstrass discriminant** $(\Delta(a_1,a_2,a_3,a_4,a_6) \bmod p)\cdot u \equiv 1 \pmod p$ (valid in *all* characteristics, including $p = 2, 3$!), irreducibility of $\mathbb{F}_{p^2} = \mathbb{F}_p[\alpha]/(\alpha^2 + c_1\alpha + c_0)$, exhaustive point counts $N_1 = \lvert E(\mathbb{F}_p)\rvert$ and $N_2 = \lvert E(\mathbb{F}_{p^2})\rvert$, $a_p = p + 1 - N_1$, **Newton–Lefschetz $N_2 + a_p^2 = (p + 1)^2$**, and **Lagrange 4-square Hasse–Weil $4p - a_p^2 = \sum_{j=0}^3 s_j^2 \ge 0$**!
> - **Anti-Forgery Soundness Controls (`NC-20c` Part 1):**
>   `declareTheorem` and `by cas_lefschetz` deterministically reject singular nodal/cuspidal cubics ($\Delta \equiv 0 \pmod p$, where Newton–Lefschetz $N_2 = p^2 + 1 - (a_p^2 - 2p)$ genuinely fails!), forged $a_p$ traces, reducible $\mathbb{F}_{p^2}$ moduli, and Weil-bound violations $a_p^2 > 4p$.

## 14.1 Graded Lefschetz Supertrace Conservation and the Poincaré Reciprocal Functional Equation

<!-- evidence:VOL2-CH14-LEFSCHETZ-SUPERTRACE-AND-FUNCTIONAL-EQ -->

Applying `ExactK0Receptor1` to the category of $(R\text{-modules with endomorphism } F)$ yields `lefschetz_supertrace_three_term` (@sga[5.III.4] / @weil[FK.III.3] / @stacks[03SL]): passing from chain-level Frobenius traces $\mathrm{STr}(F \mid C^\bullet)$ to cohomological Frobenius traces $\mathrm{STr}(F \mid H^\bullet)$ preserves the alternating sum identically. Pairing $H^1(E)$ with itself by Poincaré duality (@vol2[chapter-11], @weil[FK.II.3]) forces the homogenized characteristic polynomial $P_1^{\mathrm{hom}}(T, S) = S^2 - a_p T S + p T^2$ to satisfy `weil_curve_reciprocal_functional_eq`: $P_1^{\mathrm{hom}}(S, p T) = p \cdot P_1^{\mathrm{hom}}(T, S)$, while `newton_lefschetz_quadratic_trace` derives $\alpha^2 + \beta^2 = a_p^2 - 2p$ from $\alpha + \beta = a_p$ and $\alpha\beta = p$.

## 14.2 Certified Elliptic Frobenius Traces and Lagrange 4-Square Hasse–Weil Bounds Across $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$

<!-- evidence:VOL2-CH14-CERTIFIED-ELLIPTIC-WEIL-BOUNDS -->

<!-- evidence:VOL2-CH14-NC20C1-SINGULAR-AND-WEIL-ANTIFORGERY -->

Across primes $p \in \{2, 3, 5, 7\}$—covering both supersingular ($a_p = 0$) and ordinary ($p \nmid a_p \neq 0$) curves—`by cas_lefschetz` certifies (@weil[thm_fk404_deligne_weil_conjecture]):

| Smooth Elliptic Curve $E / \mathbb{F}_p$ | Weierstrass `[a_1,a_2,a_3,a_4,a_6]` | Certified `[N_1, N_2, a_p]` | $P_1(t) = 1 - a_p t + p t^2$ | Certified 4-Square $4p - a_p^2$ |
| --- | :---: | :---: | :---: | :---: |
| Supersingular $y^2 + y = x^3 / \mathbb{F}_2$ (`elliptic_f2_supersingular_weil`) | `[0, 0, 1, 0, 0]` | **`[3, 9, 0]`** | $1 + 2t^2$ | $8 = 2^2 + 2^2 + 0^2 + 0^2$ |
| Gauss CM $y^2 = x^3 - x / \mathbb{F}_3$ (`elliptic_f3_gauss_weil`) | `[0, 0, 0, -1, 0]` | **`[4, 16, 0]`** | $1 + 3t^2$ | $12 = 2^2 + 2^2 + 2^2 + 0^2$ |
| Ordinary $y^2 = x^3 + x + 1 / \mathbb{F}_5$ (`elliptic_f5_ordinary_weil`) | `[0, 0, 0, 1, 1]` | **`[9, 27, -3]`** | $1 + 3t + 5t^2$ | $11 = 3^2 + 1^2 + 1^2 + 0^2$ |
| Eisenstein CM $y^2 = x^3 + 2 / \mathbb{F}_7$ (`elliptic_f7_eisenstein_weil`) | `[0, 0, 0, 0, 2]` | **`[9, 63, -1]`** | $1 + t + 7t^2$ | $27 = 5^2 + 1^2 + 1^2 + 0^2$ |

```en
import AlgebraicGeometry.LefschetzWeilTrace

open AlgebraicGeometry

-- Poincaré reciprocal functional equation P_1(S, p*T) = p * P_1(T, S)
-- plus live LCF `by cas_lefschetz` certification of E_5 : y^2 = x^3 + x + 1 over F_5
-- (N_1 = 9, N_2 = 27, a_5 = -3, 4*5 - (-3)^2 = 11 >= 0, Deligne-Hasse-Weil!):
theorem live_weil_reciprocal_fe
    (R : HigherAlgebra.CommRing1)
    (p ap T S : HigherAlgebra.crCar R) :
    weilH1HomPoly R p ap S (HigherAlgebra.crMul R p T) =
      HigherAlgebra.crMul R p (weilH1HomPoly R p ap T S) :=
  weil_curve_reciprocal_functional_eq R p ap T S

theorem live_ordinary_elliptic_f5_weil :
    WeilAlg.WeilTraceCert
      5
      [wlZ 0, wlZ 0, wlZ 0, wlZ 1, wlZ 1]
      [wlZ 9, wlZ 27, wlZm3] := by
  cas_lefschetz
```

```en invalid
import AlgebraicGeometry.LefschetzWeilTrace

open AlgebraicGeometry

-- NC-20c guard: singular nodal cubic y^2 = x^3 + x^2 over F_5 has Δ ≡ 0 (mod 5)
-- and N_1 = 6, N_2 = 26 != 36 = 5^2 + 1 - (0^2 - 10), so `by cas_lefschetz` rejects it!
theorem invalid_singular_nodal_cubic_f5 :
    WeilAlg.WeilTraceCert
      5
      [wlZ 0, wlZ 1, wlZ 0, wlZ 0, wlZ 0]
      [wlZ 6, wlZ 26, wlZ 0] := by
  cas_lefschetz
```
