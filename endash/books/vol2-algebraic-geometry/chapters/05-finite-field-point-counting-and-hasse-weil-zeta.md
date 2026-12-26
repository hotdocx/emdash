<a id="chapter-5"></a>

# Chapter 5. Finite-Field Projective Point Counting, the Fano Plane, and Hasse–Weil Zeta Rationality

André Weil's 1949 landmark *“Numbers of solutions of equations in finite fields”*
([Weil 1949](#ref-weil-1949)) unified diophantine point counting over $\mathbb{F}_q$
with the cohomological invariants of Chapters 2–4: for a smooth projective curve
$X / \mathbb{F}_q$ of genus $g$, the **Hasse–Weil Zeta function**
$Z_{X/\mathbb{F}_q}(t) = \exp\bigl(\sum_{m \ge 1} \lvert X(\mathbb{F}_{q^m})\rvert\,t^m / m\bigr)$
is a **rational function** satisfying the **Riemann–Roch functional equation**
$Z_{X/\mathbb{F}_q}(1 / (q t)) = q^{1 - g} t^{2 - 2g} Z_{X/\mathbb{F}_q}(t)$!

In this chapter (`AlgebraicGeometry.ProjHilbertZeta`, `0` axioms), we connect
Volume 0's constructive `Fintype1` combinatorics (@vol0[chapter-33], @symmetry[2.24])
to projective cellular point counting, the **7-point Fano plane $\mathbb{P}^2(\mathbb{F}_2)$**,
Veronese smooth conics, and the rationality and functional equation of
$Z_{\mathbb{P}^1/\mathbb{F}_q}(t)$.

> **Alignment Box 5.1 — Multi-Source Synthesis: Cellular Point Counting & Hasse–Weil Zeta Series (@ega[II.2.4], @ega[III.2.4] / @stacks[01J6] / @stacks[020M] / @symmetry[2.24] / @mathlib[Data.Fintype.Card]).**
>
> - **Classical Quotient Enumeration vs. Formal Log-Derivative Analyticity ([Weil 1949](#ref-weil-1949), [Hartshorne 1977](#ref-hartshorne) Appendix C):**
>   Counts $\mathbb{P}^n(\mathbb{F}_q) = (\mathbb{F}_q^{n+1} \setminus \{0\}) / \mathbb{F}_q^\times$
>   as $(q^{n+1} - 1) / (q - 1)$ using non-constructive quotient sets and manipulates
>   $Z_{X/\mathbb{F}_q}(t)$ as a complex or $\mathbb{Q}$-adic analytic function.
> - **Constructive Synthetic Realization in `endash` (`AlgebraicGeometry.ProjHilbertZeta`, `0` axioms):**
>   1. **Bruhat / Hyperplane Cell Stratification (`projSpace_cell_decomp_equiv`, `projSpaceFintype_card`, `fanoPlane_equiv_fin7`):**
>      Decomposes $\mathbb{P}^{n+1}(k) \simeq \mathbb{A}^{n+1}(k) \sqcup \mathbb{P}^n(k)$
>      into normalized $[x_0 : \dots : x_n : 1]$ and hyperplane $[x_0 : \dots : x_n : 0]$
>      cells, decoupling `projSpaceEquivFin` from `.fst` so $\lvert\mathbb{P}^n(k)\rvert = \sum_{i=0}^n q^i$
>      holds judgmentally by `rfl` while producing explicit bijections
>      $\mathbb{P}^2(\mathbb{F}_2) \simeq \mathrm{Fin}\,7$ (`fanoPlane_equiv_fin7`)
>      and $\mathbb{P}^3(\mathbb{F}_2) \simeq \mathrm{Fin}\,15$ (`proj3_f2_equiv_fin15`);
>   2. **Veronese Smooth Conic Bijection (`smoothConic_equiv_p1`, `smoothConic_fintype_card_eq_q_plus_1`):**
>      Constructs $C(R) \simeq \mathbb{P}^1(R)$ for $x_0 x_2 = x_1^2$ over any
>      `SetCommRing1`, proving $\lvert C(\mathbb{F}_q)\rvert = q + 1$;
>   3. **Ring-Polymorphic Zeta Rationality & Functional Equation (`zeta_p1_rational_series_deg_succ2`, `zeta_p1_functional_equation_units`):**
>      Defines $Z_{\mathbb{P}^1}(t) = \sum_{m \ge 0} \lvert\mathrm{Sym}^m\mathbb{P}^1(\mathbb{F}_q)\rvert\,t^m$
>      ($z_m = \sum_{j=0}^m q^j$) over *any* commutative ring $R$, proves
>      $(1 - t)(1 - qt)Z_{\mathbb{P}^1}(t) = 1$ at every degree $t^m$, and proves
>      $Z_{\mathbb{P}^1}((qt)^{-1}) = q t^2 Z_{\mathbb{P}^1}(t)$ matching Chapter 3's
>      genus $g(\mathbb{P}^1) = 0$!
> - **Functional-Equation Exponent Guard (`NC-18b` Part 3d):**
>   Replacing the Riemann–Roch prefactor $q^{1-g} t^{2-2g} = q t^2$ by a linear
>   prefactor $q t^1$ is refuted over every commutative ring whenever $q t \in R^\times$,
>   $(1 - t)(1 - qt)$ is regular, and $t \neq 1_R$ (`zeta_p1_wrong_linear_exponent_refuted`)!

## 5.1 Cellular Point Counting, the 7-Point Fano Plane, and Smooth Conics

<!-- evidence:VOL2-CH5-CELL-DECOMP-FANO-PLANE-POINT-COUNT -->

<!-- evidence:VOL2-CH5-VERONESE-SMOOTH-CONIC-Q-PLUS-1 -->

Stratifying projective $n$-space (`ProjSpacePts k n`, @ega[II.2.4] / @stacks[01J6] /
@symmetry[2.24]) by its last coordinate yields $\mathbb{P}^0(k) = 1$ and
$\mathbb{P}^{n+1}(k) \simeq \mathbb{A}^{n+1}(k) \sqcup \mathbb{P}^n(k)$
(`projSpace_cell_decomp_equiv`). For any finite carrier $(k, \mathrm{fk} : \mathrm{Fintype1}\,k)$
of cardinality $q$, `projSpaceFintype_card` and `projCard_geom_series` establish:

$$
\lvert\mathbb{P}^n(\mathbb{F}_q)\rvert \;=\; \sum_{i=0}^n q^i,
\qquad
q \cdot \lvert\mathbb{P}^n(\mathbb{F}_q)\rvert + 1 \;=\; \lvert\mathbb{P}^n(\mathbb{F}_q)\rvert + q^{n+1}.
$$

Over $\mathbb{F}_2$ (`Bool`) and $\mathbb{F}_3$ (`Fin 3`), NbE computes by `rfl`:
$\lvert\mathbb{P}^1(\mathbb{F}_2)\rvert = 3$ (`card_p1_f2`), **the 7-point Fano
plane $\lvert\mathbb{P}^2(\mathbb{F}_2)\rvert = 4 + 2 + 1 = 7$** (`card_fano_plane_p2_f2`,
`fanoPlane_equiv_fin7`), $\lvert\mathbb{P}^3(\mathbb{F}_2)\rvert = 15$ (`card_p3_f2`),
and $\lvert\mathbb{P}^1(\mathbb{F}_3)\rvert = 4$ (`card_p1_f3`), while rational
parametrization $[t^2 : t : 1] \sqcup \{[1 : 0 : 0]\}$ identifies the smooth
plane conic $x_0 x_2 - x_1^2 = 0$ with $\mathbb{P}^1$ (`smoothConic_equiv_p1`,
`smoothConic_fintype_card_eq_q_plus_1`).

## 5.2 Hasse–Weil Zeta Rationality and the Riemann–Roch Functional Equation

<!-- evidence:VOL2-CH5-HASSE-WEIL-ZETA-RATIONALITY-AND-FE -->

<!-- evidence:VOL2-CH5-NC18B3D-BROKEN-ZETA-EXPONENT -->

Expanding $Z_{\mathbb{P}^1/\mathbb{F}_q}(t) = \sum_{m \ge 0} \lvert\mathrm{Sym}^m\mathbb{P}^1(\mathbb{F}_q)\rvert\,t^m = \sum_{m \ge 0} \lvert\mathbb{P}^m(\mathbb{F}_q)\rvert\,t^m$
gives $z_0 = 1$ and $z_{m+1} = q z_m + 1$ (`zetaSeriesCoeffP1`, @ega[III.2.4] /
@stacks[020M]). Multiplying by $\zeta_{\mathrm{den}}(q, t) := (1 - t)(1 - qt) = 1 - (q + 1)t + q t^2$
annihilates every positive degree (`zeta_p1_rational_series_deg1`,
`zeta_p1_rational_series_deg_succ2`):

$$
(1 - t)(1 - qt)\,Z_{\mathbb{P}^1/\mathbb{F}_q}(t) \;=\; 1,
\qquad
Z_{\mathbb{P}^1/\mathbb{F}_q}\!\left(\frac{1}{qt}\right) \;=\; q t^2\,Z_{\mathbb{P}^1/\mathbb{F}_q}(t).
$$

Here $q^{1 - g} t^{2 - 2g} = q t^2$ reflects Chapter 3's genus $g(\mathbb{P}^1) = 0$
and canonical degree $\deg(\omega_{\mathbb{P}^1}) = 2g - 2 = -2$
(`zeta_p1_functional_equation_cleared`, `zeta_p1_functional_equation_units`), and
`zeta_p1_wrong_linear_exponent_refuted` refutes any forged linear exponent $q t^1$.

```en
import AlgebraicGeometry.ProjHilbertZeta

open AlgebraicGeometry

-- Live NbE verification of finite-field projective point counts, including the 7-point Fano plane:
theorem ch5_card_p1_f2 : projCardSum 2 1 = 3 := rfl
theorem ch5_card_fano_p2_f2 : projCardSum 2 2 = 7 := rfl
theorem ch5_card_p3_f2 : projCardSum 2 3 = 15 := rfl
theorem ch5_card_p2_f3 : projCardSum 3 2 = 13 := rfl

def ch5_fano_equiv : ProjSpacePts Bool 2 ≃ᵢ Fin 7 := fanoPlane_equiv_fin7
```

```en
open AlgebraicGeometry

-- Hasse–Weil Zeta series rationality and Riemann–Roch functional equation on P^1:
def ch5_zeta_deg_succ2 := zeta_p1_rational_series_deg_succ2
def ch5_zeta_fe_cleared := zeta_p1_functional_equation_cleared
def ch5_zeta_fe_units := zeta_p1_functional_equation_units
def ch5_nc18b_zeta_exp := zeta_p1_wrong_linear_exponent_refuted
```

```en invalid
import AlgebraicGeometry.ProjHilbertZeta

open AlgebraicGeometry

-- NC-18b (Part 3d): Claiming the Fano plane P^2(F_2) has 6 points instead of 7 fails!
theorem bogus_fano_plane_card_6 : projCardSum 2 2 = 6 := rfl
```
