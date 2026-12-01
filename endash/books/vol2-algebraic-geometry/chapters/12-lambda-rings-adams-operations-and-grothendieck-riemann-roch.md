<a id="chapter-12"></a>

# Chapter 12. Special $\lambda$-Rings, Adams Operations $\psi^k$, and Grothendieck–Riemann–Roch

Chapters 3, 6, and 9 established three foundational pillars on the projective line $\mathbb{P}^1_R$: genus-0 **Riemann–Roch** $\chi(\mathbb{P}^1_R, \mathcal{O}(n)) = n + 1$ (@vol2[chapter-3], @ega[III.2.1]), the **tangent bundle identification** $T_{\mathbb{P}^1/R} \simeq \mathcal{O}(2)$ dual to $\omega_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$ (@vol2[chapter-6], @ega[IV.16.5]), and the **Grothendieck $K_0$ decomposition** $(\mathrm{rk}, c_1) : K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} \mathbb{Z} \oplus \mathbb{Z}$ (@vol2[chapter-9], @sga[6.IV.2] / @stacks[0B0F]). In Berthelot–Grothendieck–Illusie *SGA 6* ([Grothendieck SGA 6](#ref-sga), @sga[6.V.2], @sga[6.VIII.3]; @stacks[02U0]), exterior powers $\Lambda^k \mathcal{E}$ equip $K_0(X)$ with a **$\lambda$-ring structure** and **Adams operations $\psi^k$**, while the **Grothendieck–Riemann–Roch theorem** measures the failure of the Chern character $\mathrm{ch} : K_0(X) \to A^*(X)$ to commute with proper pushforward $p_!$ via the **Todd class $\mathrm{td}(T_{X/S})$**!

> **Alignment Box 12.1 — Nine-Source Synthesis: $\lambda$-Rings, Adams $\psi^k$, & Denominator-Free Curve GRR (@sga[6.V.2] / @sga[6.V.4] / @sga[6.VIII.3], @ega[III.2.5] / @stacks[02U0], @ha[1.2.2.4]).**
>
> - **Rational Power-Series Denominators vs. Integral Dimension-1 Algebra:**
>   Over a general smooth $d$-fold, $\mathrm{ch}(\mathcal{L}) = \sum_{m=0}^d \frac{c_1(\mathcal{L})^m}{m!}$ and $\mathrm{td}(T_X) = 1 + \frac{1}{2} c_1(T_X) + \frac{1}{12}(c_1^2 + c_2) + \cdots$ require $\mathbb{Q}$-coefficients. On $\mathbb{P}^1_R$, $h^2 = 0$ in $A^*(\mathbb{P}^1) = \mathbb{Z}[h]/(h^2)$ AND $c_1(T_{\mathbb{P}^1}) = c_1(\mathcal{O}(2)) = 2h$ is *even*, so both $\mathrm{ch}([\mathcal{O}(n)]) = 1 + n h$ and $\mathrm{td}(T_{\mathbb{P}^1}) = 1 + \frac{2}{2} h = 1 + h$ live **integrally in $\mathbb{Z}[h]/(h^2)$ with zero denominators**!
> - **Constructive Realization in `endash` (`AlgebraicGeometry.LambdaRingsGRR`, `0` axioms):**
>   1. **Division-Free Binomial $\binom{z}{2}$ & Exterior Square $\lambda^2$ (`intBinom2_add`, `k0P1Lambda2_lineBundle`, `k0P1Lambda2_whitney_add`):**
>      Defines $\binom{z}{2} : \mathbb{Z} \to \mathbb{Z}$ structurally without dividing by $2$, proves universal Vandermonde $\binom{a+b}{2} = \binom{a}{2} + ab + \binom{b}{2}$, proves $\lambda^2([\mathcal{O}(n)]) = 0$ on every line bundle, and proves Whitney's sum law $\lambda^2(x + y) = \lambda^2(x) + xy + \lambda^2(y)$;
>   2. **Adams Operations $\psi^k$ (`adamsP1_on_lineBundle`, `adamsP1_mul`, `chow_adams2_eq_newton`):**
>      Proves Newton's identity $\psi^2(x) = x^2 - 2\lambda^2(x)$, ring multiplicativity $\psi^k(xy) = \psi^k(x)\psi^k(y)$, composition $\psi^m \circ \psi^k = \psi^{mk}$, and the line-bundle power law **$\psi^k([\mathcal{O}(n)]) = [\mathcal{O}(kn)]$**;
>   3. **Functorial Grothendieck–Riemann–Roch (`chernCharP1_mul`, `grr_projective_line`):**
>      Proves $\mathrm{ch} : K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} A^*(\mathbb{P}^1)$ is a ring isomorphism and proves for *all* $e \in K_0^{\mathrm{glued}}(\mathbb{P}^1_R)$:
>      $$\mathrm{ch}_{\mathrm{pt}}\bigl(p_!(e)\bigr) \;=\; p_*\bigl(\mathrm{ch}(e) \cdot \mathrm{td}(T_{\mathbb{P}^1/R})\bigr) \;=\; \chi(\mathbb{P}^1_R, e).$$
> - **Soundness Controls (`NC-20b` Part 2):**
>   `grr_fails_without_todd_class` proves $p_*(\mathrm{ch}([\mathcal{O}_{\mathbb{P}^1}])) = 0 \neq 1 = \chi(\mathbb{P}^1_R, \mathcal{O}_{\mathbb{P}^1})$, and `k0P1Lambda2_not_additive` proves $\lambda^2([\mathcal{O}] + [\mathcal{O}]) = [\mathcal{O}] \neq 0$.

## 12.1 Exterior-Power $\lambda$-Operations and Adams Operations $\psi^k$ on $K_0^{\mathrm{glued}}(\mathbb{P}^1_R)$

<!-- evidence:VOL2-CH12-LAMBDA-RINGS-AND-ADAMS-OPERATIONS -->

On `K0GluedP1` (@vol2[chapter-9]), tensor product multiplication satisfies $[\mathcal{O}(m)] \cdot [\mathcal{O}(n)] = [\mathcal{O}(m + n)]$ (`k0P1Mul_line_bundles`). Defining `intBinom2 : Int -> Int` recursively via triangular numbers on both signs satisfies $\binom{z+1}{2} = z + \binom{z}{2}$ (`intBinom2_add_one`), universal Vandermonde $\binom{a+b}{2} = \binom{a}{2} + ab + \binom{b}{2}$ (`intBinom2_add`), and $2\binom{z}{2} = z(z - 1)$ (`intBinom2_double`, @sga[6.V.2]).

Setting $\lambda^2(r, d) := (\binom{r}{2}, (r - 1)d)$ (`k0P1Lambda2`) annihilates every rank-1 line bundle $\lambda^2([\mathcal{O}(n)]) = 0$ (`k0P1Lambda2_lineBundle`), satisfies Whitney's exterior sum formula $\lambda^2(x + y) = \lambda^2(x) + xy + \lambda^2(y)$ (`k0P1Lambda2_whitney_add`), and yields the **Adams operations** $\psi^k(r, d) := (r, k d)$ (`adamsP1`, @sga[6.V.4] / @stacks[02U0]) satisfying $\psi^2(x) = x^2 - 2\lambda^2(x)$ (`chow_adams2_eq_newton`), $\psi^k(xy) = \psi^k(x)\psi^k(y)$ (`adamsP1_mul`), and $\psi^k([\mathcal{O}(n)]) = [\mathcal{O}(kn)]$ (`adamsP1_on_lineBundle`).

## 12.2 Chow Intersection Ring $A^*(\mathbb{P}^1)$, Todd Class $\mathrm{td}(T_{\mathbb{P}^1}) = 1 + h$, and Grothendieck–Riemann–Roch

<!-- evidence:VOL2-CH12-CHOW-TODD-AND-GRR -->

<!-- evidence:VOL2-CH12-NC20B2-TODD-NECESSITY-AND-LAMBDA2 -->

In the graded **Chow ring** `ChowRingP1 := Z × Z` ($\mathbb{Z}[h]/(h^2)$ with `chowHyperplane_sq_zero : h^2 = 0` and degree trace `chowPushP1 (a_0, a_1) := a_1`), `chernCharP1` sends $[\mathcal{O}(n)] \mapsto 1 + n h$ (`chernCharP1_lineBundle`) and preserves ring multiplication (`chernCharP1_mul`). Multiplying $\mathrm{ch}(e) = (\mathrm{rk}(e), c_1(e))$ by the integral Todd class `toddTangentP1 := (1, 1)` ($1 + h = \mathrm{td}(\mathcal{O}(2))$) yields $(\mathrm{rk}(e), \mathrm{rk}(e) + c_1(e))$, whose codimension-1 degree pushforward equals $p_!(e) = \mathrm{rk}(e) + c_1(e) = \chi(\mathbb{P}^1_R, e)$ (`grr_projective_line`, @sga[6.VIII.3] / @ega[III.2.5] / @stacks[02U0])! Omitting the Todd factor fails already on the structure sheaf $\mathcal{O}_{\mathbb{P}^1}$ (`grr_fails_without_todd_class`).

```en
import AlgebraicGeometry.LambdaRingsGRR

open AlgebraicGeometry

-- Adams line-bundle power law ψ^k([O(n)]) = [O(k*n)], Functorial Grothendieck-Riemann-Roch
-- ch(p_! e) = p_*(ch(e) * td(T_{P^1})) (SGA 6 VIII.3), and NC-20b Todd-class necessity:
theorem live_adams_twisting_sheaf (k n : Int) :
    adamsP1 k (k0LineClass n) = k0LineClass (f3IntMul k n) :=
  adamsP1_on_lineBundle k n

theorem live_grr_projective_line (e : K0GluedP1) :
    k0ProperPushP1 e = chowPushP1 (chowMulP1 (chernCharP1 e) toddTangentP1) :=
  grr_projective_line e

theorem live_grr_needs_todd
    (hNaive : k0ProperPushP1 k0P1OneClass = chowPushP1 (chernCharP1 k0P1OneClass)) :
    Empty :=
  grr_fails_without_todd_class hNaive
```

```en invalid
import AlgebraicGeometry.LambdaRingsGRR

open AlgebraicGeometry

-- NC-20b guard: claiming ch commutes with pushforward WITHOUT the Todd class td(T_{P^1}) = 1 + h
-- fails closed (1 != 0)!
theorem invalid_todd_free_grr :
    k0ProperPushP1 k0P1OneClass = chowPushP1 (chernCharP1 k0P1OneClass) :=
  rfl
```
