<a id="chapter-9"></a>

# Chapter 9. Grothendieck $K_0(\mathbb{P}^1_R) \cong \mathbb{Z} \oplus \mathbb{Z}$, Projective Bundle Decomposition, and the First Chern Character

In Chapter 2 we proved $\mathrm{deg} : \mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} (\mathbb{Z}, +)$ (@vol2[chapter-2], @ega[II.4.2] / @stacks[0BXJ]), and in Chapter 3 we proved exactness of the Euler sequence $0 \to \Omega^1_{\mathbb{P}^1/R} \to \mathcal{O}(-1)^{\oplus 2} \to \mathcal{O}_{\mathbb{P}^1} \to 0$ with $\Omega^1_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$ (@vol2[chapter-3], @ega[IV.16.5] / @stacks[0FMI]). Following Berthelot–Grothendieck–Illusie *SGA 6* ([Grothendieck SGA 6](#ref-sga), @sga[6.IV.2] — *Théorie des intersections et théorème de Riemann–Roch*) and @vol1[chapter-16] (@ha[1.2.2.4] / @stacks[0B0F]), passing from line bundles $\mathrm{Pic}(X)$ to the **Grothendieck $K$-ring $K_0(X)$** of vector bundles replaces tensor degrees with the **rank and first Chern character** $(\mathrm{rk}, c_1)$.

In this chapter (`AlgebraicGeometry.GrothendieckK0Chern`, `0` axioms), we construct $K_0^{\mathrm{glued}}(\mathbb{P}^1_R)$ as a HoTT set-quotient (`Trunc0`) modulo twisted Euler short exact sequences, prove the **Projective Line $K_0$ Isomorphism** $(\mathrm{rk}, c_1) : K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} \mathbb{Z} \oplus \mathbb{Z} \cong \mathbb{Z}[\tau]/(\tau^2)$, and prove **unipotence $([\mathcal{O}(1)] - [\mathcal{O}(0)])^2 = 0$** paired with `NC-19b` (Part 3) non-triviality $[\mathcal{O}(1)] - [\mathcal{O}(0)] \neq 0$.

> **Alignment Box 9.1 — Eight-Source Synthesis: Projective Bundle $K_0$ & First Chern Character (@sga[6.IV.2] / @ega[IV.16.4] / @stacks[0B0F] / @ha[1.2.2.4] / @kerodon[017R] / @mathlib[Algebra.Category.ModuleCat.KTheory]).**
>
> - **Classical Grothendieck–Birkhoff / Quillen $K_0(\mathbb{P}^1)$ Theorem ([Grothendieck SGA 6](#ref-sga) Exposé VI):**
>   Proves $K_0(\mathbb{P}^n_S) \cong K_0(S)[T] / ((1 - T)^{n+1})$ for $T = [\mathcal{O}(-1)]$ using Koszul resolutions of the diagonal $\Delta \subseteq \mathbb{P}^n \times_S \mathbb{P}^n$.
> - **Constructive HoTT `Trunc0` Quotient Realization in `endash` (`AlgebraicGeometry.GrothendieckK0Chern`, `0` axioms):**
>   1. **Euler Second-Difference Relation (`K0CoreStep`, `K0GluedP1`):**
>      Twisting Chapter 3's Euler exact sequence by $\mathcal{O}(n)$ yields $0 \to \mathcal{O}(n-2) \to \mathcal{O}(n-1)^{\oplus 2} \to \mathcal{O}(n) \to 0$, imposing $[\mathcal{O}(n)] = 2[\mathcal{O}(n-1)] - [\mathcal{O}(n-2)]$ on formal $\mathbb{Z}$-combinations of twisting sheaves inside `K0GluedP1`;
>   2. **Invariant Extraction & Basis Reduction (`k0P1RankChern`, `k0Gen_reduces_to_basis`, `k0_p1_rank_c1_equiv`):**
>      Verifies that $\mathrm{rk}(\sum m_i [\mathcal{O}(n_i)]) = \sum m_i$ and $c_1(\sum m_i [\mathcal{O}(n_i)]) = \sum m_i n_i$ are invariant across every Euler step (`k0Rel_preserves_rankChern`: $n - 2(n-1) + (n-2) = 0$!), while bidirectional Euler induction reduces every positive and negative twist $[\mathcal{O}(n)]$ to $(1 - n)[\mathcal{O}(0)] + n[\mathcal{O}(1)]$, proving $K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \simeq \mathbb{Z} \oplus \mathbb{Z} \cong \mathbb{Z}[\tau]/(\tau^2)$;
>   3. **Unipotence vs. Non-Vanishing Guard (`NC-19b` Part 3, `k0_p1_tau_sq_zero`, `k0_p1_tau_nonzero`):**
>      For $\tau := [\mathcal{O}(1)] - [\mathcal{O}(0)]$, tensoring gives $\tau^2 = [\mathcal{O}(2)] - 2[\mathcal{O}(1)] + [\mathcal{O}(0)] = 0$, whereas $c_1(\tau) = 1 \neq 0$ refutes $\tau = 0$ and $[\mathcal{O}(1)] = [\mathcal{O}(0)]$ (`k0_p1_o1_ne_o0`).

## 9.1 Rank, First Chern Class $c_1$, and $K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} \mathbb{Z} \oplus \mathbb{Z}$

<!-- evidence:VOL2-CH9-K0-GLUED-P1-CHERN-CHARACTER -->

Let `K0P1Gen := List (Prod Int Int)` represent formal integer linear combinations $\sum_i m_i [\mathcal{O}(n_i)]$ of Chapter 2's Serre twisting bundles on $\mathbb{P}^1_R$ (@sga[6.IV.2] / @stacks[0B0F]). Quotienting by zero-coefficient removal, adjacent twist addition, and the forward/backward twisted Euler exact-sequence steps (`K0CoreStep`) via Volume 0's `Pushout` + `Trunc0` coequalizer yields the set `K0GluedP1` (`k0GluedP1_isSet`).

Because both total rank $\mathrm{rk} = \sum m_i$ (`k0Core_preserves_rank`) and total degree / first Chern number $c_1 = \sum m_i n_i$ (`k0Core_preserves_chern`, via `f5_euler_chern_identity`: $m n = (2m)(n - 1) - m(n - 2)$) respect all generating relations, $(\mathrm{rk}, c_1)$ descends to `k0P1RankChern : K0GluedP1 -> Prod Int Int` with explicit section

$$
\mathrm{basis}(r, c) \;:=\; (r - c)\,[\mathcal{O}(0)] \;+\; c\,[\mathcal{O}(1)].
$$

Inducting upward on $n \ge 0$ (`k0_absorb_nonneg_pair`) and downward on $n < 0$ (`k0_absorb_neg_pair`) via the Euler steps proves every generator list reduces in `K0GluedP1` to `k0BasisGen (rk, c_1)` (`k0Gen_reduces_to_basis`), establishing (`k0_p1_rank_c1_equiv`, `k0_p1_ring_equiv_int_dualNumbers`):

$$
(\mathrm{rk}, c_1) : K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \;\xrightarrow{\;\sim\;}\; \mathbb{Z} \oplus \mathbb{Z} \;\simeq\; \mathbb{Z}[\varepsilon]/(\varepsilon^2).
$$

## 9.2 K-Ring Unipotence $([\mathcal{O}(1)] - 1)^2 = 0$ and `NC-19b` (Part 3) Non-Triviality

<!-- evidence:VOL2-CH9-EULER-UNIPOTENCE-TAU-SQ-ZERO -->

<!-- evidence:VOL2-CH9-NC19B3-K0-HYPERPLANE-NONTRIVIAL -->

Under Chapter 2's tensor product $\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)$ (`twist_tensor_add`), the reduced hyperplane class $\tau := [\mathcal{O}(1)] - [\mathcal{O}(0)]$ (`k0P1TauClass`) has formal square $\tau^2 = [\mathcal{O}(2)] - 2[\mathcal{O}(1)] + [\mathcal{O}(0)]$ (`k0P1TauSqClass`). Evaluating $(\mathrm{rk}, c_1)$ gives $(1 - 2 + 1, 2 - 2 + 0) = (0, 0)$ by `rfl`, so injectivity of `k0_p1_rank_c1_equiv` proves $\tau^2 = 0$ (`k0_p1_tau_sq_zero`). Yet `k0P1RankChern k0P1TauClass = (0, 1)`, so parity (`k0_int_one_ne_zero`) proves $\tau \neq 0$ (`k0_p1_tau_nonzero`) and $[\mathcal{O}(1)] \neq [\mathcal{O}(0)]$ (`k0_p1_o1_ne_o0`, `NC-19b` Part 3).

```en
import AlgebraicGeometry.GrothendieckK0Chern

open AlgebraicGeometry

-- Projective line K_0(P^1_R) ≃ Z ⊕ Z ≃ Z[ε]/(ε^2) (SGA 6 IV.2 / Stacks 0B0F):
def live_k0_p1_iso_dual_int :
    K0GluedP1 ≃ᵢ HigherAlgebra.crCar (DualNumbers1 IntCommRing1) :=
  k0_p1_ring_equiv_int_dualNumbers

-- Unipotent relation ([O(1)] - [O(0)])^2 = 0 vs. NC-19b non-vanishing [O(1)] != [O(0)]:
theorem live_k0_p1_unipotence_and_separation :
    Prod
      (k0P1TauSqClass = k0P1ZeroClass)
      ((k0LineClass k0IntOne = k0LineClass k0IntZero) -> Empty) :=
  (k0_p1_tau_sq_zero, k0_p1_o1_ne_o0)
```
