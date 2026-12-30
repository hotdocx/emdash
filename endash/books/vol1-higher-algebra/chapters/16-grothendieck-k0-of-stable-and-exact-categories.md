<a id="chapter-16"></a>

# 16. Grothendieck $K_0$ of Stable and Exact Categories

Chapters 2 and 3 introduced the data of stable $(\infty,1)$-categories (@ha[1.1.1.9]), Verdier triangulated homotopy categories $h\mathcal{C}$ (@ha[1.1.3.6] / @kerodon[017R]), and Beilinson–Bernstein–Deligne abelian hearts $\mathcal{C}^\heartsuit$ (@ha[1.2.1.11] / @vol0[chapter-31]). Following Grothendieck's *SGA 6* ([Grothendieck SGA 6](#ref-sga), @sga[6.IV.2]; @stacks[0B0F]) and Lurie's *Higher Algebra* ([Lurie 2017](#ref-lurie-ha), @ha[1.2.2.4] / @mathlib[Algebra.Category.ModuleCat.KTheory]), the **zeroth algebraic $K$-group $K_0(\mathcal{C})$** is the universal abelian group decategorifying exact sequences or fiber/cofiber triangles into additive equations $[Y] = [X] + [Z]$.

In this chapter (`AlgebraicGeometry.GrothendieckK0Chern`, `0` axioms), we study additive maps out of exact and stable presentations. Given the corresponding receptor and the stated bounded three-term data, we prove **Euler–Poincaré alternating-sum invariance** $\sum (-1)^i [C^i] = \sum (-1)^i [H^i(C^\bullet)]$, prove **suspension negation $[X[1]] = -[X]$**, and preview the geometric $K_0$-classification $K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \simeq \mathbb{Z} \oplus \mathbb{Z}$.

---

## 16.1 Exact $K_0$-Receptors and the Euler–Poincaré Alternating-Sum Theorem

<!-- evidence:VOL1-CH16-EXACT-K0-AND-EULER-POINCARE -->

Given an exact-sequence datum `ExactSeqDatum1` (objects equipped with a zero object `zeroObj`, short exact sequence relation `SES A B C`, and the canonical trivial sequence $0 \to 0 \to 0 \to 0$) and a target abelian group $G : \mathrm{AbGroup1}$, an **exact $K_0$-receptor** `ExactK0Receptor1 E G` assigns a class $[-]: \mathrm{Obj}(E) \to G$ turning every short exact sequence $0 \to A \to B \to C \to 0$ into $[B] = [A] + [C]$ (@sga[6.IV.2] / @stacks[0B0F]):

1. **Zero Annihilation (`exactK0_zero`)**: Applying `sesAdd` to $0 \to 0 \to 0 \to 0$ yields $[0] = [0] + [0]$, hence $[0] = 0_G$ by group cancellation (`ab_cancel_self_eq_zero`);
2. **Bounded Euler–Poincaré Theorem (`euler_poincare_three_term`)**: For any bounded 3-term cochain complex $0 \to C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2 \to 0$ decomposed into cycle, boundary, and cohomology short exact sequences
   $$
   0 \to H^0 \to C^0 \to B^1 \to 0, \quad
   0 \to Z^1 \to C^1 \to B^2 \to 0, \quad
   0 \to B^1 \to Z^1 \to H^1 \to 0, \quad
   0 \to B^2 \to C^2 \to H^2 \to 0,
   $$
   telescoping cancellation of $[B^1]$, $[Z^1]$, and $[B^2]$ proves:
   $$
   [C^0] - [C^1] + [C^2] \;=\; [H^0] - [H^1] + [H^2].
   $$

---

## 16.2 Triangulated and Stable $K_0$: Shift Negation $[X[1]] = -[X]$

<!-- evidence:VOL1-CH16-STABLE-TRIANGULATED-K0 -->

On any Chapter 2 `TriangulatedCat` $h\mathcal{C}$ (@vol1[chapter-2], @ha[1.1.3.6] / @kerodon[017R]), `TriangulatedK0Receptor TC G` requires $[Y] = [X] + [Z]$ across every distinguished triangle $X \xrightarrow{f} Y \xrightarrow{g} Z \xrightarrow{h} X[1]$ (@ha[1.2.2.4]):

- **Zero Class (`triangulatedK0_zero`)**: Verdier axiom `TR1` supplies $0 \xrightarrow{\mathrm{id}} 0 \to 0 \to 0[1]$, forcing $[0] = [0] + [0]$, so $[0] = 0_G$;
- **Suspension Negation (`triangulatedK0_shift_neg`)**: Rotating the `TR1` identity triangle $X \xrightarrow{\mathrm{id}_X} X \to 0 \to X[1]$ once via `TR2` (`tr2Rotate`) produces a distinguished triangle
  $$
  X \;\longrightarrow\; 0 \;\longrightarrow\; X[1] \;\xrightarrow{\;-\mathrm{id}_{X[1]}\;}\; X[1],
  $$
  forcing $[X] + [X[1]] = [0] = 0_G$, and therefore **`[X[1]] = -[X]`** (`triangulatedK0_double_shift : [(X[1])[1]] = [X]`)! Similarly, `StableK0Receptor` on `StableExt.StableCat` (@ha[1.1.1.9]) yields $[\Sigma X] = -[X]$ (`stableK0_susp_neg`).

---

## 16.3 Preview of Geometric $K_0$: Projective Line Decomposition and Unipotence

<!-- evidence:VOL1-CH16-GEOMETRIC-K0-P1-BRIDGE -->

When $K_0$ is applied to glued locally free sheaves on the projective line $\mathbb{P}^1_R$, the Euler short exact sequence $0 \to \mathcal{O}(n - 2) \to \mathcal{O}(n - 1)^{\oplus 2} \to \mathcal{O}(n) \to 0$ imposes the universal second-difference relation $[\mathcal{O}(n)] - 2[\mathcal{O}(n - 1)] + [\mathcal{O}(n - 2)] = 0$. In `AlgebraicGeometry.GrothendieckK0Chern`, quotienting formal combinations of twisting sheaves by these exact relations (`K0GluedP1`) yields the constructive equivalence

$$
(\mathrm{rk}, c_1) : K_0^{\mathrm{glued}}(\mathbb{P}^1_R) \;\xrightarrow{\;\sim\;}\; \mathbb{Z} \oplus \mathbb{Z} \;\cong\; \mathbb{Z}[\tau]/(\tau^2),
$$

(`k0_p1_rank_c1_equiv`), where the reduced hyperplane class $\tau := [\mathcal{O}(1)] - [\mathcal{O}(0)]$ satisfies **$\tau^2 = 0$** (`k0_p1_tau_sq_zero`) while remaining **non-zero** (`k0_p1_tau_nonzero`, `NC-19b` Part 3)!

```en
import AlgebraicGeometry.GrothendieckK0Chern

open AlgebraicGeometry

-- Universal stable/triangulated shift negation [X[1]] = -[X] (HA §1.2.2.4),
-- plus K_0^{glued}(P^1_R) ≃ Z × Z and unipotence ([O(1)] - [O(0)])^2 = 0:
theorem live_triangulated_shift_neg
    (TC : HigherAlgebra.TriangulatedCat)
    (G : AbGroup1)
    (R : TriangulatedK0Receptor TC G)
    (X : HigherAlgebra.preObj (HigherAlgebra.TriangulatedCat.pre TC)) :
    @TriangulatedK0Receptor.cls TC G R (HigherAlgebra.TriangulatedCat.shiftObj TC X) =
      abNeg G (@TriangulatedK0Receptor.cls TC G R X) :=
  triangulatedK0_shift_neg TC G R X

def live_k0_p1_chern : K0GluedP1 ≃ᵢ Prod Int Int :=
  k0_p1_rank_c1_equiv

theorem live_k0_tau_unipotent_yet_nonzero :
    Prod (k0P1TauSqClass = k0P1ZeroClass) ((k0P1TauClass = k0P1ZeroClass) -> Empty) :=
  (k0_p1_tau_sq_zero, k0_p1_tau_nonzero)
```
