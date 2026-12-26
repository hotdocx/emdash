<a id="chapter-17"></a>

# 17. Synthetic Free Loop Spaces $\mathcal{L}X = X^{S^1}$, Mixed Complexes, and Cyclic Homology (`by cas_cyclic`)

Chapters 9 and 12 introduced Hochschild homology $HH_\bullet(A)$ (@vol1[chapter-9], @ha[5.3.3.1] / @kerodon[01CE] / @stacks[09PF]) and Kähler differentials $\Omega^1_{B/A}$ (@vol1[chapter-12], @ha[7.3.4.14]). Geometrically, Toën–Vezzosi and Lurie ([Lurie 2017](#ref-lurie-ha), @ha[5.5.3.8]; [Loday 1998](#ref-loday)) explain Connes' cyclic $B$-operator as the shadow of the canonical $S^1$-rotation action on the **derived free loop space $\mathcal{L}X := \mathrm{Map}(S^1, X)$**, turning Hochschild chains into a **Kassel–Loday mixed complex** $(M_\bullet, b, B)$ whose homotopy orbits, homotopy fixed points, and Tate construction compute **cyclic homology $HC_*$**, **negative cyclic homology $HC^-_*$** (with its Hodge filtration), and **2-periodic cyclic homology $HP_*$** ([Goodwillie 1985](#ref-goodwillie)).

In this chapter (`HigherAlgebra.LoopSpaceCyclicHomology`, `src/cas/cyclic_homology.ts`, and `src/stdlib/cyclic_bridge.ts`, `0` axioms, `0 LOC` TCB delta), we unite Volume 0's Higher Inductive `Circle` $S^1$ (@vol0[chapter-26]) with Connes' mixed complexes and introduce **`by cas_cyclic`** (`CyclicAlg.CyclicCert`)—certifying **Goodwillie's characteristic-0 nilpotent invariance** $HP_*(\mathbb{Q}[x]/(x^2)) \cong HP_*(\mathbb{Q})$ alongside its **characteristic-2 failure** on $\mathbb{F}_2[x]/(x^2)$!

---

## 17.1 Synthetic Free Loop Space $\mathcal{L}X := (S^1 \to X)$, Conjugacy Inertia, and Set Collapse

<!-- evidence:VOL1-CH17-FREE-LOOP-SPACE-AND-INERTIA -->

<!-- evidence:VOL1-CH17-NC20A-CIRCLE-LOOP-NONTRIVIALITY -->

For any 1-groupoid $X : \mathrm{Type}$, its **synthetic free loop space** is the internal mapping type `FreeLoopSpace X := Circle -> X` (@ha[5.5.3.8] / @symmetry[6.6]), equipped with basepoint evaluation `freeLoopEv0 : LX -> X` ($\gamma \mapsto \gamma(\mathrm{base})$) and constant-loop section `freeLoopConst : X -> LX` (`freeLoopEv0 ∘ freeLoopConst = id_X` judgmentally by `rfl`), commuting with binary products (`freeLoop_prod_equiv : L(X × Y) ≃ LX × LY`):

1. **Universal Inertia / Conjugacy Equivalence (`freeLoopSpace_equiv_sigma_loops`)**:
   Circle recursion (`JoinSpectra.circle_free_map_equiv`, @vol0[chapter-26]) establishes constructively for every $X$:
   $$
   \mathcal{L}X = (S^1 \to X) \;\xrightarrow{\;\sim\;}\; \sum_{x : X} (x = x).
   $$
   When $X = BG$ is a pointed connected delooping (@vol1[chapter-13], @symmetry[6.6]), $\sum_{x : BG}(x = x)$ is the univalent **conjugacy inertia groupoid $G /\!/_{\mathrm{conj}} G$**!
2. **Circle Loops $X^{S^1}$ vs. Infinitesimal Disk Loops `isSet_freeLoop_equiv_base`**:
   Whenever $X$ is 0-truncated (`IsSetGrpd X`), every self-identity $p : x = x$ equals `rfl`, collapsing $\mathcal{L}X \simeq X$ (`isSet_freeLoop_equiv_base`)—explaining why set-level schemes require either derived $\mathrm{CAlg}^{\Delta^{\mathrm{op}}}$ enhancement ($HH_*$) or synthetic infinitesimal disks $R[\varepsilon]/(\varepsilon^2)$ (@ha[7.3.4.14]) to see differential forms, whereas on non-0-truncated 1-groupoids such as $S^1$ itself, `circle_loop_fiber_not_unit`, `pointedFreeLoop_circle_not_unit`, and `freeLoop_circle_not_set` (`NC-20a` Part 2a) refute loop triviality and UIP!

---

## 17.2 Folded 2-Periodic Cyclic Complexes, Hodge-Filtered $HC^-$, and Certified Goodwillie Invariance (`by cas_cyclic`)

<!-- evidence:VOL1-CH17-PERIODIC-MIXED-COMPLEX-AND-GOODWILLIE -->

A truncated **2-periodic Kassel–Loday mixed complex** `PeriodicMixedComplex1 R` (@ha[5.3.3.2] / @stacks[09PF]) equips a 3-stage mixed complex $(C_0, C_1, C_2; b_1, b_2; B_0, B_1)$ with $B_1 \circ b_2 = 0$, folding into $C_{\mathrm{even}} := C_0 \oplus C_2 \rightleftarrows C_{\mathrm{odd}} := C_1$ via $D_{\mathrm{even}}(x_0, z_2) := B_0(x_0) + b_2(z_2)$ and $D_{\mathrm{odd}}(y_1) := (b_1(y_1), B_1(y_1))$:

- **`D_{cyc}^2 = 0` (`folded_even_after_odd_zero` & `folded_odd_after_even_zero`)**: Both $D_{\mathrm{even}} \circ D_{\mathrm{odd}} = B_0 b_1 + b_2 B_1 = 0$ and $D_{\mathrm{odd}} \circ D_{\mathrm{even}} = 0$ hold over every commutative ring $R$;
- **Algebraic de Rham Mixed Complexes & Hodge-Filtered $F^1 HC^-$ (`deRham_periodicMixedComplex`, `hodgeF1_lies_in_periodic_odd_kernel`)**: Every truncated de Rham complex $(\Omega^0, \Omega^1, \Omega^2, 0, d^0, d^1)$ forms a canonical `PeriodicMixedComplex1`, and Hodge-filtered negative cyclic 1-cocycles (`b_1(c_1) = 0`, `B_1(c_1) = 0`) embed into $\ker(D_{\mathrm{odd}})$;
- **LCF-Certified Goodwillie Invariance vs. Characteristic-2 Survival (`CyclicAlg.CyclicCert`, `by cas_cyclic`)**: On the **same** normalized integral mixed complex of $R[x]/(x^2)$ ($b_1 = 0$, $b_2(1 \otimes x \otimes x) = 2(x \otimes x)$, $B_0(x) = 1 \otimes x$, $B_1 = 0$):

| Algebra $A$ | `charMod` | Certified `[HH_0, HH_1, HC_0, HC_1, HP_{ev}, HP_{odd}]` | Theorem Owner | Phenomenon |
| --- | :---: | :---: | --- | --- |
| Ground field $\mathbb{Q}$ | `0` | **`[1, 0, 1, 0, 1, 0]`** | `base_field_q_cyclic` | Baseline $HP_{\mathrm{even}}(\mathbb{Q}) = \mathbb{Q}$, $HP_{\mathrm{odd}}(\mathbb{Q}) = 0$ |
| Dual numbers $\mathbb{Q}[x]/(x^2)$ | `0` | **`[2, 1, 2, 0, 1, 0]`** | `dual_numbers_q_goodwillie_invariance` | **Goodwillie's Theorem**: $HH_1 = 1 \neq 0$, yet **$HP_* = [1, 0] = HP_*(\mathbb{Q})$**! |
| Dual numbers $\mathbb{F}_2[x]/(x^2)$ | `2` | **`[2, 2, 2, 1, 2, 1]`** | `char2_dual_numbers_periodic_survival` | **Char-2 Non-Invariance**: $2 \equiv 0 \pmod 2$ kills $b_2$, so **$HP_{\mathrm{odd}} = 1 \neq 0$**! |
| Punctured torus $\mathbb{Q}[t, t^{-1}]$ | `0` | **`[3, 3, 3, 1, 1, 1]`** | `punctured_gm_laurent_periodic_cyclic` | Periodic de Rham residue $HP_{\mathrm{odd}}(\mathbb{G}_m) = \mathbb{Q}\cdot[\frac{dt}{t}]$ |

```en
import HigherAlgebra.LoopSpaceCyclicHomology

open HigherAlgebra

-- Universal inertia equivalence LX ≃ Σ (x : X), (x = x) (HA §5.5.3.8)
-- plus LCF-certified Goodwillie nilpotent invariance HP_*(Q[x]/(x^2)) = [1, 0] (`by cas_cyclic`):
def live_free_loop_inertia (X : Type) : FreeLoopSpace X ≃ᵢ Sigma (x : X), (x = x) :=
  freeLoopSpace_equiv_sigma_loops X

theorem live_goodwillie_dual_numbers_q :
    CyclicAlg.CyclicCert
      0 2 2 1
      [[cyZ0, cyZ0], [cyZ0, cyZ0]]
      [[cyZ0], [cyZ2]]
      [[cyZ0, cyZ1], [cyZ0, cyZ0]]
      [[cyZ0, cyZ0]]
      [2, 1, 2, 0, 1, 0] := by
  cas_cyclic
```

```en invalid
import HigherAlgebra.LoopSpaceCyclicHomology

open HigherAlgebra

-- NC-20a guard: claiming char-0 Goodwillie vanishing HP_odd = 0 on F_2[x]/(x^2) in char 2
-- is deterministically rejected by `CyclicAlg.CyclicCert`!
theorem invalid_char2_goodwillie_vanishing :
    CyclicAlg.CyclicCert
      2 2 2 1
      [[cyZ0, cyZ0], [cyZ0, cyZ0]]
      [[cyZ0], [cyZ2]]
      [[cyZ0, cyZ1], [cyZ0, cyZ0]]
      [[cyZ0, cyZ0]]
      [2, 2, 2, 1, 1, 0] := by
  cas_cyclic
```
