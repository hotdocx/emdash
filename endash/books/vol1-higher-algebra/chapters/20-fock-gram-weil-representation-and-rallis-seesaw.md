<a id="chapter-20"></a>

# 20. Fock–Gram Positivity, Finite Heisenberg–Weil Representations, Discrete Poisson Summation, and Categorical Rallis Seesaw Duality (`by cas_theta`)

Harmonic analysis on finite and adelic groups ([Weil 1964](#ref-weil-metaplectic); [Freitag–Kiehl 1988](#ref-freitag-kiehl), @weil[FK.I.12]; [Rallis 1984](#ref-rallis-seesaw); @ha[5.2.1.3]) rests on three algebraic pillars that admit a completely choice-free, constructive formulation: **positive-semidefinite Fock–Gram pairings** (@rh[Formalism.FockGram.StatementFock], @rh[Formalism.SmithDeterminants.StatementGram]), **metaplectic Fourier / Poisson self-duality**, and **Rallis seesaw adjointness** across reductive dual pairs (@rh[ThetaPairLifts.ThirdPlaceSeries.TopPlug]).

In this chapter (`HigherAlgebra.WeilRepresentationSeesaw` + `src/cas/theta_stepanov.ts` + `src/stdlib/theta_stepanov_bridge.ts`, `0` axioms), we prove division-free Fock–Gram positivity and Lagrange Cauchy–Schwarz, formalize the finite Heisenberg–Weil metaplectic operators and discrete Poisson summation, prove **inductive $m$-step Rallis seesaw folding** for towers of arbitrary length $m \in \mathrm{Nat}$, and introduce the trusted-kernel LCF tactic **`by cas_theta` (`ThetaAlg.ThetaSeesawCert`)**!

---

## 20.1 Weighted Fock–Gram Positivity and Division-Free Lagrange Cauchy–Schwarz

<!-- evidence:VOL1-CH20-FOCK-GRAM-AND-CAUCHY-SCHWARZ -->

For any list of nonnegative weights `ws : List Nat` and signed vectors `fs, gs : List SignedInt`, the weighted Fock–Gram inner product $\langle f, g\rangle_w := \sum_i w_i f_i g_i$ (`fockGramList`, @rh[Formalism.FockGram.StatementFock], @rh[Formalism.SmithDeterminants.StatementGram]) satisfies:

1. **Universal Self-Positivity (`fockGram_self_nonneg`)**: For all `ws : List Nat` and `fs : List SignedInt`, $0 \le_{\mathbb{Z}} \langle f, f\rangle_w$ by structural induction on `ws` and `hn_two_ab_le_sq_sum : 2ab \le a^2 + b^2`;
2. **Division-Free Cauchy–Schwarz (`fockGram2_unit_cauchy_schwarz`)**: Expanding Lagrange's cross-term identity $(f_1 g_2 - f_2 g_1)^2 \ge 0$ without division proves $(f_1 g_1 + f_2 g_2)^2 \le (f_1^2 + f_2^2)(g_1^2 + g_2^2)$ for all $f_1, f_2, g_1, g_2 \in \mathrm{Nat}$.

---

## 20.2 Finite Heisenberg–Weil Commutation, Discrete Poisson Summation, and Inductive $m$-Step Rallis Seesaw Folding

<!-- evidence:VOL1-CH20-HEISENBERG-WEIL-POISSON-AND-RALLIS-SEESAW -->

On $\mathbb{Z}/2\mathbb{Z}$-indexed signed signals `Z2SignedSignal := SignedInt × SignedInt`, translation $T_1(f_0, f_1) = (f_1, f_0)$, character modulation $M_1(f_0, f_1) = (f_0, -f_1)$, and the metaplectic Walsh–Fourier operator $S(f_0, f_1) = (f_0 + f_1, f_0 - f_1)$ (@weil[FK.I.12], @ha[5.2.1.3]) satisfy:

- **Weyl Cocycle Commutation & Fourier Intertwining (`heisenberg_weyl_commutation_z2`, `weilFourier_intertwines_trans_mod`)**: $M_1(T_1 f) = -T_1(M_1 f)$ and $S(T_1 f) = M_1(S f)$, while `heisenberg_noncommutative` (`NC-21b` Part 2a) refutes naive commutativity $M_1 T_1 = T_1 M_1$ on $\delta_0$;
- **Discrete Poisson Summation & Double-Fourier Inversion (`poisson_summation_z2_trivialSub`, `weilFourier_sq_eq_double`)**: $\sum_{\xi \in \mathbb{Z}/2\mathbb{Z}} \widehat{f}(\xi) =_{\mathbb{Z}} 2 f(0)$ (discrete lattice theta self-duality!) and $S(S f) =_{\mathbb{Z}} 2 f$;
- **Categorical Rallis Seesaw Duality & Inductive $m$-Step Chain Folding (`SeesawDualPair1`, `composeSeesawDualPair`, `iterated_theta_seesaw_chain_adj`, `iterated_seesaw_nonzero_pullback`)**:
  Packaging $\langle \Theta f, g\rangle_V = \langle f, \Theta^\dagger g\rangle_U$ into `SeesawDualPair1` (@rh[ThetaPairLifts.ThirdPlaceSeries.TopPlug])—instantiated concretely by `nat2_rallis_seesaw_adj` on $2 \times 2$ integral kernels—we prove **once by structural induction on `steps : List (EndoSeesawStep1 U R pairU)`** of arbitrary length $m$ that:
  $$
  \bigl\langle (\Theta_1 \circ \cdots \circ \Theta_m)(f_0),\, g_m \bigr\rangle_U \;=\; \bigl\langle f_0,\, (\Theta_m^\dagger \circ \cdots \circ \Theta_1^\dagger)(g_m) \bigr\rangle_U,
  $$
  so nonvanishing of the top period $\langle \Theta^{(m)}(f_0), g_m\rangle \neq 0_R$ pulls back constructively to both $\langle f_0, \Theta^{(m)\dagger}(g_m)\rangle \neq 0_R$ and $\Theta^{(m)\dagger}(g_m) \neq 0_U$ (`iterated_seesaw_nonzero_pullback`)!

---

## 20.3 LCF-Certified Cyclotomic Poisson Summation, Gauss Norms, and Seesaw Pairings (`by cas_theta`)

<!-- evidence:VOL1-CH20-CERTIFIED-THETA-AND-NC21B2 -->

Inside `Cat.SpectralSeq` (`src/stdlib/theta_stepanov_bridge.ts`), `ThetaAlg.ThetaSeesawCert` (`by cas_theta`) verifies in $\mathbb{Z}[\zeta_n]$ and $\mathbb{Z}[\zeta_p]$ inside `src/check.ts` (`0` let-redexes):
1. Subgroup duality `subStride * dualStride = n` and **exact cyclotomic Discrete Poisson Summation** $|H^\perp|\sum_{h \in H} f(h) = \sum_{\xi \in H^\perp} \widehat{f}(\xi) \in \mathbb{Z}[\zeta_n]$ modulo $\Phi_n(\zeta)$;
2. **Exact Quadratic Gauss Sum Norm** $G(\chi_p)\overline{G(\chi_p)} = p$ modulo $\Phi_p(\zeta)$ for odd primes $p$;
3. **Lagrange 4-Square Positive-Semidefiniteness** ($g_{00}, g_{11}, \det(G) = \sum_{j=0}^3 s_j^2 \ge 0$, $g_{01} = g_{10}$) of $2 \times 2$ Fock–Gram matrices; and
4. **Exact Rallis Seesaw Pairing Equality** $\langle K u, v\rangle = \langle u, K^{\mathsf{T}} v\rangle$!

| Theorem (`by cas_theta`) | `[p, n, d]` | Certified `[poissonScaleSum, \|G(\chi_p)\|^2, det(G), seesawVal]` |
| --- | :---: | :---: |
| `theta_f3_z4_poisson_gauss_seesaw` | `[3, 4, 2]` | **`[20, 3, 1, -11]`** |
| `theta_f5_z6_poisson_gauss_seesaw` | `[5, 6, 3]` | **`[21, 5, 12, -8]`** |
| `theta_f7_z7_poisson_gauss_seesaw` | `[7, 7, 7]` | **`[28, 7, 14, 16]`** |

```en
import HigherAlgebra.WeilRepresentationSeesaw

open HigherAlgebra

-- Inductive m-step Rallis seesaw folding (`ThetaPairLifts.ThirdPlaceSeries.TopPlug`)
-- plus live LCF `by cas_theta` certification on Z/6Z & F_5 (|G(chi_5)|^2 = 5, det(G) = 12):
theorem live_iterated_seesaw_adj
    (U R : Type)
    (pairU : U -> U -> R)
    (f0 : U)
    (steps : List (EndoSeesawStep1 U R pairU))
    (gm : U) :
    pairU (chainThetaFwd U R pairU steps f0) gm =
      pairU f0 (chainThetaAdj U R pairU steps gm) :=
  iterated_theta_seesaw_chain_adj U R pairU f0 steps gm

theorem live_theta_f5_z6 :
    ThetaAlg.ThetaSeesawCert
      [5, 6, 3]
      [thZ 2, thZm 1, thZ 4, thZ 5, thZm 3, thZ 1]
      [thZ 4, thZ 2, thZ 2, thZ 4]
      [thZ 1, thZ 2, thZm 2, thZ 3, thZ 2, thZ 1, thZm 1, thZ 4]
      [thZ 21, thZ 5, thZ 12, thZm 8] := by
  cas_theta
```

```en invalid
import HigherAlgebra.WeilRepresentationSeesaw

open HigherAlgebra

-- NC-21b guard: forging the quadratic Gauss norm |G(chi_3)|^2 = 4 != 3 is
-- deterministically rejected by `ThetaAlg.ThetaSeesawCert` inside `src/check.ts`!
theorem invalid_forged_gauss_norm_f3 :
    ThetaAlg.ThetaSeesawCert
      [3, 4, 2]
      [thZ 3, thZ 5, thZ 7, thZ 11]
      [thZ 5, thZ 3, thZ 3, thZ 2]
      [thZ 2, thZm 1, thZ 3, thZ 4, thZ 1, thZ 2, thZ 3, thZm 1]
      [thZ 20, thZ 4, thZ 1, thZm 11] := by
  cas_theta
```
