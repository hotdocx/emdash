<a id="chapter-10"></a>

# Chapter 10. Algebraic de Rham Cohomology, the Characteristic-$p$ Cartier Isomorphism, and Connes–HKR `by cas_derham`

Grothendieck's 1966 letter to Atiyah and Katz's *SGA 7* exposé ([Grothendieck SGA 7](#ref-sga), @sga[7.II.1]; @ega[IV.16.6] / @stacks[0FKL]) revealed that the purely algebraic **de Rham complex $(\Omega^\bullet_{X/S}, d_{\mathrm{dR}})$** computes singular Betti cohomology over $\mathbb{C}$, detects logarithmic algebraic residues such as $[\frac{dt}{t}] \in H^1_{\mathrm{dR}}(\mathbb{G}_m)$ in characteristic $0$, and—far from collapsing in characteristic $p > 0$—satisfies the **Cartier isomorphism** $C^{-1} : \Omega^i_{X^{(p)}/S} \xrightarrow{\sim} \mathcal{H}^i(\Omega^\bullet_{X/S})$! Simultaneously, Connes and Hochschild–Kostant–Rosenberg ([Loday 1998](#ref-loday); @vol1[chapter-9], @vol1[chapter-12], @ha[5.3.3.2] / @kerodon[01CE]) identify $(\Omega^\bullet_{B/A}, 0, d_{\mathrm{dR}})$ with the $(b, B)$-mixed cyclic Hochschild complex $(C_\bullet(B/A), b, B)$.

In this chapter (`src/cas/derham_hkr.ts`, `src/stdlib/derham_bridge.ts`, and `AlgebraicGeometry.AlgebraicDeRhamHKR`, `0` axioms, `0 LOC` TCB delta), we formalize alternating exterior 2-forms, prove $d_{\mathrm{dR}}^2 = 0$ and Kähler Leibniz descent in *all* characteristics, prove Connes–HKR $(b, B)$-intertwining, and introduce **`by cas_derham`** (`DeRhamAlg.DeRhamCert`)—certifying $\mathbb{A}^2_{\mathbb{Q}}$ Poincaré vanishing, punctured $\mathbb{G}_{m,\mathbb{Q}}$ residue survival, **characteristic-2 Cartier survival on $\mathbb{F}_2[x]$**, and **singular cusp $y^2 = x^3$ Kähler jumps** inside `src/check.ts`!

> **Alignment Box 10.1 — Eight-Source Synthesis: Algebraic de Rham, Cartier Survival, & Connes–HKR (@sga[7.II.1] / @ega[IV.16.6] / @stacks[0FKL], @stacks[09PF] / @ha[5.3.3.2], @ha[5.3.3.1] / @kerodon[01CE] / @mathlib[RingTheory.HochschildHomology.Basic]).**
>
> - **Analytic Poincaré Lemma vs. Characteristic-$p$ Breakdown:**
>   Over $\mathbb{Q}$, integrating $x^n\,dx = d(x^{n+1}/(n+1))$ kills positive polynomial de Rham cohomology, whereas in characteristic $p$ dividing by $p$ is impossible ($d(x^p) = p x^{p-1}\,dx = 0$) and $t^{-1}\,dt$ has no algebraic antiderivative in $k[t, t^{-1}]$.
> - **Synthetic + LCF-Certified Realization in `endash` (`AlgebraicGeometry.AlgebraicDeRhamHKR` + `DeRhamAlg.DeRhamCert`, `0` axioms):**
>   1. **Characteristic-Free Exterior Differential (`AlternatingWedge1`, `wedge_antisymm_of_alt`, `deRham_d_sq_zero`, `deRham_kahler_leibniz_descent`):**
>      Derives $u \wedge v = -(v \wedge u)$ from the strong alternating axiom $w \wedge w = 0$ (valid in characteristic $2$, without dividing by $2$!), proves $d^1(d^0(b)) = d(1) \wedge db = 0$, and proves $d^1$ respects the Leibniz relation $d(g_1 g_2) = g_1\,dg_2 + g_2\,dg_1$;
>   2. **Connes' Cyclic $(b, B)$-Mixed Complex & HKR Bridge (`MixedComplex2Term1`, `deRham_mixedComplex`, `hkr_intertwines_connesB0_d0`, `hkr_proj_vanishes_on_b2`):**
>      Constructs Connes' operator $B_0(b) = 1 \otimes b$, proves $\epsilon_{\mathrm{HKR}}(B_0(b)) = d_{\mathrm{dR}}(b)$, and proves $\epsilon_{\mathrm{HKR}} \circ b_2 = 0$ so $\epsilon_{\mathrm{HKR}}$ descends from $HH_1(B/A) \to \Omega^1_{B/A}$;
>   3. **Unified Characteristic-$0$ & Characteristic-$p$ LCF Verifier (`DeRhamAlg.DeRhamCert`, `by cas_derham`):**
>      Verifies $d^1 \circ d^0 = 0$, trial-division primality `_drIsPrimeNat p` when `charMod = p >= 2`, unimodular $\mathbb{Z}$-SNF (`charMod = 0`) or $\mathrm{GL}(\mathbb{F}_p)$ Gauss–Jordan (`charMod = p`) rank diagonalizations $U_k d_k V_k = \mathrm{diag}(s_0, \dots, s_{r_k-1}, 0)$, and Betti equations $h_0 + r_0 = n_0$, $h_1 + r_0 + r_1 = n_1$, $h_2 + r_1 = n_2$ inside `src/check.ts`!
> - **Anti-Forgery Soundness Controls (`NC-19c` Part 1):**
>   `declareTheorem` and `by cas_derham` deterministically reject non-cochains ($d^1 d^0 \neq 0$), forged exactness $H^1_{\mathrm{dR}}(\mathbb{G}_{m,\mathbb{Q}}) = 0$ of $\frac{dt}{t}$, forged char-2 Poincaré vanishing $H^1_{\mathrm{dR}}(\mathbb{F}_2[x]_{<4}) = 0$, and composite non-field moduli (`charMod = 4`).

## 10.1 Exterior 2-Forms, $d_{\mathrm{dR}}^2 = 0$, and the Connes–HKR $(b, B)$-Bridge

<!-- evidence:VOL2-CH10-EXTERIOR-DERHAM-AND-CONNES-HKR -->

An **alternating $B$-bilinear wedge pairing** `AlternatingWedge1 B M W` equips $M \times M \to W$ with `wedgeSelfZero : ∀ m, m ∧ m = 0` (@ega[IV.16.6]). Expanding $(u + v) \wedge (u + v) = 0$ yields $u \wedge v + v \wedge u = 0$, i.e. $u \wedge v = -(v \wedge u)$ in *every* characteristic (`wedge_antisymm_of_alt`, including char $2$!). Setting $d^1(f\,dg) := df \wedge dg$ (`deRhamD1Gen`) gives $d^1(1\,db) = d(1) \wedge db = 0$ (`deRham_d_sq_zero`) and $d(f g_1) \wedge dg_2 + d(f g_2) \wedge dg_1 = df \wedge d(g_1 g_2)$ (`deRham_kahler_leibniz_descent`, cancelling the middle term $f(dg_1 \wedge dg_2 + dg_2 \wedge dg_1) = 0$).

Equipping $(B, \Omega^1_{B/A}, \Omega^2_{B/A})$ with horizontal $b = 0$ and vertical $B = d_{\mathrm{dR}}$ inhabits `MixedComplex2Term1` (`deRham_mixedComplex`, @ha[5.3.3.2] / @kerodon[01CE]), while the HKR map $\epsilon_{\mathrm{HKR}}(b_0 \otimes b_1) := b_0\,db_1$ (`hkrProj1`) satisfies $\epsilon_{\mathrm{HKR}}(B_0(b)) = db$ (`hkr_intertwines_connesB0_d0`) and annihilates Hochschild 2-boundaries $\epsilon_{\mathrm{HKR}}(b_2(x_0, x_1, x_2)) = 0$ (`hkr_proj_vanishes_on_b2`).

## 10.2 Certified Algebraic de Rham Cohomology Across $\mathbb{A}^2_{\mathbb{Q}}$, $\mathbb{G}_{m,\mathbb{Q}}$, Cartier $\mathbb{F}_2[x]$, and Singular Cusps

<!-- evidence:VOL2-CH10-CERTIFIED-POINCARE-AND-GM-RESIDUE -->

<!-- evidence:VOL2-CH10-CERTIFIED-CARTIER-AND-CUSP-JUMP -->

<!-- evidence:VOL2-CH10-NC19C1-DERHAM-ANTIFORGERY -->

Across `DeRhamAlg.DeRhamCert charMod n0 n1 n2 d0 d1 betti` (`by cas_derham`), the trusted kernel certifies four geometric regimes (@sga[7.II.1] / @stacks[0FKL]):

| Geometric Target | Field (`charMod`) | Truncated $\Omega^\bullet$ Dimensions | Kernel-Certified $H^*_{\mathrm{dR}}$ (`betti`) | Mathematical Phenomenon |
| --- | :---: | :---: | :---: | --- |
| Affine plane $\mathbb{A}^2_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[x, y]_{\le 2}$ | $\mathbb{Q}$ (`0`) | $6 \xrightarrow{d^0} 6 \xrightarrow{d^1} 1$ | **`[1, 0, 0]`** (`affine_plane_a2_q_derham_poincare`) | Algebraic Poincaré Lemma ($H^1 = H^2 = 0$) |
| Punctured line $\mathbb{G}_{m,\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[t, t^{-1}]_{-2..2}$ | $\mathbb{Q}$ (`0`) | $5 \xrightarrow{d^0} 5 \to 0$ | **`[1, 1, 0]`** (`punctured_gm_q_derham_residue_h1`) | Algebraic residue class $[\frac{dt}{t}] \neq 0$ (`im(d^0)` misses $t^{-1}dt$!) |
| Frobenius line $\mathbb{A}^1_{\mathbb{F}_2} = \mathrm{Spec}\,\mathbb{F}_2[x]_{<4}$ | $\mathbb{F}_2$ (`2`) | $4 \xrightarrow{d^0} 3 \to 0$ | **`[2, 1, 0]`** (`char2_cartier_f2x_derham_survival`) | **Cartier Isomorphism**: $\ker d^0 = \langle 1, x^2\rangle$, $H^1 = \mathbb{F}_2 \cdot [x\,dx] \neq 0$! |
| Singular cusp $\mathrm{Spec}\,k[x, y]/(y^2 - x^3)$ | $\mathbb{Q}$ (`0`) & $\mathbb{F}_2$ (`2`) | wt $5$: $1 \to 2 \to 0$; wt $6$: $1 \to 1 \to 0$ | **`[0, 1, 0]`** & **`[1, 1, 0]`** (`singular_cusp_kahler_jump_q`) | Singular Kähler torsion $[y\,dx - x\,dy] \neq 0$ vs. smooth Veronese conics |

```en
import AlgebraicGeometry.AlgebraicDeRhamHKR

open AlgebraicGeometry

-- Live LCF `by cas_derham` certification of punctured G_{m,Q} residue H^1 = 1
-- and characteristic-2 Cartier survival H^*_{dR}(F_2[x]_{<4}) = [2, 1, 0] (Stacks 0FKL / SGA 7):
theorem live_gm_residue_derham :
    DeRhamAlg.DeRhamCert
      0 5 5 0
      [[drZm2, drZ0, drZ0, drZ0, drZ0],
       [drZ0, drZm1, drZ0, drZ0, drZ0],
       [drZ0, drZ0, drZ0, drZ0, drZ0],
       [drZ0, drZ0, drZ0, drZ1, drZ0],
       [drZ0, drZ0, drZ0, drZ0, drZ2]]
      []
      [1, 1, 0] := by
  cas_derham

theorem live_char2_cartier_survival :
    DeRhamAlg.DeRhamCert
      2 4 3 0
      [[drZ0, drZ1, drZ0, drZ0],
       [drZ0, drZ0, drZ2, drZ0],
       [drZ0, drZ0, drZ0, drZ3]]
      []
      [2, 1, 0] := by
  cas_derham
```

```en invalid
import AlgebraicGeometry.AlgebraicDeRhamHKR

open AlgebraicGeometry

-- NC-19c guard: claiming Poincaré vanishing [1, 0, 0] on F_2[x]_{<4} in characteristic 2
-- is deterministically rejected because d(x^2) = 2x dx ≡ 0 (mod 2) leaves [x dx] != 0!
theorem invalid_char2_poincare_vanishing :
    DeRhamAlg.DeRhamCert
      2 4 3 0
      [[drZ0, drZ1, drZ0, drZ0],
       [drZ0, drZ0, drZ2, drZ0],
       [drZ0, drZ0, drZ0, drZ3]]
      []
      [1, 0, 0] := by
  cas_derham
```
