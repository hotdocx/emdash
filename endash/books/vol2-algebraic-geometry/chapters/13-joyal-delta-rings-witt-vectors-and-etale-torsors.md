<a id="chapter-13"></a>

# Chapter 13. Joyal $\delta$-Rings, Truncated Witt Vectors $W_2(R)$, and Étale Kummer / Artin–Schreier Torsors

Chapter 10 demonstrated that algebraic de Rham cohomology acquires non-trivial Cartier classes in characteristic $p > 0$ (@vol2[chapter-10], @sga[7.II.1]), while @vol1[chapter-17] showed that periodic cyclic homology $HP_*(\mathbb{F}_2[x]/(x^2))$ fails Goodwillie nilpotent invariance unless characteristic $p$ is lifted to mixed characteristic! In crystalline and prismatic cohomology ([Grothendieck SGA 4½](#ref-sga), @sga[4.5.Cycle.2]; [Bhatt–Scholze 2022](#ref-bhatt-scholze); @stacks[01Z0]), characteristic-$p$ rings are lifted canonically via **Witt vectors $W(R)$** and **Joyal $p$-$\delta$-rings**, while abelian characteristic-$p$ vs. coprime-to-$p$ étale covers are governed by **Artin–Schreier** ($x^p - x$) and **Kummer** ($u^n$) exact sequences (@sga[4.5.Arcata.2] / @weil[lem_fk101_etale_iff_fibres_finite_separable] / @stacks[03PK]).

> **Alignment Box 13.1 — Nine-Source Synthesis: Prismatic $\delta$-Rings, Witt Lifting $W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$, & Étale Torsors (@stacks[01Z0], @sga[4.5.Cycle.2], @sga[4.5.Arcata.2] / @weil[lem_fk101_etale_iff_fibres_finite_separable] / @stacks[03PK]).**
>
> - **Ghost-Coordinate $1/p$ Division vs. Universal Integral Polynomials:**
>   Classically, Witt addition and $\delta(x) = \frac{\phi(x) - x^p}{p}$ are defined by solving ghost equations over $\mathbb{Z}[1/p]$ and proving integrality indirectly.
> - **Constructive Division-Free Realization in `endash` (`AlgebraicGeometry.WittDeltaEtale`, `0` axioms):**
>   1. **2-Typical Joyal $\delta$-Rings & Initial $\mathbb{Z}$-Structure (`DeltaRing2Typical1`, `deltaFrob_add`, `intDeltaRing2Typical`, `intDelta2_frob_eq_id`):**
>      Axiomatizes $\delta(x + y) = \delta(x) + \delta(y) - xy$ without $1/2$, proves $\phi(x) := x^2 + 2\delta(x)$ is additive over *every* commutative ring, and equips $\mathbb{Z}$ with $\delta_{\mathbb{Z}}(z) := -\binom{z}{2}$ satisfying $z^2 + 2\delta_{\mathbb{Z}}(z) = z$;
>   2. **Length-2 Witt Vectors & Characteristic Lifting (`witt2_ghost_add`, `witt2_ghost_mul`, `Witt2F2CommRing1`, `witt2F2_FV_eq_two_teich`):**
>      Proves the ghost map $w(a_0, a_1) = (a_0, a_0^2 + 2a_1)$ preserves addition and multiplication over *every* `CommRing1`, proves $[r] \cdot_W [s] = [rs]$ and $V(r + s) = V(r) +_W V(s)$, and constructs `Witt2F2CommRing1` proving **$W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$** (`1 +_W 1 = (0, 1) ≠ 0`, $4 \cdot 1 = 0$, $F(V(r)) = 2 \cdot_W [r]$);
>   3. **Étale Artin–Schreier & Kummer Torsor Kernels (`artinSchreier_ker_equiv_f2`, `kummerPow_mul`):**
>      Proves $\wp(x) = x^2 - x$ on $\mathbb{F}_4 = \mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$ is $\mathbb{F}_2$-linear with exact kernel $\ker(\wp) \simeq \mathbb{F}_2$ and proves $(u \cdot v)^n = u^n \cdot v^n$.
> - **Soundness Controls (`NC-20b` Part 3):**
>   `witt2F2_not_ringIso_f2_prod` refutes any additive/ring splitting $W_2(\mathbb{F}_2) \stackrel{?}{\cong} \mathbb{F}_2 \times \mathbb{F}_2$, and `witt2F2_teich_not_additive` proves $[1] +_W [1] = (0, 1) \neq [1 +_{\mathbb{F}_2} 1]$.

## 13.1 2-Typical Joyal $\delta$-Rings and the Canonical $\delta$-Structure on $\mathbb{Z}$

<!-- evidence:VOL2-CH13-JOYAL-DELTA-RINGS -->

In Bhatt–Scholze's prismatic formalism ([Bhatt–Scholze 2022](#ref-bhatt-scholze)), a **2-typical $\delta$-ring** `DeltaRing2Typical1 R` equips $R$ with a set-map $\delta : R \to R$ ("$p$-derivation") satisfying $\delta(0) = \delta(1) = 0$ and $\delta(x + y) = \delta(x) + \delta(y) - x y$ (@stacks[01Z0]). Defining `deltaFrob R D x := x^2 + 2 δ(x)`, expanding $(x + y)^2 + 2(\delta(x) + \delta(y) - xy)$ cancels $+2xy$ against $-2xy$ without any division by $2$ (`deltaFrob_add`), and setting $\delta_{\mathbb{Z}}(z) := -\binom{z}{2}$ (`intDeltaRing2Typical`) recovers $\phi_{\mathbb{Z}}(z) = z^2 - z(z - 1) = z$ (`intDelta2_frob_eq_id`).

## 13.2 Witt Vectors $W_2(R)$, Characteristic Lifting $W_2(\mathbb{F}_2) \cong \mathbb{Z}/4\mathbb{Z}$, and Artin–Schreier / Kummer Kernels

<!-- evidence:VOL2-CH13-WITT-VECTORS-AND-ETALE-TORSORS -->

<!-- evidence:VOL2-CH13-NC20B3-WITT-NONSPLITTING -->

Equipping $W_2(R) := R \times R$ with carry addition $(a_0, a_1) +_W (b_0, b_1) := (a_0 + b_0, a_1 + b_1 - a_0 b_0)$, negation $-(a_0, a_1) := (-a_0, -a_1 - a_0^2)$, and multiplication $(a_0, a_1) \cdot_W (b_0, b_1) := (a_0 b_0, a_0^2 b_1 + b_0^2 a_1 + 2 a_1 b_1)$ makes the **ghost map** $w(a_0, a_1) = (a_0, a_0^2 + 2a_1)$ an exact additive and multiplicative homomorphism (`witt2_ghost_add`, `witt2_ghost_mul`, @sga[4.5.Cycle.2] / @stacks[01Z0]). Over $\mathbb{F}_2$, the carry term $a_0 \cdot b_0 = a_0 \wedge b_0$ lifts characteristic $2$ to characteristic $4$ (`Witt2F2CommRing1`, `witt2F2_two_eq_V_one`, `witt2F2_four_eq_zero`), refuting $W_2(\mathbb{F}_2) \cong \mathbb{F}_2 \times \mathbb{F}_2$ (`witt2F2_not_ringIso_f2_prod`). Meanwhile, on $\mathbb{F}_4$, $\wp(x) = x^2 - x$ cuts out the étale $\mathbb{Z}/2\mathbb{Z}$-torsor kernel $\ker(\wp) \simeq \mathbb{F}_2$ (`artinSchreier_ker_equiv_f2`, @sga[4.5.Arcata.2] / @weil[lem_fk101_etale_iff_fibres_finite_separable] / @stacks[03PK]).

```en
import AlgebraicGeometry.WittDeltaEtale

open AlgebraicGeometry
open HigherAlgebra

-- Initial Z δ-ring Frobenius identity z^2 + 2 δ_Z(z) = z, W_2(R) ghost multiplicativity,
-- Artin-Schreier étale kernel Ker(x^2 - x : F_4 -> F_4) ≃ F_2, and NC-20b non-splitting:
theorem live_int_delta_frob (z : Int) :
    deltaFrob IntCommRing1 intDeltaRing2Typical z = z :=
  intDelta2_frob_eq_id z

def live_artin_schreier_ker :
    (Sigma (x : F4Carrier), artinSchreierF4 x = (false, false)) ≃ᵢ Bool :=
  artinSchreier_ker_equiv_f2

theorem live_witt2_teich_nonadditive
    (h : witt2F2Add (witt2Teich F2CommRing1 true) (witt2Teich F2CommRing1 true) =
      witt2Teich F2CommRing1 (crAdd F2CommRing1 true true)) :
    Empty :=
  witt2F2_teich_not_additive h
```

```en invalid
import AlgebraicGeometry.WittDeltaEtale

open AlgebraicGeometry

-- NC-20b guard: claiming 1 +_W 1 = 0 in W_2(F_2) (as if W_2(F_2) had characteristic 2)
-- fails closed because (1, 0) +_W (1, 0) = (0, 1) != (0, 0)!
theorem invalid_witt2_f2_char2 :
    witt2F2Add (true, false) (true, false) = (false, false) :=
  rfl
```
