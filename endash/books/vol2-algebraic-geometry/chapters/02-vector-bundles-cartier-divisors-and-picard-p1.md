<a id="chapter-2"></a>

# Chapter 2. Vector Bundles, Principal Torsors, Cartier Divisors, and $\mathrm{Pic}(\mathbb{P}^1) \simeq \mathbb{Z}$

Line bundles and rank-$r$ vector bundles sit at the crossroads of commutative
algebra, group theory, and projective geometry ([Grothendieck–Dieudonné 1960–1967](#ref-ega),
@ega[I.9.4], @ega[II.2.5], @ega[II.4.2], @ega[IV.21.1]; [Hartshorne 1977](#ref-hartshorne),
II §§5–6). On an affine base $\mathrm{Spec}(R)$, rank-$r$ vector bundles coincide
with Volume I's monoidally dualizable / finitely generated projective $R$-modules
(@vol1[chapter-10], @ha[7.2.2.7]) and carry principal $\mathrm{GL}_r$-frame
torsors (@vol0[chapter-33], @symmetry[7.4]); on the projective line
$\mathbb{P}^1_R = U_0 \cup U_1$, non-trivial Laurent transition monomials $t^n$
create the Serre twisting sheaves $\mathcal{O}(n)$ and the complete Picard group
$\mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R) \cong (\mathbb{Z}, +)$.

This chapter informalizes `AlgebraicGeometry.LineBundlesPicard` (`0` axioms).

> **Alignment Box 2.1 — Multi-Source Synthesis: Locally Free Sheaves, Cartier Divisors, & $\mathrm{Pic}(\mathbb{P}^1)$ (@ega[I.9.4], @ega[II.2.5], @ega[II.4.2], @ega[IV.21.1] / @stacks[0B8N] / @stacks[049A] / @stacks[01WR] / @stacks[01X0] / @stacks[0BXJ] / @symmetry[7.4] / @ha[7.2.2.7]).**
>
> - **Classical Weil–Cartier & Sheaf-Cohomological Approach ([Hartshorne 1977](#ref-hartshorne) II §6, [Stacks](#ref-stacks) `01X0` & `0BXJ`):**
>   Identifies $\mathrm{Pic}(\mathbb{P}^1_k) \cong \mathrm{Cl}(\mathbb{P}^1_k) \cong \mathbb{Z}$
>   via discrete valuation rings at closed points of height 1 (requiring Noetherian
>   normality and prime factorizations) or via $H^1(\mathbb{P}^1_k, \mathcal{O}^*) = k[t, t^{-1}]^* / k^*$.
> - **Constructive Synthetic Realization in `endash` (`AlgebraicGeometry.LineBundlesPicard`, `0` axioms):**
>   1. **Vector Bundles, Dualizability, & $\mathrm{GL}_r$-Frame Torsors (`affineVB_to_fgProjective`, `fgProjective_to_affineVB`, `glrFrame_isPrincipalTorsor`):**
>      Constructs $\mathbb{G}_m(R) = R^\times$ (`unitsGrp1`) and $\mathrm{GL}_r(R) = \mathrm{Aut}_R(R^r)$
>      (`GLrGrp1`), bridges affine vector bundles directly to dualizable / f.g.
>      projective modules, and proves that frames form a principal $\mathrm{GL}_r(R)$-torsor;
>   2. **Effective Cartier Divisors (`IsRegularElem`, `EffectiveCartierPair`, `addEffectiveCartier_congr`):**
>      Formalizes regular non-zerodivisor sections ($s \cdot x = 0 \implies x = 0$)
>      and proves monoidal divisor addition invariant under unit scaling;
>   3. **Twisting Sheaves $\mathcal{O}(n)$ & $\mathrm{deg} : \mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R) \xrightarrow{\sim} (\mathbb{Z}, +)$ (`twist_tensor_add`, `o1_global_sections_equiv`, `pic_glued_p1_iso_int`):**
>      Proves $\mathcal{O}(n) \otimes \mathcal{O}(m) \simeq \mathcal{O}(n+m)$,
>      $\mathcal{O}(n)^\vee \simeq \mathcal{O}(-n)$, $\Gamma(\mathbb{P}^1_R, \mathcal{O}(1)) \simeq R^2$,
>      and the constructive group isomorphism `pic_glued_p1_iso_int` on Laurent
>      transition cocycles modulo $R^\times \times R^\times$ chart coboundaries!
> - **Negative-Twist & Non-Triviality Guards (`NC-18b` Part 1):**
>   Proves $\Gamma(\mathbb{P}^1_R, \mathcal{O}(-1 - k)) \simeq \mathrm{Unit}$
>   (`o_minus_1_no_nonzero_global_section`), proves $[\mathcal{O}(1)] \neq [\mathcal{O}(0)]$
>   in $\mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R)$ (`o1_ne_o0_in_pic`) and
>   $\Gamma(\mathbb{P}^1_{\mathbb{F}_2}, \mathcal{O}(1)) \not\simeq \Gamma(\mathbb{P}^1_{\mathbb{F}_2}, \mathcal{O}(0))$
>   (`4 ≠ 2` by Pigeonhole, `o1_global_sections_not_equiv_o0_f2`), and refutes
>   $s = 0$ as an effective Cartier divisor (`zero_fails_effective_cartier_regular`)!

## 2.1 Vector Bundles, Dualizable Modules, and Principal $\mathrm{GL}_r$-Torsors

<!-- evidence:VOL2-CH2-VECTOR-BUNDLES-GLR-TORSORS -->

For any commutative ring $R$, the multiplicative units $\mathbb{G}_m(R) = R^\times$
(`unitsGrp1`) and the linear automorphism group $\mathrm{GL}_R(M) = \mathrm{Aut}_R(M)$
(`rmodAutGrp1`, specializing to $\mathrm{GL}_r(R) := \mathrm{Aut}_R(R^r)$, `GLrGrp1`)
inhabit Volume 0's group structure `Grp1` (@vol0[chapter-33], @vol1[chapter-13]).
Combining coordinate retracts with Volume I's dualizability equivalence
(@vol1[chapter-10], @ha[7.2.2.7], @ega[I.9.4], @stacks[0B8N]) yields
`affineVB_to_fgProjective` and `fgProjective_to_affineVB`, while right composition
of $\mathrm{GL}_r(R)$ on basis frames satisfies `IsPrincipalTorsor1`
(`glrFrame_isPrincipalTorsor`, @ega[I.9.5], @stacks[049A], @symmetry[7.4]).

## 2.2 Regular Sections and Effective Cartier Divisors

<!-- evidence:VOL2-CH2-EFFECTIVE-CARTIER-DIVISORS -->

An element $s \in R$ is **regular** (`IsRegularElem R s`, @ega[IV.21.1] /
@stacks[01WR] / @mathlib[RingTheory.NonZeroDivisors]) when multiplication by $s$
has trivial kernel ($s \cdot x = 0 \implies x = 0$). Units are regular
(`unit_isRegularElem`), regular elements are closed under multiplication
(`mul_isRegularElem`), and `EffectiveCartierPair` forms a commutative monoid under
`addEffectiveCartier` respecting unit equivalence (`addEffectiveCartier_congr`).

## 2.3 Serre Twisting Sheaves $\mathcal{O}(n)$ and $\mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R) \cong (\mathbb{Z}, +)$

<!-- evidence:VOL2-CH2-TWISTING-SHEAVES-AND-PIC-ISO-Z -->

On $\mathbb{P}^1_R = U_0 \cup U_1$ ($u = t^{-1}$), the twisting sheaf $\mathcal{O}(n)$
(`TwistingP1Sections R n`, @ega[II.2.5] / @stacks[01X0]) glues $f_0 \in R[t]$ and
$f_1 \in R[u]$ via the Laurent overlap identity $f_1(t^{-1}) = t^{-n} f_0(t)$,
satisfying tensor additivity $\mathcal{O}(n) \otimes \mathcal{O}(m) \simeq \mathcal{O}(n + m)$
(`twist_tensor_add`), dual inversion $\mathcal{O}(n)^\vee \simeq \mathcal{O}(-n)$
(`twist_dual_left_inv`), $\Gamma(\mathbb{P}^1_R, \mathcal{O}(0)) \simeq R$
(`o0_global_sections_equiv`), and $\Gamma(\mathbb{P}^1_R, \mathcal{O}(1)) \simeq R^2$
spanned by homogeneous coordinates $x_0, x_1$ (`o1_global_sections_equiv`).

Quotienting Laurent monomial transition cocycles $u \cdot t^n \in R^\times \times \mathbb{Z}$
by chart gauge transformations $(u_0, u_1) \in R^\times \times R^\times$ defines
`PicGluedP1 R` (`picGluedP1Grp`), and the degree homomorphism $\mathrm{deg}([u \cdot t^n]) = n$
proves the group isomorphism (`pic_glued_p1_iso_int`, @ega[II.4.2] / @stacks[0BXJ]):

$$
\mathrm{deg} \;:\; \mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R) \;\xrightarrow{\;\sim\;}\; (\mathbb{Z}, +).
$$

## 2.4 `NC-18b` (Part 1) Soundness Controls and Live `.en` Verification

<!-- evidence:VOL2-CH2-NC18B1-NEG-TWIST-AND-O1-NONTRIVIAL -->

For $n = -(k + 1) < 0$, comparing non-negative exponents in $t$ against negative
exponents in $t^{-1}$ forces both chart polynomials to vanish identically
(`twisting_neg_global_sections_contractible`, `o_minus_1_no_nonzero_global_section`),
separating $\mathcal{O}(-1)$, $\mathcal{O}(0)$, and $\mathcal{O}(1)$ both in
`PicGluedP1` (`o1_ne_o0_in_pic`) and on global sections (`o1_global_sections_not_equiv_o0_f2`).

```en
import AlgebraicGeometry.LineBundlesPicard

open AlgebraicGeometry

-- Live NbE evaluation of Picard tensor degree deg(O(2) ⊗ O(-5)) = -3 and O(1) basis x_0, x_1:
theorem ch2_pic_deg_tensor :
    picDeg F2SetCommRing1
      (picTensor F2SetCommRing1
        (picClassO F2SetCommRing1 (Int.ofNat 2))
        (picClassO F2SetCommRing1 (Int.negSucc 4))) = Int.negSucc 2 :=
  rfl

theorem ch2_o1_x1_chart1_const :
    ((o1_global_sections_equiv F2SetCommRing1).snd.fst (false, true)).fst.snd 0 = true :=
  rfl

theorem ch2_o1_x0_chart1_linear :
    ((o1_global_sections_equiv F2SetCommRing1).snd.fst (true, false)).fst.snd 1 = true :=
  rfl
```

```en
open AlgebraicGeometry

-- Group isomorphism Pic^{glued}(P^1_R) ≅ (Z, +) and NC-18b non-triviality [O(1)] ≠ [O(0)]:
def ch2_pic_iso_z := pic_glued_p1_iso_int F2SetCommRing1
def ch2_o1_ne_o0 := o1_ne_o0_in_pic F2SetCommRing1
def ch2_zero_not_cartier := zero_fails_effective_cartier_regular
```

```en invalid
import AlgebraicGeometry.LineBundlesPicard

open AlgebraicGeometry

-- NC-18b (Part 1): Claiming [O(1)] = [O(0)] in Pic^{glued}(P^1_{F_2}) is rejected!
theorem bogus_o1_eq_o0 :
    picClassO F2SetCommRing1 (Int.ofNat 1) = picClassO F2SetCommRing1 (Int.ofNat 0) :=
  rfl
```
