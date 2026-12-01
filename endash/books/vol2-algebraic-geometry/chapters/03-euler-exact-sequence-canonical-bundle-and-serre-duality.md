<a id="chapter-3"></a>

# Chapter 3. The Euler Exact Sequence, Canonical Bundle $\omega_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$, Riemann–Roch, and Serre Duality

Relative Kähler differentials $\Omega^1_{X/S}$ ([Grothendieck–Dieudonné 1960–1967](#ref-ega),
@ega[IV.16.4], @ega[III.2.1]; [Hartshorne 1977](#ref-hartshorne), II §8 & III §7)
bridge Volume I's infinitesimal cotangent theory (@vol1[chapter-11], @ha[7.3.4.14])
with global projective cohomology. On $\mathbb{P}^1_R = U_0 \cup U_1$, differentiating
$u \cdot t = 1$ forces $du = -t^{-2}\,dt$: differential 1-forms glue with twist
$-2$, canonically identifying $\omega_{\mathbb{P}^1/R} := \Omega^1_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$,
assembling the **Euler short exact sequence**, and unlocking **Riemann–Roch** and
**algebraic Serre duality** via the Laurent $t^{-1}$-residue trace.

This chapter informalizes `AlgebraicGeometry.EulerCanonicalSerre` (`0` axioms).

> **Alignment Box 3.1 — Multi-Source Synthesis: Euler Sequence, Riemann–Roch, & Algebraic Serre Duality (@ega[IV.16.4], @ega[IV.16.5], @ega[III.2.1], @ega[III.2.2] / @stacks[01V4] / @stacks[0FMI] / @stacks[01XS] / @stacks[0B59] / @ha[7.3.4.14] / @kerodon[01CK]).**
>
> - **Classical Derived-Functor & Dualizing-Sheaf Approach ([Hartshorne 1977](#ref-hartshorne) III §7, [Stacks](#ref-stacks) `0B59`):**
>   Constructs $H^i(X, \mathcal{F})$ via injective resolutions in $\mathfrak{Mod}(X)$
>   (relying on enough injectives via Zorn's lemma) and characterizes $(\omega_X, \mathrm{tr})$
>   abstractly as representing $H^n(X, -)^\vee$ on coherent sheaves.
> - **Constructive Synthetic Realization in `endash` (`AlgebraicGeometry.EulerCanonicalSerre`, `0` axioms):**
>   1. **Leibniz Unit Inversion & Canonical Bundle (`derivation_unit_inv_law`, `canonical_bundle_eq_o_minus_2_in_pic`, `omega1_sections_equiv_o_minus_2`):**
>      Proves $d(u) = -u^2\,d(t)$ for every $A$-derivation (`Derivation1`) whenever
>      $t \cdot u = 1$, identifying $[\Omega^1_{\mathbb{P}^1/R}] = [\mathcal{O}(-2)]$
>      of degree $-2$ in $\mathrm{Pic}^{\mathrm{glued}}(\mathbb{P}^1_R)$;
>   2. **Glued Euler Short Exact Sequence (`euler_exact_ker_equiv_chart0`, `euler_exact_ker_equiv_chart1`, `euler_det_eq_canonical_in_pic`):**
>      Constructs $0 \to \Omega^1_{\mathbb{P}^1/R} \xrightarrow{\iota} \mathcal{O}(-1)^{\oplus 2} \xrightarrow{\varepsilon} \mathcal{O}_{\mathbb{P}^1} \to 0$,
>      proves $\varepsilon \circ \iota = 0$, $\ker(\varepsilon) \simeq \Omega^1$,
>      chart surjectivity, and $\Lambda^2(\mathcal{O}(-1)^{\oplus 2}) \simeq \omega_{\mathbb{P}^1/R}$;
>   3. **All-Integer Čech Cohomology, Riemann–Roch, & Serre Duality (`riemann_roch_p1`, `h1_o_minus_2_equiv_base`, `serre_duality_all_int_equiv_dual`):**
>      Computes $H^0(\mathcal{O}(n))$ and $H^1(\mathcal{O}(n))$ constructively for
>      all $n \in \mathbb{Z}$, proves $\chi(\mathbb{P}^1, \mathcal{O}(n)) = n + 1$,
>      proves the residue trace $\mathrm{res} : H^1(\mathcal{O}(-2)) \xrightarrow{\sim} R$
>      vanishes on coboundaries, and establishes the explicit $R$-linear equivalence
>      $H^1(\mathbb{P}^1_R, \mathcal{O}(m)) \simeq \mathrm{Hom}_R(H^0(\mathbb{P}^1_R, \mathcal{O}(-m-2)), R)$!
> - **Global Non-Splitting & Holomorphic Differential Guards (`NC-18b` Part 2):**
>   Even though the Euler sequence splits locally on $U_0$ (`euler_eval_chart0_local_section`)
>   and on $U_1$ (`euler_eval_chart1_local_section`), it **never** splits globally on
>   $\mathbb{P}^1_R$ (`euler_sequence_not_globally_split`), and $\Gamma(\mathbb{P}^1_R, \omega_{\mathbb{P}^1/R}) = 0$
>   (`omega1_no_nonzero_global_section`)!

## 3.1 Leibniz Unit Inversion and the Canonical Bundle $\omega_{\mathbb{P}^1/R} \simeq \mathcal{O}(-2)$

<!-- evidence:VOL2-CH3-KAEHLER-GLUE-CANONICAL-BUNDLE -->

Applying any $A$-derivation $d : B \to M$ (`Derivation1`, @vol1[chapter-11]) to
$t \cdot u = 1_B$ gives $t \cdot d(u) + u \cdot d(t) = d(1_B) = 0$, whence
multiplying by $u = t^{-1}$ proves `derivation_unit_inv_law` (@ega[IV.16.4] /
@stacks[01V4]):

$$
d(t^{-1}) \;=\; -t^{-2}\,d(t).
$$

Consequently, 1-forms $f_0(t)\,dt$ on $U_0$ and $f_1(u)\,du$ on $U_1$ glue via
$-t^{-2} f_1(t^{-1}) = f_0(t)$ (`Omega1P1Sections`), proving
$[\omega_{\mathbb{P}^1/R}] = [\mathcal{O}(-2)]$ (`canonical_bundle_eq_o_minus_2_in_pic`)
and $\Gamma(U, \Omega^1_{\mathbb{P}^1/R}) \simeq \Gamma(U, \mathcal{O}(-2))$
(`omega1_sections_equiv_o_minus_2`).

## 3.2 The Euler Short Exact Sequence and Exterior Determinant

<!-- evidence:VOL2-CH3-EULER-EXACT-SEQUENCE-AND-DET -->

In homogeneous coordinates $x_0, x_1$, the Koszul evaluation map
$\varepsilon(s_0, s_1) = x_0 s_0 + x_1 s_1$ and differential inclusion
$\iota(\eta) = (-x_1 \eta, x_0 \eta)$ assemble into the **Euler short exact
sequence** (@ega[IV.16.5] / @stacks[0FMI]):

$$
0 \;\longrightarrow\; \Omega^1_{\mathbb{P}^1/R} \;\xrightarrow{\;\iota\;}\; \mathcal{O}(-1) \oplus \mathcal{O}(-1) \;\xrightarrow{\;\varepsilon\;}\; \mathcal{O}_{\mathbb{P}^1} \;\longrightarrow\; 0.
$$

Exactness ($\varepsilon \circ \iota = 0$ and $\ker(\varepsilon) \simeq \Omega^1_{\mathbb{P}^1/R}$)
is certified on both affine charts (`euler_exact_ker_equiv_chart0`,
`euler_exact_ker_equiv_chart1`), glues globally (`eulerGlobalIncl`, `eulerGlobalEval`),
and identifies the exterior determinant $\Lambda^2(\mathcal{O}(-1)^{\oplus 2}) \simeq \mathcal{O}(-1) \otimes \mathcal{O}(-1) \simeq \omega_{\mathbb{P}^1/R}$
(`euler_det_eq_canonical_in_pic`).

## 3.3 All-Integer Čech Cohomology, Riemann–Roch, and Algebraic Serre Duality

<!-- evidence:VOL2-CH3-RIEMANN-ROCH-RESIDUE-SERRE-DUALITY -->

Decomposing overlap Laurent polynomials on $U_{01}$ into chart coboundaries
$f_0(t) - t^n f_1(t^{-1})$ and principal Laurent tails proves constructive
free-module equivalences for every integer twist $n \in \mathbb{Z}$ (@ega[III.2.1] /
@stacks[01XS] / @vol0[chapter-24]):

| Twist Regime | $H^0(\mathbb{P}^1_R, \mathcal{O}(n))$ | $H^1(\mathbb{P}^1_R, \mathcal{O}(n))$ | Euler Characteristic $\chi(\mathcal{O}(n))$ |
| --- | --- | --- | --- |
| $n \ge 0$ (`Int.ofNat d`) | $R^{d+1}$ (`h0_nonneg_equiv_freePow`) | $0$ (`cechH1_nonneg_contractible`) | $d + 1 = n + 1$ |
| $n = -1$ (`Int.negSucc 0`) | $0$ (`twisting_neg_global_sections_contractible`) | $0$ (`cechH1_o_minus_1_contractible`) | $0 = (-1) + 1$ |
| $n = -d - 2 \le -2$ | $0$ (`twisting_neg_global_sections_contractible`) | $R^{d+1}$ (`cechH1_neg_ge2_equiv_freePow`) | $-(d + 1) = n + 1$ |

In particular $g(\mathbb{P}^1) = h^1(\mathcal{O}_{\mathbb{P}^1}) = 0$ (`genus_p1_eq_zero`)
and **Riemann–Roch** $\chi(\mathbb{P}^1, \mathcal{O}(n)) = \deg(\mathcal{O}(n)) + 1 - g = n + 1$
holds for all $n \in \mathbb{Z}$ (`riemann_roch_p1`). Extracting the $t^{-1}$-coefficient
defines the coboundary-invariant **Čech residue trace**
$\mathrm{res} : H^1(\mathbb{P}^1_R, \mathcal{O}(-2)) \xrightarrow{\sim} R$
(`residue_vanishes_on_coboundaries`, `h1_o_minus_2_equiv_base`), and cup-multiplying
followed by $\mathrm{res}$ yields **non-degenerate Serre duality**
(`serrePairingP1`, `serre_duality_all_int_equiv_dual`, @ega[III.2.2] / @stacks[0B59]):

$$
H^1(\mathbb{P}^1_R, \mathcal{O}(m)) \;\simeq\; \mathrm{Hom}_R\!\bigl(H^0(\mathbb{P}^1_R, \mathcal{O}(-m - 2)),\; R\bigr).
$$

## 3.4 `NC-18b` (Part 2) Soundness Controls and Live `.en` Verification

<!-- evidence:VOL2-CH3-NC18B2-EULER-NONSPLIT-AND-OMEGA-H0 -->

Because $H^0(\mathcal{O}(-1)^{\oplus 2}) = 0$ while $H^0(\mathcal{O}_{\mathbb{P}^1}) \simeq R$,
any global section $\sigma : \mathcal{O}_{\mathbb{P}^1} \to \mathcal{O}(-1)^{\oplus 2}$
would force $1_R = \varepsilon(\sigma(1_R)) = \varepsilon(0) = 0_R$, refuting
global splitting on every non-trivial base (`euler_sequence_not_globally_split`).

```en
import AlgebraicGeometry.EulerCanonicalSerre

open AlgebraicGeometry

-- Live NbE verification of Riemann–Roch χ(O(3)) = 4, χ(O(-1)) = 0, χ(O(-4)) = -3,
-- and Serre dual twist -2 - 2 = -4:
theorem ch3_rr_o3 : eulerCharP1 (Int.ofNat 3) = Int.ofNat 4 := rfl
theorem ch3_rr_om1 : eulerCharP1 (Int.negSucc 0) = Int.ofNat 0 := rfl
theorem ch3_rr_om4 : eulerCharP1 (Int.negSucc 3) = Int.negSucc 2 := rfl
theorem ch3_serre_dual_o2 : serreDualTwist (Int.ofNat 2) = Int.negSucc 3 := rfl
```

```en
open AlgebraicGeometry

-- Live NbE verification of the Cech t^{-1}-residue trace and diagonal Serre duality pairing:
theorem ch3_residue_t_inv :
    cechResidueMap F2SetCommRing1 ((h1_o_minus_2_equiv_base F2SetCommRing1).snd.fst true) = true :=
  rfl

def ch3_sX1 : TwistingP1Sections F2SetCommRing1 (Int.ofNat 1) :=
  (h0_nonneg_equiv_freePow F2SetCommRing1 1).snd.fst (false, (true, ()))

def ch3_etaTInv2 : CechH1P1 F2SetCommRing1 (Int.negSucc 2) :=
  (cechH1_neg_ge2_equiv_freePow F2SetCommRing1 1).snd.fst (false, (true, ()))

theorem ch3_serre_pairing_diag :
    serrePairingP1 F2SetCommRing1 (Int.ofNat 1) ch3_sX1 ch3_etaTInv2 = true :=
  rfl
```

```en invalid
import AlgebraicGeometry.EulerCanonicalSerre

open AlgebraicGeometry

-- NC-18b (Part 2): Claiming genus-1 Euler characteristic χ(P^1, O(0)) = 0 fails!
theorem bogus_genus1_rr_on_p1 : eulerCharP1 (Int.ofNat 0) = Int.ofNat 0 := rfl
```
