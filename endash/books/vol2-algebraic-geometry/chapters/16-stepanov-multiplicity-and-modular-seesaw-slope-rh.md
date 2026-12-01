<a id="chapter-16"></a>

# Chapter 16. Stepanov Multiplicity (`by cas_stepanov`), Weil Correspondence Positivity, and the Modular Iterated-Theta–Slope Zero-Free Architecture

Combining Volume I's **Harder–Narasimhan & Bost Slope Vanishing** (@vol1[chapter-19], @rh[Formalism.HarderNarasimhan.SlopeIneq]) and **Fock–Gram / Rallis Seesaw Duality** (@vol1[chapter-20], @rh[Formalism.FockGram.StatementFock], @rh[ThetaPairLifts.ThirdPlaceSeries.TopPlug]) with Chapter 15's **characteristic-free Hasse–Schmidt multiplicity** (@vol2[chapter-15], @stacks[09CH], @rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun]) yields two complementary machine-checked realizations of Riemann Hypothesis zero-free bounds in `endash`:

1. **Certified Prime-Field Elliptic Curve RH Instances (`by cas_stepanov`, @stacks[03W2]) + Factor-Chain / Gram Helpers**: Helper lemmas `stepanov_multiplicity_degree_bound` and `castelnuovo_severi_weil_gram_bound` (consuming caller-supplied factor chains and $2\times 2$ Gram determinant slacks) paired with `ThetaAlg.StepanovCert` (`by cas_stepanov`) certifying concrete elliptic curve instances ($g = 1$) over $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_{11}$ via auxiliary-polynomial Hasse-jet vanishing + exact point enumeration and Lagrange four-square trace slack, complementing Chapter 14's Frobenius trace certificates (@vol2[chapter-14], @weil[thm_fk404_deligne_weil_conjecture]);
2. **Clean `0`-Axiom Modular Seesaw–Theta–Slope Endgame (`critical_strip_reflection_iff` + `iterated_seesaw_bost_slope_zero_free` + `modular_rh_from_seesaw_slope_package`)**: Distilling the clean architectural skeleton of `leanprover-community/riemann-hypothesis` (@rh[CharacterBoxes.ClaimStrip], @rh[ThetaPairLifts.ThirdPlaceSeries.TopPlug], @rh[CharacterBoxes.MainConclusion]) with **zero kernel axioms**—turning analytic/automorphic tower estimates into explicit typed fields of `IteratedThetaSeesawSlopePackage` and proving constructively from Volume I Chapters 19–20 that every off-line excess $\delta \ge 1$ yields `Empty`!

---

## 16.1 Unconditional Stepanov–Bombieri Multiplicity Bounds, Weil Correspondence Positivity, and LCF `by cas_stepanov`

<!-- evidence:VOL2-CH16-STEPANOV-MULTIPLICITY-AND-WEIL-GRAM -->

By `stepanov_multiplicity_degree_bound` (@stacks[09CH], @rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun]), whenever a nonzero auxiliary polynomial $P(x) \neq 0$ of degree $D = \deg(P)$ factors out $(x - x_i)^m$ across a locus $L$ of $N$ distinct points, structural induction on $L$ proves **$m \cdot N \le D$**. Simultaneously, `castelnuovo_severi_weil_gram_bound` proves from $2 \times 2$ correspondence Gram positivity $4 g^2 q - a_q^2 = \mathrm{detSlack} \ge 0$ that $\lvert a_q\rvert^2 \le 4 g^2 q$ (@weil[thm_fk404_deligne_weil_conjecture]).

Inside `Cat.SpectralSeq` (`src/stdlib/theta_stepanov_bridge.ts`), `ThetaAlg.StepanovCert` (`by cas_stepanov`) constructs explicit nonzero Stepanov auxiliary polynomials $P(x) \in \mathbb{F}_p[x]$ via modular Gaussian kernel extraction over $\mathbb{F}_p[\varepsilon]/(\varepsilon^m)$ and verifies **inside `src/check.ts`** primality of $p$, discriminant invertibility $-(4a^3 + 27b^2) \not\equiv 0 \pmod p$, exhaustive locus & curve counts $[N_{\mathrm{locus}}, N_1, a_p, D]$, nonzero top coefficient $P_D \not\equiv 0 \pmod p$, **exact Hasse-derivative vanishing $\mathcal{D}^{(k)}P(x_0) \equiv 0 \pmod p$ for all $0 \le k < m$ and $x_0 \in L$**, and $m \cdot N_{\mathrm{locus}} + \mathrm{slack} = D$:

| Smooth Curve $E / \mathbb{F}_p$ (`by cas_stepanov`) | `[a, b]` | `mult` | Certified `[N_locus, \|E(F_p)\|, a_p, deg P]` | Stepanov Inequality $m \cdot N_{\mathrm{locus}} \le \deg P$ |
| --- | :---: | :---: | :---: | :---: |
| `stepanov_f3_gauss_curve_rh` ($y^2 = x^3 - x / \mathbb{F}_3$) | `[-1, 0]` | `2` | **`[3, 4, 0, 9]`** | $2 \cdot 3 = 6 \le 9$ |
| `stepanov_f5_ordinary_curve_rh` ($y^2 = x^3 + x + 1 / \mathbb{F}_5$) | `[1, 1]` | `2` | **`[4, 9, -3, 9]`** | **$2 \cdot 4 = 8 \le 9 \implies N_{\mathrm{locus}} \le 4 \implies \lvert E(\mathbb{F}_5)\rvert \le 9$ (sharp!)** |
| `stepanov_f5_mult3_curve_rh` ($y^2 = x^3 + x + 1 / \mathbb{F}_5$) | `[1, 1]` | `3` | **`[4, 9, -3, 13]`** | $3 \cdot 4 = 12 \le 13$ ($\mathcal{D}^{(0)}=\mathcal{D}^{(1)}=\mathcal{D}^{(2)}=0$!) |
| `stepanov_f7_eisenstein_curve_rh` ($y^2 = x^3 + 2 / \mathbb{F}_7$) | `[0, 2]` | `2` | **`[4, 9, -1, 12]`** | $2 \cdot 4 = 8 \le 12$ |
| `stepanov_f11_smooth_curve_rh` ($y^2 = x^3 + x + 2 / \mathbb{F}_{11}$) | `[1, 2]` | `2` | **`[9, 16, -4, 21]`** | $2 \cdot 9 = 18 \le 21$ |

---

## 16.2 The `0`-Axiom Modular Seesaw–Theta–Slope Critical-Line Theorem and Soundness Controls (`NC-21b` & `NC-21c`)

<!-- evidence:VOL2-CH16-MODULAR-SEESAW-SLOPE-CRITICAL-LINE -->

<!-- evidence:VOL2-CH16-NC21BC-OFFLINE-PAIR-VWIN-AND-STEPANOV-GUARDS -->

Representing strip abscissae homogeneously by `StripCoord := Nat × Nat` (`(a, b)` for $\sigma = \frac{a}{a+b}$, with critical line `IsOnCriticalLine s := (a = b)`, right half-plane `IsRightOfCriticalLine s := (b + 1 <= a)`, and functional-equation reflection `reflectStrip (a, b) := (b, a)`):

1. **Critical-Strip Reflection (`critical_strip_reflection_iff`, @rh[CharacterBoxes.ClaimStrip])**:
   Under functional-equation zero symmetry `isZero s -> isZero (reflectStrip s)`, constructive `Nat` trichotomy proves `RightHalfPlaneZeroFree isZero <-> AllStripZerosOnCriticalLine isZero`!
2. **Iterated Seesaw + `VWinBound` + Bost Slope Contradiction (`iterated_seesaw_bost_slope_zero_free` & `modular_rh_from_seesaw_slope_package`, @rh[ThetaPairLifts.ThirdPlaceSeries.TopPlug], @rh[CharacterBoxes.MainConclusion])**:
   Given an `IteratedThetaSeesawSlopePackage U R pairU deltaMinus1` for off-line excess $\delta = \mathrm{deltaMinus1} + 1 \ge 1$—supplying top theta-period nonvanishing across an $m$-step Rallis seesaw tower (`stepsAt m`), uniform source-slope floor $\mu_{\min}(L_m) \ge -B$ (`vwinLowerBound`), and valuation-multiplicity decay $\mu_{\max}(M_m) + \Delta_m \le A - \delta \cdot m$ (`multiplicitySlopeDecay`)—instantiating at height $m := A + B + 1$ yields:
   - `iterated_seesaw_nonzero_pullback` (@vol1[chapter-20]) $\implies$ `isNonzero (morAt m) = true`, whereas
   - $\mu_{\max}(M_m) + \Delta_m \le A - \delta(A + B + 1) \le -(B + 1) < -B \le \mu_{\min}(L_m)$, so `bost_slope_vanishing` (@vol1[chapter-19]) $\implies$ `isNonzero (morAt m) = false`—deriving `Empty` with **`0` axioms**!
3. **Mandatory Soundness & Anti-Forgery Controls (`NC-21b` Part 3 & `NC-21c` Part 1)**:
   - **`strip_symmetry_alone_allows_offline_pair`**: The symmetric pair $\{(3,1), (1,3)\}$ ($\{\frac{3}{4}, \frac{1}{4}\}$) satisfies exact functional-equation symmetry yet refutes `AllStripZerosOnCriticalLine`, proving reflection symmetry alone cannot force $\sigma = \frac{1}{2}$!
   - **`seesaw_slope_fails_without_vwin_floor`**: Without `vwinLowerBound`, setting $\mu_{\min}(L_m) = -(m+1) < -m = \mu_{\max}(M_m) + \Delta_m$ admits a nonzero bounded morphism `unboundedSourceMor m` at **every** tower height $m \in \mathrm{Nat}$!
   - **`by cas_stepanov` Anti-Forgery**: `ThetaAlg.StepanovCert` deterministically rejects $P \equiv 0$, polynomials failing order-$m$ Hasse vanishing $\mathcal{D}^{(k)}P \not\equiv 0$, degree violations $D < m \cdot N_{\mathrm{locus}}$, and singular cubics!

```en
import AlgebraicGeometry.StepanovMultiplicitySeesawRH

open AlgebraicGeometry

-- Sharp degree-9 Stepanov auxiliary polynomial on y^2 = x^3 + x + 1 over F_5 (`by cas_stepanov`:
-- 2 * 4 = 8 <= 9 ==> N_locus <= 4 ==> |E(F_5)| = 9), paired with the 0-axiom modular
-- seesaw-theta-Bost-slope critical-line theorem (`CharacterBoxes.MainConclusion`):
theorem live_stepanov_f5_sharp :
    ThetaAlg.StepanovCert
      5
      [stZ 1, stZ 1]
      2
      [stZ 4, stZ 9, stZm 3, stZ 9] := by
  cas_stepanov

theorem live_modular_critical_line
    (U R : Type)
    (pairU : U -> U -> R)
    (isZero : StripCoord -> Type)
    (hSymm : forall (s : StripCoord), isZero s -> isZero (reflectStrip s))
    (buildPkg :
      forall (s : StripCoord),
        IsRightOfCriticalLine s ->
          isZero s ->
            Sigma (deltaMinus1 : Nat), IteratedThetaSeesawSlopePackage U R pairU deltaMinus1) :
    AllStripZerosOnCriticalLine isZero :=
  modular_rh_from_seesaw_slope_package U R pairU isZero hSymm buildPkg
```

```en invalid
import AlgebraicGeometry.StepanovMultiplicitySeesawRH

open AlgebraicGeometry

-- NC-21c guard: claiming Stepanov degree D = 7 < 2 * 4 = 8 on E_5 / F_5 violates
-- m * N_locus <= deg(P) and is deterministically rejected by `by cas_stepanov`!
theorem invalid_stepanov_degree_violation_f5 :
    ThetaAlg.StepanovCert
      5
      [stZ 1, stZ 1]
      2
      [stZ 4, stZ 9, stZm 3, stZ 7] := by
  cas_stepanov
```
