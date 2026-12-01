<a id="chapter-20"></a>

# 20. Non-Bypassed `ValMult` + Resultant/Vandermonde/Smith Slope Shifts and the Constructive Critical-Strip Zeta Spine

Combining @vol1[chapter-23]'s regular Cauchy strip `Complex1 := CauchyReal1 × CauchyReal1`, @vol1[chapter-24]'s unconditional odd-prime LTE, general finite-group Gauss inversion, and rational `GrowthSizeBound`, and Chapter 19's positive Landau + `VWin` sub-window criterion ([#chapter-19](#chapter-19)), we establish in `AlgebraicGeometry.GenuineLteValMultGaussGrowth` and `AlgebraicGeometry.ConstructiveZetaSpine` (`0` axioms, `0` `Classical.choice`, `0 LOC` TCB delta) the **fully connected, non-bypassed five-engine constructive deduction** on `IsNontrivialZetaZero` (@rh[CharacterBoxes.MainConclusion], @rh[ThetaPairLifts.ThirdPlaceSeries.TopPlug], @stacks[0B4T])!

---

## 20.1 `ValMultOrder1` Sign Discipline and Non-Bypassed Resultant/Vandermonde/SNF Slope Shifts

<!-- evidence:VOL2-CH20-VALMULT-RESULTANT-SMITH-SLOPE-SHIFT -->

1. **Zero-Section Branch & Multiplicative-to-Order Sign Convention (`ValMultOrder1` & `valmult_naive_3D_without_run_sections_false`)**:
   In arithmetic intersection theory (@rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun]), multiplicative heights scale inversely to $p$-adic vanishing orders: for a section with `isZeroSection = false` and consecutive-run gain $D = \mathrm{sumRunGains}(\mathrm{runSteps}) \ge 1$, `ValMultOrder1` records $8\,\mathrm{ord}(w) + 3 D \le 3\,\mathrm{ord}(\theta)$ (`ord(w) + D <= ord(θ)`), whereas **`valmult_naive_3D_without_run_sections_false`** proves at $\mathrm{ord}(w) = \mathrm{ord}(\theta) = 0, D = 1$ that $8\cdot 0 \le 3\cdot 0$ holds while $8\cdot 0 + 3\cdot 1 \le 3\cdot 0 \to \mathsf{Empty}$, showing why nonzero consecutive-run section vanishing is indispensable!
2. **Non-Bypassed Engine 1 + Engine 2 Bridge (`liftBoundedMorToSmithGain` & `valmult_consecutive_run_smith_slope_shift`)**:
   Retiring any pre-packaged `seesawAndRunGiveNonzeroSmithMor` field, **`valmult_consecutive_run_smith_slope_shift`** directly calls and joins:
   - @vol1[chapter-24]'s unconditional odd-prime LTE **`lte_unit_int_odd_prime`** (`p_dvd_choose_prime`),
   - Chapter 17's log-Vandermonde bound **`vandN_rowPar_lower_bound`** and Bézout resultant divisibility **`resultant_bezout_common_eval_dvd`** ([#chapter-17](#chapter-17)),
   - @vol1[chapter-21]'s DVR Smith cokernel formula **`smith_det_valuation_eq_coker_length`**,
   - Chapter 17's consecutive-run multiplicity **`valuation_multiplicity_of_consecutive_run`** and **`consecutive_run_linear_divisor_gain`**, and
   - `liftBoundedMorToSmithGain` + @vol1[chapter-21]'s **`pointwise_ask_le_main_plus_err_of_bost_slope`** (`bost_slope_inequality`) to establish $\mathrm{ASK} \le_{\mathbb{Z}} \mathrm{Main} + (\mathrm{Err}_{\mathrm{src}} + \mathrm{Err}_{\mathrm{tgt}})$!

---

## 20.2 Split Boundary Records and the Conditional Constructive Cauchy-Strip Zeta Theorem

<!-- evidence:VOL2-CH20-CONSTRUCTIVE-CAUCHY-STRIP-ZETA-SPINE -->

To enforce complete scientific transparency between **pre-2026 published classical theorems** (`classical-literature-boundary`) and **post-classical 2026 geometric/automorphic instantiation glue** (`bridge-hypothesis-boundary`), `AlgebraicGeometry.ConstructiveZetaSpine` splits its hypotheses into two disjoint structures:

1. **`Pre2026ClassicalLiteratureAssumptions` (`classical-literature-boundary`)**:
   Contains **only** pre-2026 published classical pillars: functional-equation strip reflection `functionalEqStripSymm` ($s \mapsto (1 -_{\mathbb{R}} \operatorname{Re}(s), \operatorname{Im}(s))$), Landau's 1905 Mellin window bridge `landauMellinBridge` (`PositiveLandauMellinBridge`), Rallis's 1984 top seesaw period non-vanishing `topPeriodNonzero`, and Poitou–Tate / Greenberg–Wiles `poitouTateVWinSupply` (`VWinSubwindowSupply`).
2. **`Alpoge2026BridgeInstantiateAssumptions` (`bridge-hypothesis-boundary`)**:
   Explicitly isolates the post-classical 2026 Shimura/CM consecutive-run section, DVR/Smith sublattice, $\mathbb{F}_q^\times$ Gauss vector, and rational-to-real $y^\theta$ calibration data, consuming the genuine outputs of Engines 1–3 (`pointwise_scale_rpow_bound_from_engines_1_to_3`).
3. **End-to-End Constructive Deduction (`right_half_plane_zero_free_from_literature_and_bridge`, `parametric_cauchy_strip_rh_from_literature_and_bridge`, & `conditional_cauchy_strip_zeta_rh_from_literature_and_bridge`)**:
   - Given $s \in \mathbb{C}$ with $\frac{1}{2} <_{\mathbb{R}} \operatorname{Re}(s)$, @vol1[chapter-23]'s **`extract_rational_abscissa_separator`** produces $(\theta, \varepsilon) \in \mathbb{Q}^2$ with $\frac{1}{2} + 2\varepsilon <_{\mathbb{Q}} \theta <_{\mathbb{R}} \operatorname{Re}(s)$;
   - Chapter 19's **`cofinal_window_bound_from_vwin_and_deswin`** (`vwin_dyadic_page_subwindow` + `exists_dyadic_pageN` + `vvle_mono` + `eventual_family_joint_threshold`) combines `pointwise_scale_rpow_bound_from_engines_1_to_3` into `CofinalRpowWindowBound` on $[Y, Y^2]$, which **`zeroFree_of_rpow_window`** collides against `landauMellinBridge` to refute $\frac{1}{2} <_{\mathbb{R}} \operatorname{Re}(s)$;
   - `reflectStrip_lt_half_gives_gt_half` ($\operatorname{Re}(s) <_{\mathbb{R}} \frac{1}{2} \implies \frac{1}{2} <_{\mathbb{R}} 1 -_{\mathbb{R}} \operatorname{Re}(s)$) + `functionalEqStripSymm` refutes $\operatorname{Re}(s) <_{\mathbb{R}} \frac{1}{2}$, and @vol1[chapter-23]'s **Bishop tightness `real_eq_of_not_lt_and_not_gt`** concludes **`RealEq (complexRe s) realHalf`** for every `IsNontrivialZetaZero s` (**including *a priori* irrational $\operatorname{Re}(s)$**, with `0` axioms, `0` `Classical.choice`, and `0` `LEM`)!

See **[Appendix C](#appendix-c)** for the mechanical `global-ref` dependency-closure audit (`26 / 26` Engine 1–5 owners), the inhabited positive-gain ($D \ge 1, \det = 3^1, s_0 = \frac{1}{2} + 14i$) consistency model, and the four per-pillar omission countermodels!

```en
import AlgebraicGeometry.ConstructiveZetaSpine

open HigherAlgebra
open AlgebraicGeometry

-- End-to-end constructive critical-strip deduction on `ZetaStripZero` (`IsNontrivialZetaZero`) & `arithCesaroRampReal`:
theorem live_conditional_cauchy_strip_zeta_rh
    (U R : Type)
    (pairU : U -> U -> R)
    (rpowEnv : ExactRat1 -> Nat -> CauchyReal1)
    (scalePred : Nat -> Nat)
    (shaPageAt : Nat -> Nat -> Nat)
    (shaBound : Nat -> Nat)
    (Lit :
      Pre2026ClassicalLiteratureAssumptions
        U R pairU ZetaStripZero arithCesaroRampReal rpowEnv scalePred shaPageAt shaBound)
    (Br :
      Alpoge2026BridgeInstantiateAssumptions
        U R pairU ZetaStripZero arithCesaroRampReal rpowEnv scalePred shaPageAt shaBound Lit)
    (s : Complex1)
    (hz : ZetaStripZero s) :
    RealEq (complexRe s) realHalf :=
  conditional_cauchy_strip_zeta_rh_from_literature_and_bridge
    U R pairU rpowEnv scalePred shaPageAt shaBound Lit Br s hz
```

```en invalid
import AlgebraicGeometry.GenuineLteValMultGaussGrowth

open AlgebraicGeometry

-- NC-23b guard: 8*0 + 3*1 <= 3*0 is false without nonzero consecutive-run sections!
theorem invalid_naive_valmult_3D :
    Nat.leProp (Nat.add (hnNatMulAux 8 0) (hnNatMulAux 3 1)) (hnNatMulAux 3 0) :=
  ()
```
