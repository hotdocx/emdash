<a id="appendix-c"></a>
<a id="appendix-rh-spine"></a>

# Appendix C. Four-Status Audit Ledger, Split Pre-1993 / Pre-2026 Classical vs. 2026 Bridge Boundaries, Sign-Only Deligne Bound, De-Seamed Dirichlet GRH Spine, and Anti-Goodhart Extraction & Ablation Gates

Across Volume I (@vol1[chapter-19]–@vol1[chapter-28]) and Volume II Chapters [14](#chapter-14)–[26](#chapter-26), `endash` develops a machine-checked, choice-free (`0` kernel axioms, `0` `Classical.choice`, `0` `LEM`, `17,430` LOC Glued-NbE TCB) constructive library covering **Hasse–Weil–Stepanov–Deligne finite-field arithmetic geometry** ([Hasse 1936](#ref-hasse-1936); [Weil 1949](#ref-weil-1949); [Stepanov 1969](#ref-stepanov-1969); [Deligne 1974/1980](#ref-deligne-weil); [Katz 1993](#ref-katz-1993); [Sign-Only Deligne Preprint 2026](#ref-deligne-sign-only-2026); @stacks[03W2]; @stacks[03W4]; @stacks[03W5]), the **five-engine arithmetic-geometric architecture** of `leanprover-community/riemann-hypothesis` ([Bost 1996](#ref-bost-slopes); [Rallis 1984](#ref-rallis-seesaw); [Landau 1905](#ref-landau-1905); [Alpöge 2026](#ref-alpoge-rh)), and the **de-seamed constructive Behrend sparsity, `ColengthDvd`, `RootLemma`, `Heights`, `PrimeSums`, dispersion/Wolsey, `LongForms`, and `OneSidedBound` spine** of **Dirichlet GRH** ([Sernau 2026](#ref-sernau-grh), `New.grh` / `DirichletLNonvanishingRightOfHalf` in `Statements.lean`—explicitly scoped to Dirichlet characters and abelian extensions of $\mathbb{Q}$, never unrestricted non-abelian Dedekind zeta functions).

To uphold strict mathematical truth-in-advertising—eliminating any conflation between **certified finite instances**, **universally quantified algebra/analytic theorems**, **pre-2026 published classical literature**, and **post-classical 2026 intermediate bridge hypotheses**—this appendix records the complete **Four-Status Scientific Ledger** (`books/catalogs/rh-spine-map.json`, format `endash-rh-spine-map-v2`), the **mechanical transitive `global-ref` dependency-closure, constant-motive `DISCARDED_PROOF_ARGUMENT`, `THEOREM_DATA_PROJECTION`, semantic ablation, & exact `snap.env.globals` symbol-hygiene gates** (`comparator.ts`, `proof_graph.ts`, `book_compiler.ts`), and the **inhabited positive-gain ($D \ge 1$) & de-seamed `SernauDirichletGRHBridge1` consistency witnesses** (`AlgebraicGeometry.ConstructiveZetaSpine`, `NC-23c`–`NC-25c`).

---

## C.1 Four-Status Scientific Audit Ledger & Exact Quantifier Scope

<!-- evidence:VOL2-APPC-FIVE-ENGINE-DERIVED-RH-REDUCTION -->

<!-- evidence:VOL2-APPC-TOY-LITERATURE-MODEL-NONVACUITY -->

<!-- evidence:VOL2-APPC-POSITIVE-GAIN-AND-FOUR-OMISSIONS -->

While **Volume II as a whole** comprises `35` source sections and `90` `checked` evidence claims (of which Appendix C itself contributes `1` source section and `3` `checked` claims), every entry (`39 / 39`) in `books/catalogs/rh-spine-map.json` (`endash-rh-spine-map-v2`) is machine-audited by `endash book check` into **four disjoint status categories**:

| Catalog Status (`rh-spine-map.json` v2) | Exact Mathematical Meaning & Mandatory Audit Fields | Verified `endash` Representatives (`printAxioms === []`) |
| --- | --- | --- |
| **`proved-0-axioms-universal`** (`28` items) | Universally quantified `0`-axiom, choice-free theorems over general rings, fields, DVRs, lattices, finite groups, or `CauchyReal1` / `Complex1` | Forward-Taylor `complexRatExpTaylor` & **`not_isNontrivialZetaZero_three_quarters`** (@vol1[chapter-23]); centered `primeRemainderReal`, Mertens `sum_vonMangoldt_div_le`, generalized **`eventually_primeRemainder_le_rpow`**, `imprimitive_euler_nonvanishing_right_of_imag_axis`, `c1_chowla_selberg_sign_relation`, & `LFunction_ne_zero_of_primeRemainder_le` (@vol1[chapter-25], @vol1[chapter-27]); `log_product_formula`, `covolume_add_index_nonneg`, & **`star_inequality`** (@vol1[chapter-26]); `totalRemainder_eq_primeRemainder_diff`, **`oneSidedPrimeData_of_star_and_gaussFiltration`**, `enough_forms_of_hs_dispersion`, & `long_forms_height_closure` (@vol1[chapter-27]); **`exists_spherical_behrend_three_term_free`** & **`dvr_colength_le_val_of_smith`** (@vol1[chapter-28]); Sernau `stepanov_count` & **`mem_gaussFiltration_sub_defect_div_three`** ([#chapter-22](#chapter-22)); **`sharp_genus1_hasse_trace_sq_le_four_q`** ($t^2 \le 4q$, [#chapter-24](#chapter-24)); sign-only Deligne **`endomorphism_power_sum_eigenvalue_bound`**, **`bilinear_character_kernel_unitary`**, **`tridiagonal_path_character_sum_sq_bound`**, **`gysin_weak_lefschetz_remainder_trace_positivity`**, & **`deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`** ([#chapter-25](#chapter-25)); de-seamed **`sernau_dirichlet_grh_spine_from_literature_and_star_bridge`** & **`sernau_bridge_toy_model_inhabited`** ([#chapter-23](#chapter-23), [#chapter-26](#chapter-26)) |
| **`proved-0-axioms-certified-instances`** (`5` items) | Unconditional `0`-axiom LCF certificates for specified finite curves, integer matrices, polynomials, or cyclotomic vectors (requires non-empty `certifiedScope`) | `WeilAlg.WeilTraceCert` (`by cas_lefschetz`) for specified genus-1 elliptic curves at $p \in \{2,3,5,7\}$ ([#chapter-14](#chapter-14), @stacks[03W2]); `ThetaAlg.StepanovCert` (`by cas_stepanov`) for specified cubics at $p \in \{3,5,7,11\}$ ([#chapter-16](#chapter-16)); `SmithAlg.SmithDvrCert` (including `positive_gain_smith_p3_det_cert`), `ResultantLteCert`, & `GaussGrowthCert` |
| **`classical-literature-boundary`** (`3` items) | Genuinely **pre-2026 published classical theorems only**, represented as typed record fields (requires pre-2026 `literatureCitation`, `interfaceRecordOwner`, & `recordFields`; `\b2026\b` rejected!) | **`Pre1993EtaleAndWeakLefschetzAssumptions`** ([#chapter-25](#chapter-25)): pre-1993 Noether normalization (`Stacks 00OY`), Artin vanishing, Künneth, Gysin with $(-1)$ Tate twist, Grothendieck–Lefschetz, & Poincaré duality (`SGA 4`, `SGA 4½`), and Deligne–Katz generic bilinear weak Lefschetz ([Katz 1993](#ref-katz-1993) App. A.3–A.5); plus `Pre2026ClassicalLiteratureAssumptions` ([#chapter-20](#chapter-20)) and `ClassicalAutomorphicAndAnalyticLiterature` (`RH-LIT-01`) |
| **`bridge-hypothesis-boundary`** (`3` items) | **Post-classical 2026 intermediate instantiation/bridge glue** not yet constructed inside `endash` (requires `bridgeJustification`, `upstreamLeanRef`, `interfaceRecordOwner`, & `recordFields`) | De-seamed **`SernauDirichletGRHBridge1`** ([#chapter-26](#chapter-26): `orbitMem`, `starDataAt`, `scaleCalibAt`, `mainScaleCalib`, `pntUpperCutoffQ0`, `pntUpperCutoffOne`, `combineScaleCoeffs`, `rpowExpMono`—with **zero** `oneSidedDataFromStarAndFiltration` and **zero** `transportPrimeClassBound`!) for **Dirichlet GRH**; `Alpoge2026BridgeInstantiateAssumptions` ([#chapter-20](#chapter-20)); & `ClassicalAutomorphicAndAnalyticLiterature` bridge slots |

> **Comparison with Upstream Repositories & Exact Scope Summary**:
> 1. **Upstream Classical Lean 4 Status (`riemann-hypothesis` & `lsernau/grh-lean`)**: Upstream `leanprover-community/riemann-hypothesis/src/Main.lean` and `lsernau/grh-lean` (`New.grh` / `DirichletLNonvanishingRightOfHalf` in `Statements.lean`, pinned at commit `72fead102f663d5c7a407964a13dc0cf9d977207`) prove Mathlib's `RiemannHypothesis` and **Dirichlet GRH** (hence abelian extensions of $\mathbb{Q}$ via Kronecker–Weber, never unrestricted non-abelian Dedekind zeta functions) in classical Lean 4 using `propext`, `Classical.choice`, and `Quot.sound`. Because classical RH and Dirichlet GRH were open prior to November 2026, packaging unported 2026 Shimura/CM/Hecke instantiation inputs in `Alpoge2026BridgeInstantiateAssumptions` or `SernauDirichletGRHBridge1` does **not** establish unconditional RH or Dirichlet GRH inside `endash`; all unported 2026 bridge hypotheses remain strictly classified under `bridge-hypothesis-boundary`, disjoint from `classical-literature-boundary`.
> 2. **Finite-Field Curve & Arbitrary-Dimension Weil Bounds (`Chapters 21, 24, & 25`)**: Chapter 24 ([#chapter-24](#chapter-24)) proves universal `CommRing1` Weierstrass–Kummer coprimality and derives by $\mathbb{Z}$-induction from the `Nat` parallelogram law on `NonsingularOddFqEllipticKummer1` the **sharp genus-1 Hasse bound `sharp_genus1_hasse_trace_sq_le_four_q`** ($t^2 \le 4q$). Chapter 25 ([#chapter-25](#chapter-25)) proves from scratch (`0` axioms) the sign-only endomorphism pole bound `endomorphism_power_sum_eigenvalue_bound`, all-characteristic tridiagonal Parseval bound `tridiagonal_path_character_sum_sq_bound` (including $\operatorname{char} E = 2$), Gysin $(-1)$-twist cancellation `gysin_weak_lefschetz_remainder_trace_positivity`, and **`deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`** ($\lvert\alpha\rvert \le q^{(w+i)/2}$ and smooth-proper $\lvert\alpha\rvert = q^{(w+i)/2}$) modulo **only** pre-1993 `Pre1993EtaleAndWeakLefschetzAssumptions` (`classical-literature-boundary`).
> 3. **De-Seamed Sernau Dirichlet GRH Spine & OCaml Extraction Hygiene (`Vol. I Ch. 25–28` & `Vol. II Ch. 22–23, 26`)**: Wave 18 eliminates `transportPrimeClassBound` (Seam #1), `oneSidedDataFromStarAndFiltration` (Seam #2), and constant-motive `Eq.rec` shims / computational `Pkg` theorem locks (Seam #3), proves `exists_spherical_behrend_three_term_free`, `dvr_colength_le_val_of_smith`, `totalRemainder_eq_primeRemainder_diff`, `oneSidedPrimeData_of_star_and_gaussFiltration`, `enough_forms_of_hs_dispersion`, and `long_forms_height_closure`, and inhabits `SernauDirichletGRHBridge1` constructively in `sernau_bridge_toy_model_inhabited` (`0` `DISCARDED_PROOF_ARGUMENT`, `0` `THEOREM_DATA_PROJECTION`).

---

## C.2 Connected Constructive Spines & Mechanical Anti-Goodhart Closure (`NC-23c`–`NC-25c`)

`computeTransitiveDeclClosure`, `auditDiscardedProofArguments` (including constant-motive `eq-j` rejection), and `auditTheoremDataProjections` (`src/verify/proof_graph.ts`), `auditRequiredDependencyClosure` and `runSemanticAblationCheck` (`src/module/comparator.ts`), and exact inline-symbol verification (`src/book/book_compiler.ts`) mechanically enforce:

1. **26/26 Five-Engine Closure (`conditional_cauchy_strip_zeta_rh_from_literature_and_bridge`)**: Every Engine 1–5 declaration lies inside the transitive Core `global-ref` closure;
2. **De-Seamed Sernau Dirichlet GRH Closure (`sernau_dirichlet_grh_spine_from_literature_and_star_bridge`)**: Transitively consumes `dvd_two_mul_succ_and_not_dvd_succ_of_cong`, `dvd_two_mul_succ_and_not_dvd_succ`, `mem_gaussFiltration_sub_defect_div_three`, `stepanov_count`, `star_inequality`, `integral_forms_long`, `log_product_formula`, `oneSidedPrimeData_of_star_and_gaussFiltration`, `eventually_primeRemainder_le_rpow`, and `LFunction_ne_zero_of_primeRemainder_le`, with **`0` `DISCARDED_PROOF_ARGUMENT`** and **`0` `THEOREM_DATA_PROJECTION`** violations!

---

## C.3 Anti-Vacuity Consistency Models & Per-Pillar Omissions (`NC-23c`–`NC-25c`)

| Verification Theorem (`AlgebraicGeometry.ConstructiveZetaSpine`) | Mathematical Role in `NC-23c`–`NC-25c` | Kernel-Checked Witness |
| --- | --- | --- |
| **`positive_gain_consistency_model_inhabited`** | Simultaneous `0`-axiom consistency of `Pre2026ClassicalLiteratureAssumptions` + `Alpoge2026BridgeInstantiateAssumptions` with **positive run gain $D = 1 \ge 1$**, Smith $\det = 3^1$, odd-prime LTE at $p = 3$, & $\mathbb{F}_5^\times$ Gauss vector | `D = sumRunGains [1] = 1 >= 1`, `SmithDvrCert` $\det([[1,0],[0,3]]) = 3^1$, `modelCriticalZero14i` ($s_0 = \frac{1}{2} + 14i$) |
| **`sernau_bridge_toy_model_inhabited`** | Universal `0`-axiom, zero-discarded-binder inhabitation of the **de-seamed** `SernauDirichletGRHBridge1` record over $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{F}_2$ + derived `OneSidedPrimeData1` | `u6ToySernauBridge kMult` (`0` `transportPrimeClassBound`, `0` `oneSidedDataFromStarAndFiltration`) + `oneSidedPrimeData_of_star_and_gaussFiltration` |
| **`sernau_centered_remainder_consistency_witness`** | Concrete non-toy witness uniting repaired forward-Taylor $\eta(s)$ nonvanishing at $\frac{3}{4} + 0i$, sharp $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{F}_2$ `stepanov_count`, and sharp genus-1 Hasse $t^2 \le 4q$ on $E_2/\mathbb{F}_3$ | `not_isNontrivialZetaZero_three_quarters`, `stepanov_count_sharp_boundary_z4_to_f2`, & `sharp_genus1_hasse_trace_sq_le_four_q ordinaryF3SharpCurveWitness` |
| **`omit_functional_eq_allows_quarter_zero`** | Omitting **only** `functionalEqStripSymm` admits an off-line strip zero | `quarterComplexZero` ($s = \frac{1}{4} + 0i$) with `RealEq realQuarter realHalf -> Empty` |
| **`omit_landau_allows_three_quarters_zero`** | Omitting **only** `PositiveLandauMellinBridge` admits a reflection-symmetric off-line pair | `threeQuartersComplexZero` ($s = \frac{3}{4} + 0i$) with `RealEq realThreeQuarters realHalf -> Empty` |
| **`omit_siegel_weil_allows_three_quarters_zero`** | Omitting **only** Siegel–Weil `topPeriodNonzero` admits an off-line zero | `threeQuartersComplexZero` ($s = \frac{3}{4} + 0i$) with `RealEq realThreeQuarters realHalf -> Empty` |
| **`omit_vwin_sha_bound_allows_three_quarters_zero`** | Omitting **only** Poitou–Tate `VWinSubwindowSupply` admits an off-line zero | `threeQuartersComplexZero` ($s = \frac{3}{4} + 0i$) with `RealEq realThreeQuarters realHalf -> Empty` |

---

## C.4 Complete Four-Status `@rh[...]` Concordance Summary (`rh-spine-map.json` v2)

| Spine ID Family | `@rh[...]` / `@stacks[...]` Coordinate | Section & Audited v2 Status | Primary Verified Owners / Boundary Record |
| --- | --- | --- | --- |
| `RH-CURVE-01..05` | @rh[ThetaPairLifts.ThirdPlaceSeries.ValuationMultiplicityOfConsecutiveRun], @stacks[09CH], @stacks[03W2], @stacks[03W4], @stacks[03W5] | [#chapter-14](#chapter-14)–[#chapter-16](#chapter-16), [#chapter-21](#chapter-21), [#chapter-24](#chapter-24), [#chapter-25](#chapter-25) (`proved-0-axioms-universal` & `-certified-instances`) | `Jet2Ring1`, `universal_odd_char_weierstrass_stepanov_bound`, `sharp_genus1_hasse_trace_sq_le_four_q`, `endomorphism_power_sum_eigenvalue_bound`, `tridiagonal_path_character_sum_sq_bound`, `gysin_weak_lefschetz_remainder_trace_positivity`, `deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz`, `WeilTraceCert`, `StepanovCert` |
| `RH-ENG1-01..03B` | @rh[Formalism.HarderNarasimhan.SlopeIneq], @rh[Formalism.SmithDeterminants.StatementDVR], @stacks[00L0] | @vol1[chapter-19], @vol1[chapter-21] (`proved-0-axioms-universal` & `-certified-instances`) | `bost_slope_vanishing`, `smith_det_valuation_eq_coker_length`, `pointwise_ask_le_main_plus_err_of_bost_slope`, `SmithAlg.SmithDvrCert` |
| `RH-ENG2-01..07` | @rh[Formalism.ResultantValuation.WindowValuation], @rh[UpperBound.ElementaryDivisors.RootLemma], @rh[New.exists_three_term_free], @rh[New.ColengthDvd.relLength_le] | @vol1[chapter-20], @vol1[chapter-24], @vol1[chapter-28], [#chapter-17](#chapter-17), [#chapter-20](#chapter-20), [#chapter-22](#chapter-22) (`proved-0-axioms-universal` & `-certified-instances`) | `lte_unit_int_odd_prime`, `valmult_consecutive_run_smith_slope_shift`, `stepanov_count`, `mem_gaussFiltration_sub_defect_div_three`, `exists_spherical_behrend_three_term_free`, `sparse_bPlaces_of_lte_order`, `dvr_colength_le_val_of_smith`, `ResultantLteCert` |
| `RH-ENG3-01A..05` | @rh[Formalism.ThetaLiftIndependence.Statement], @rh[Reduction.MainInequality], @rh[Reduction.PrimeSums], @rh[Determinant.Twist.EnoughForms], @rh[Determinant.Twist.LongForms] | @vol1[chapter-22], @vol1[chapter-24], @vol1[chapter-26], @vol1[chapter-27] (`proved-0-axioms-universal` & `-certified-instances`) | `gaussOp_dual_comp_general_finite_group`, `log_product_formula`, `star_inequality`, `totalRemainder_eq_primeRemainder_diff`, `oneSidedPrimeData_of_star_and_gaussFiltration`, `enough_forms_of_hs_dispersion`, `long_forms_height_closure`, `GaussGrowthCert` |
| `RH-ENG4-01..02` | @rh[CharacterBoxes.ExistsPageN], @rh[CharacterBoxes.DesWin], @rh[ThetaPairLifts.ThirdPlaceSeries.TopShape] | [#chapter-18](#chapter-18), [#chapter-19](#chapter-19) (`proved-0-axioms-universal`) | `exists_dyadic_pageN`, `vvle_mono`, `vwin_dyadic_page_subwindow`, `cofinal_window_bound_from_vwin_and_deswin` |
| `RH-ENG5-01..07` | @rh[CharacterBoxes.ZeroFreeAllOfTopG], @rh[Reduction.OneSidedBound], @rh[New.zeros_on_line], @rh[Main.DirichletGRHSpine] | @vol1[chapter-23], @vol1[chapter-25], @vol1[chapter-27], [#chapter-19](#chapter-19), [#chapter-20](#chapter-20), [#chapter-23](#chapter-23), [#chapter-26](#chapter-26), [#appendix-c](#appendix-c) (`proved-0-axioms-universal`) | `not_isNontrivialZetaZero_three_quarters`, `sum_vonMangoldt_div_le`, `dvd_two_mul_succ_and_not_dvd_succ_of_cong`, `eventually_primeRemainder_le_rpow`, `imprimitive_euler_nonvanishing_right_of_imag_axis`, `c1_chowla_selberg_sign_relation`, `LFunction_ne_zero_of_primeRemainder_le`, `sernau_dirichlet_grh_spine_from_literature_and_star_bridge`, `sernau_bridge_toy_model_inhabited` |
| `RH-LIT-01..03` | @rh[ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin], @stacks[00OY] | [#chapter-20](#chapter-20), [#chapter-25](#chapter-25), [#appendix-c](#appendix-c) (**`classical-literature-boundary`**) | `Pre1993EtaleAndWeakLefschetzAssumptions` (`SGA 4`, `SGA 4½`, `Stacks 00OY`, Katz 1993 App. A.3–A.5), `Pre2026ClassicalLiteratureAssumptions`, & Wave 15 `ClassicalAutomorphicAndAnalyticLiterature` |
| `RH-BRIDGE-01..03` | @rh[ThetaPairLifts.ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin], @rh[Main.DirichletGRHSpine] | [#chapter-20](#chapter-20), [#chapter-26](#chapter-26), [#appendix-c](#appendix-c) (**`bridge-hypothesis-boundary`**) | `Alpoge2026BridgeInstantiateAssumptions`, de-seamed `SernauDirichletGRHBridge1` (`orbitMem`, `starDataAt`, `scaleCalibAt`, `mainScaleCalib`, `pntUpperCutoffQ0`, `pntUpperCutoffOne`, `combineScaleCoeffs`, `rpowExpMono`), & Wave 15 `ClassicalAutomorphicAndAnalyticLiterature` |

```en
import AlgebraicGeometry.ConstructiveZetaSpine

open HigherAlgebra
open AlgebraicGeometry

-- Simultaneous positive-gain (D >= 1, Smith det = 3^1, s_0 = 1/2 + 14i) consistency witness
-- alongside repaired-eta / Stepanov / sharp-Hasse witness (`0` kernel axioms, `0` Classical.choice):
theorem live_positive_gain_consistency :
    Prod
      (Nat.leProp 1 (sumRunGains (1 :: [])))
      (Prod
        (ModelHalfLineZero modelCriticalZero14i)
        (forall (s : Complex1), ModelHalfLineZero s -> RealEq (complexRe s) realHalf)) :=
  (positive_gain_consistency_model_inhabited.snd.snd.fst,
   (positive_gain_consistency_model_inhabited.snd.snd.snd.snd.fst,
    positive_gain_consistency_model_inhabited.snd.snd.snd.snd.snd))

theorem live_wave15_abstract_implication
    (U R : Type)
    (pairU : U -> U -> R)
    (isZero : StripCoord -> Type)
    (L : ClassicalAutomorphicAndAnalyticLiterature U R pairU isZero) :
    AllStripZerosOnCriticalLine isZero :=
  derived_rh_from_classical_literature_and_engines_1_to_4 U R pairU isZero L
```
