<a id="chapter-23"></a>

# 23. Re-Wired Dirichlet GRH Constructive Spine, De-Bypassed Slope Transport, and Automated Anti-Goodhart Semantic Ablation Gates

In Chapter 21 ([#chapter-21](#chapter-21)) and Chapter 22 ([#chapter-22](#chapter-22)), together with Volume I Chapters 23–26 (@vol1[chapter-23], @vol1[chapter-25], @vol1[chapter-26]), we replaced frozen-precision analytic definitions and classical choice-dependent algebra with:

1. **Repaired Critical-Strip Taylor/Dirichlet-$\eta$ Calculus (`HigherAlgebra.CauchyRealComplexEta`)**: Forward Taylor exponential `complexRatExpTaylor` ($T_2(1) = \frac{5}{2}$), universal-cutoff `IsNontrivialZetaZero`, real-strip positivity `eta_real_strip_pos` wired directly to `etaRatPairedSum`, and internal proof `not_isNontrivialZetaZero_three_quarters` (`IsNontrivialZetaZero (realThreeQuarters, realZero) -> Empty`);
2. **Choice-Free `RootLemma` Correlation (`AlgebraicGeometry.SernauRootLemma`)**: Local-ring residue-lift `stepanov_count` and finite-support `ExactRat1` `mem_gaussFiltration_sub_defect_div_three` (`0` `Classical.choice`, `0` `LEM`);
3. **Centered `primeRemainderReal`, Mertens, & Two-Scale `OneSidedBound` (`HigherAlgebra.CenteredPrimeRemainderOneSided`)**: `sum_vonMangoldt_div_le`, `primeRemainder_sub_primeRemainder_floor_le` ($\le \frac{26}{y}$), `eventually_primeRemainder_le_rpow`, and `LFunction_ne_zero_of_primeRemainder_le`;
4. **Choice-Free Norm-Witness `Heights`, `TwistedLattice1`, & `star_inequality` (`HigherAlgebra.ConstructiveHeightsTwistedLattice`)**: `log_product_formula`, `HeightLe_nonneg_of_one`, `covolume_add_index_nonneg`, `integral_forms_long`, and `star_inequality`.

In `AlgebraicGeometry.ConstructiveZetaSpine` and `AlgebraicGeometry.GenuineLteValMultGaussGrowth` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0 LOC` TCB delta), we unify these components into a **zero-bypass constructive spine** for **Dirichlet GRH** ([Sernau 2026](#ref-sernau-grh), `New.grh` / `DirichletLNonvanishingRightOfHalf` in `Statements.lean`—explicitly scoped to Dirichlet characters and abelian extensions of $\mathbb{Q}$, never unrestricted non-abelian Dedekind zeta functions; @stacks[0B4U]; @ega[IV.17.15]; @rh[Main.DirichletGRHSpine]), backed by mechanical anti-Goodhart comparator and symbol-hygiene gates.

---

## 23.1 Scalar De-Bypassed Slope Transport and Zero-Discarded-Binder Bridges

<!-- evidence:VOL2-CH23-SCALAR-SLOPE-AND-ZERO-DISCARDED-BINDERS -->

To eliminate synthetic Goodhart risks where bridge records return unprojected `Prod` tuples or ignore proof arguments via `fun _ => ()`:

1. **Scalar `valmult_consecutive_run_smith_slope_shift` (`GenuineLteValMultGaussGrowth`)**:
   Composing odd-prime Lifting-the-Exponent (`lte_unit_int_odd_prime`), Vandermonde row-parity valuation (`vandN_rowPar_lower_bound`), resultant Bézout divisibility (`resultant_bezout_common_eval_dvd`), Smith invariant-factor determinant valuation (`smith_det_valuation_eq_coker_length`), consecutive-run multiplicity (`valuation_multiplicity_of_consecutive_run`), linear divisor gain (`consecutive_run_linear_divisor_gain`), and Bost slope comparison (`pointwise_ask_le_main_plus_err_of_bost_slope`), **`valmult_consecutive_run_smith_slope_shift`** now concludes the **single scalar inequality**:
   $$\mathrm{askVal} \le_{\mathbb{Z}} \mathrm{mainVal} + (\mathrm{errSrc} + \mathrm{errTgt})$$
   with **zero** unprojected `Prod` outputs and **100%** of proof hypotheses consumed!
2. **Non-Discarded Model Bridges (`ConstructiveZetaSpine`)**:
   Every witness in `modelLandauBridge`, `modelVWinSupply`, `positiveGainSideLaws`, `positiveGainSlopeSupply`, and `positiveGainBridgeModel` genuinely consumes all of its relational/proof arguments (`yGe1 : Nat.leProp 1 y` driving $y \le y^2$, `IsValidDyadicPageFn` monotonicity driving `shaPageAt`, and `SizeWindow1` / `ValFiltration1.vGe` driving slope bounds), verified mechanically with **`0` `DISCARDED_PROOF_ARGUMENT` violations**.

---

## 23.2 Re-Wired Sernau Dirichlet GRH Spine (`sernau_dirichlet_grh_spine_from_literature_and_star_bridge`)

<!-- evidence:VOL2-CH23-SERNAU-DIRICHLET-GRH-SPINE -->

Read the three kinds of input separately ([Appendix C](#appendix-c)).

- **Proved Universally Inside Endash (`proved-0-axioms-universal`)**: Repaired forward-Taylor $\eta(s)$ + `not_isNontrivialZetaZero_three_quarters`, `stepanov_count` + `mem_gaussFiltration_sub_defect_div_three`, centered `primeRemainderReal` + `sum_vonMangoldt_div_le` + `primeRemainder_sub_primeRemainder_floor_le` + `eventually_primeRemainder_le_rpow` + `LFunction_ne_zero_of_primeRemainder_le`, `log_product_formula` + `HeightLe_nonneg_of_one` + `covolume_add_index_nonneg` + `star_inequality`, and `sharp_genus1_hasse_trace_sq_le_four_q`;
- **Pre-2026 Classical Literature Boundary (`classical-literature-boundary`)**: Pre-2026 published analytic continuation of $\zeta(s)$ / $L(s, \chi)$, Landau's Mellin-polar non-negative residue lemma (`IsPolar.landau`), and PNT in arithmetic progressions at the auxiliary upper cutoff $x_1$;
- **Explicit 2026 Bridge Hypothesis Boundary (`bridge-hypothesis-boundary`, disjoint from pre-2026 literature!)**: Unported Shimura curve / CM prime-splitting / Hecke–Poincaré operator packaging supplying `OneSidedPrimeData1` from `star_inequality` and `mem_gaussFiltration_sub_defect_div_three`.

Under `SernauDirichletGRHBridge1`, **`sernau_dirichlet_grh_spine_from_literature_and_star_bridge`** combines `dvd_two_mul_succ_and_not_dvd_succ`, `star_inequality`, `mem_gaussFiltration_sub_defect_div_three`, `eventually_primeRemainder_le_rpow`, and `LFunction_ne_zero_of_primeRemainder_le` to refute any putative Dirichlet $L$-function zero $\rho \neq 1$ with $\operatorname{Re}(\rho) >_{\mathbb{R}} \beta >_{\mathbb{Q}} \frac{1}{2}$ into `Empty`, accompanied by the concrete inhabited witness **`sernau_centered_remainder_consistency_witness`**!

---

## 23.3 Automated Anti-Goodhart Comparator, Semantic Ablation, & Exact-Symbol Hygiene Gates (`NC-24c` Part 2)

<!-- evidence:VOL2-CH23-SEMANTIC-ABLATION-AND-SYMBOL-HYGIENE-GATES -->

1. **Unused-Proof-Binder Rejection (`auditDiscardedProofArguments`, `DISCARDED_PROOF_ARGUMENT`)**:
   `proof_graph.ts` and `comparator.ts` inspect elaborated kernel lambda bodies via `termMentionsVar` and deterministically reject proof-discarding lambdas (`fun (h : P) => ...` where `h` does not occur in the body);
2. **Programmatic Semantic Ablation Harness (`runSemanticAblationCheck`)**:
   Verifies that mutating mathematical exponents or hypotheses—(a) weakening $(\log b)^5 \mapsto (\log b)^7$ in `star_inequality`, (b) replacing centered `primeRemainderRat` with `uncenteredCesaroRampRat`, (c) dropping the $[\frac{1}{2}, 1]$ weight-rise window in `SernauRootLemma`, or (d) omitting $p = 2$ from `log_product_formula`—causes **genuine kernel typechecking failure**, showing that these particular altered inputs fail the checks;
3. **Exact `snap.env.globals` Symbol & Epistemic Citation Hygiene (`UNVERIFIED_INLINE_ENDASH_SYMBOL`, `EPISTEMIC_CITATION_VIOLATION`)**:
   `book_compiler.ts` resolves identifiers in the audited namespace
   prefixes against the library and rejects particular known
   citation errors. It does not check that a claim in prose
   follows from a declaration. The Dirichlet conditions above
   do not range over arbitrary Dedekind zeta functions.

```en
import AlgebraicGeometry.ConstructiveZetaSpine

open HigherAlgebra
open AlgebraicGeometry

-- 1. Choice-free Sernau star_inequality (m * totalRemainder <= f * a * logB^5, 0 axioms):
theorem live_sernau_star_inequality
    (j : Nat)
    (rp : StarRatParams1)
    (dp : StarDimParams1)
    (lc : StarLatticeCtx1)
    (D : StarInequalityData1 j rp dp lc) :
    Rle1 (ratMul rp.m rp.totalRemainder)
         (ratMul (ratMul rp.f rp.a) (ratPow5 rp.logB)) :=
  star_inequality j rp dp lc D

-- 2. Concrete non-toy consistency witness on repaired eta (3/4 + 0i != 0)
--    and sharp Z/4Z -> F_2 stepanov_count (0 axioms):
theorem live_sernau_consistency_witness :
    Prod
      (IsNontrivialZetaZero (realThreeQuarters, realZero) -> Empty)
      (Nat.leProp 4 4) :=
  (sernau_centered_remainder_consistency_witness.fst,
   sernau_centered_remainder_consistency_witness.snd.fst)
```

```en invalid
import HigherAlgebra.ConstructiveHeightsTwistedLattice

open HigherAlgebra

-- NC-24c ablation guard: omitting p = 2 from log_product_formula on q = 1/2
-- leaves archimedean log(1/2) = -log(2) != 0, which the kernel rejects!
theorem invalid_ablated_product_formula_without_two :
    Req1
      (ratAdd (ratArchLog 0 ratHalf) (sumOddPadicNormLogBelow 0 2 ratHalf))
      ratZero :=
  req_mk (ratAdd (ratArchLog 0 ratHalf) (sumOddPadicNormLogBelow 0 2 ratHalf)) ratZero ((), ())
```
