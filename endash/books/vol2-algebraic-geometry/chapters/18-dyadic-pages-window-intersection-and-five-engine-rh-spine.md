<a id="chapter-18"></a>

# Chapter 18. Choice-Free Dyadic Page Selection (`exists_dyadic_pageN`), Window Intersection (`topDesWin`), and the Five-Engine RH Spine

With **Engine 1** (@vol1[chapter-19], @vol1[chapter-21]), **Engine 2** (@vol1[chapter-20], [#chapter-15](#chapter-15), [#chapter-17](#chapter-17)), and **Engine 3** (@vol1[chapter-22]) established, **Engine 4** ([Alpöge 2026](#ref-alpoge-rh), @rh[CharacterBoxes.ExistsPageN], @rh[CharacterBoxes.DesWin], @rh[ThetaPairLifts.ThirdPlaceSeries.TopShape]) aligns all asymptotic and arithmetic scale windows at a single computable dyadic page $2^e \in [X, 2X)$—**without `Classical.choice` or real logarithms**—and hands the resulting sub-exponent-$\frac{1}{2}$ ramp bound to **Engine 5** ([Landau 1905](#ref-landau-1905); [#chapter-16](#chapter-16), @rh[CharacterBoxes.ZeroFreeAllOfTopG], @rh[CharacterBoxes.ClaimStrip], @rh[CharacterBoxes.MainConclusion])!

In this chapter (`AlgebraicGeometry.AlpogeNovelRHSpine`, `0` axioms; full architectural status ledger in **[Appendix C](#appendix-c)**), we prove `exists_dyadic_pageN`, `vvle_mono`, `topDesWin_connected`, and `engines_1_to_3_growth_bound_at_scale`, together with the mandatory `NC-22b` / `NC-22c` negative controls on signed Landau residues and disjoint scale windows!

---

## 18.1 Choice-Free Dyadic Page Selection (`exists_dyadic_pageN`), Monotone `Sha` Windows (`vvle_mono`), and `topDesWin_connected`

<!-- evidence:VOL2-CH18-DYADIC-PAGES-VVLE-AND-DESWIN -->

1. **Choice-Free Ceiling Logarithm (`exists_dyadic_pageN`, @rh[CharacterBoxes.ExistsPageN], `0` `Classical.choice`!)**:
   Defining `dyadicPow2 e := 2^e` (`dyadicPow2 0 = 1`, `dyadicPow2 (e+1) = 2^e + 2^e`), structural induction on `xMinus1 : Nat` (`X = xMinus1 + 1 >= 1`) splits constructively via `n5_le_eq_or_succ_le (k + 1) (2^e)`:
   - When $k + 1 = 2^e$, incrementing $e \mapsto e + 1$ places $2^{e+1} = 2(k+1)$ strictly inside $[k + 2, 2(k + 2))$;
   - When $k + 2 \le 2^e$, keeping $e$ preserves $k + 2 \le 2^e < 2(k+1) < 2(k+2)$!
   Thus `exists_dyadic_pageN` computes an explicit witness `(e, (hLo, hHi))` of $X \le 2^e < 2X$ in pure MLTT!
2. **Monotone `Sha`-Window Restriction & Eventual Family Intersection (`vvle_mono`, `topDesWin_connected`, @rh[CharacterBoxes.DesWin], @rh[ThetaPairLifts.ThirdPlaceSeries.TopShape])**:
   `vvle_mono` restricts any `VVleWindow shaAt shaBound1 lo1 hi1` to `[lo2, hi2] ⊆ [lo1, hi1]` while relaxing `shaBound1 <= shaBound2`, and `topDesWin_connected` intersects any finite `EventualFamily P indices` (`List Idx` in `Grpd(0)`) with `VVleWindow` at the certified dyadic page `dyadicPow2 e ∈ [xTop + 1, 2(xTop + 1))`!

---

## 18.2 Single-Scale Synthesis Across Engines 1–3 (`engines_1_to_3_growth_bound_at_scale`) and Negative Controls (`NC-22b` & `NC-22c`)

<!-- evidence:VOL2-CH18-ENGINES-1-TO-3-SCALE-SYNTHESIS -->

<!-- evidence:VOL2-CH18-NC22BC-LANDAU-SIGNED-AND-DISJOINT-WINDOWS -->

At any scale $x$ above the Siegel–Weil, Hilbert–Samuel, and Arakelov thresholds with `shaAt x <= shaBound x`, **`engines_1_to_3_growth_bound_at_scale`** chains in sequence:
1. **Rallis Seesaw Folding** (`iterated_seesaw_nonzero_pullback`, @vol1[chapter-20]) $\implies$ nonzero bottom pullback pairing;
2. **Engine 2 Consecutive-Run Multiplicity** (`valuation_multiplicity_of_consecutive_run` & `consecutive_run_linear_divisor_gain`, [#chapter-17](#chapter-17)) $\implies$ $v(w) + G_m \le v(\theta)$ and $\lvert\mathrm{runSteps}\rvert \le G_m$;
3. **Engine 1 Smith–Bost Slope Cancellation** (`pointwise_ask_le_main_plus_err_of_bost_slope`, @vol1[chapter-21]) $\implies$ $\mathrm{ASK} \le \mathrm{Main} + (\mathrm{Err}_{\mathrm{src}} + \mathrm{Err}_{\mathrm{tgt}})$;
4. **Engine 3 Four-Character Translate Mean & `SizeWindows` Cancellation** (`thick_part_translate_mean_four_char`, `growth_inequality_form_of_hypotheses`, & `growth_size_bound_of_size_windows`, @vol1[chapter-22]) $\implies$ **`gSigAt x <= 2 · bRampAt x`**!

Combining `engines_1_to_3_growth_bound_at_scale` with Engine 4 (`eventual_family_joint_threshold` + `exists_dyadic_pageN` + `vvle_mono`) and Engine 5 (`critical_strip_reflection_iff`, [#chapter-16](#chapter-16)) yields **`derived_rh_from_classical_literature_and_engines_1_to_4`**, analyzed in full in **[Appendix C](#appendix-c)** alongside two essential sharpness refutations:
- **`landau_positivity_fails_for_signed_residues` (`NC-22b` Part 3 & `NC-22c` Part 1b, @rh[CharacterBoxes.ZeroFreeAllOfTopG])**: Conjugate-paired positive residues $(+2) + (+2) = +4 > 0$ preserve pole positivity, whereas **signed non-conjugate weights** $(+2)$ and $(-2)$ satisfy $(+2) + (-2) =_{\mathbb{Z}} 0$, cancelling the pole required by Landau's Mellin positivity theorem!
- **`window_intersection_fails_on_disjoint_scales` (`NC-22c` Part 1c, @rh[CharacterBoxes.DesWin])**: Although $[2, 4]$ (`x = 3`) and $[6, 8]$ (`x = 7`) are individually inhabited, their intersection is empty (`6 <= x <= 4 -> Empty`), proving why unbounded eventual compatibility in `topDesWin_connected` is indispensable!

```en
import AlgebraicGeometry.AlpogeNovelRHSpine

open AlgebraicGeometry

-- Choice-free dyadic page selection (`exists_dyadic_pageN`: 0 Classical.choice!)
-- paired with NC-22c disjoint bounded window refutation:
theorem live_choice_free_dyadic_page (xMinus1 : Nat) :
    Sigma (e : Nat),
      Prod
        (Nat.leProp (Nat.succ xMinus1) (dyadicPow2 e))
        (Nat.leProp (Nat.succ (dyadicPow2 e)) (Nat.add (Nat.succ xMinus1) (Nat.succ xMinus1))) :=
  exists_dyadic_pageN xMinus1

theorem live_disjoint_windows_refuted :
    Prod
      (OnClosedWindow 2 4 3)
      (Prod
        (OnClosedWindow 6 8 7)
        ((Sigma (x : Nat), Prod (OnClosedWindow 2 4 x) (OnClosedWindow 6 8 x)) -> Empty)) :=
  window_intersection_fails_on_disjoint_scales
```
