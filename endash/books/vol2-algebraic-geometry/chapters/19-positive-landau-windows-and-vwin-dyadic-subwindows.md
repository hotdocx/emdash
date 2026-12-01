<a id="chapter-19"></a>

# 19. Positive Constructive Landau Window Criterion (`zeroFree_of_rpow_window`) and Cofinal `VWin` Dyadic Page Sub-Windows

In Chapter 18 ([#chapter-18](#chapter-18)), choice-free dyadic page selection `exists_dyadic_pageN` and `vvle_mono` were paired with a discrete single-page obstruction shell. Classical Mellin positivity ([Landau 1905](#ref-landau-1905); @rh[CharacterBoxes.ZeroFreeAllOfTopG]), however, has the opposite quantifier polarity: an off-line zero $\operatorname{Re}(s) >_{\mathbb{R}} \theta$ guarantees **at least one peak point** $y_{\mathrm{peak}} \in [Y, Y^2]$ on every sufficiently large quadratic window where $G(y_{\mathrm{peak}}) >_{\mathbb{R}} C y_{\mathrm{peak}}^\theta$, so refuting $\operatorname{Re}(s) >_{\mathbb{R}} \theta$ requires a **cofinal supply of full-window upper bounds** $\forall y \in [Y, Y^2],\; G(y) \le_{\mathbb{R}} C y^\theta$!

In `AlgebraicGeometry.PositiveLandauVWin` (`0` axioms, `0` `Classical.choice`, `0 LOC` TCB delta), we formalize both **positive constructive Landau window zero-freeness** on @vol1[chapter-23]'s `Complex1 := CauchyReal1 × CauchyReal1` and **cofinal `VWin` dyadic sub-windows** (@rh[CharacterBoxes.ExistsPageN], @rh[CharacterBoxes.DesWin], @stacks[09CK]), making `exists_dyadic_pageN` genuinely load-bearing across every scale $y \in [Y, Y^2]$!

---

## 19.1 Positive Constructive Landau Window Criterion (`zeroFree_of_rpow_window`)

<!-- evidence:VOL2-CH19-POSITIVE-LANDAU-RPOW-WINDOW -->

1. **Cofinal Full-Window $y^\theta$ Bounds (`CofinalRpowWindowBound`)**:
   For `gRamp : Nat -> CauchyReal1`, `rpowEnv : ExactRat1 -> Nat -> CauchyReal1`, and rational exponent `theta : ExactRat1`, `CofinalRpowWindowBound gRamp rpowEnv theta` states that for every floor `yFloor : Nat`, there exists `yBase >= yFloor` ($Y := \mathrm{yBase} + 1$) such that `RealLe (gRamp y) (rpowEnv theta y)` holds **simultaneously for all $y \in [Y, Y^2]$**!
2. **Positive Landau Mellin-Positivity Bridge & Zero-Freeness (`PositiveLandauMellinBridge`, `zeroFree_of_rpow_window`, @rh[CharacterBoxes.ZeroFreeAllOfTopG])**:
   `PositiveLandauMellinBridge` records Landau's 1905 Mellin-integral theorem positively: any zero `isZero s` with `RealLt (realOfRat theta) (complexRe s)` produces a threshold `yLandau` above which **every** quadratic window $[Y, Y^2]$ contains at least one peak `yPeak ∈ [Y, Y^2]` satisfying `RealLt (rpowEnv theta yPeak) (gRamp yPeak)`. Instantiating `hWin` at `yLandau` and colliding the window upper bound at `yPeak` against the strict peak via @vol1[chapter-23]'s `realLt_not_le` proves **`zeroFree_of_rpow_window`** with **`0` axioms and `0` `Classical.choice`**!

---

## 19.2 Load-Bearing `VWin` Dyadic Page Sub-Windows (`vwin_dyadic_page_subwindow`)

<!-- evidence:VOL2-CH19-VWIN-DYADIC-PAGE-SUBWINDOWS -->

Rather than assuming a global `Sha` bound on $[0, \mathrm{hi}]$ for all $\mathrm{hi}$, Poitou–Tate / Iwasawa `VWin` extraction (@rh[CharacterBoxes.ExistsPageN], @rh[CharacterBoxes.DesWin]) supplies sub-windows only after a **validated dyadic page selector** `pageE : Nat -> Nat` brackets each scale $S(y) \le 2^{\mathrm{pageE}(y)} < 2 S(y)$ (`IsValidDyadicPageFn`):

1. **Canonical Choice-Free Dyadic Page Selector (`canonicalDyadicPageFn` & `canonicalDyadicPageFn_valid`)**:
   Projects `(exists_dyadic_pageN (scalePred y)).fst` directly without `Classical.choice`, inhabiting `IsValidDyadicPageFn scalePred (canonicalDyadicPageFn scalePred)` constructively;
2. **Cofinal `VWin` Sub-Window Intersection (`VWinSubwindowSupply`, `vwin_dyadic_page_subwindow`, `cofinal_window_bound_from_vwin_and_deswin`, `zeroFree_from_vwin_and_landau`)**:
   Feeding `canonicalDyadicPageFn_valid` into `VWinSubwindowSupply`, intersecting any finite `EventualFamily P indices` via `eventual_family_joint_threshold`, and restricting the ambient `VVleWindow` box `[loBox, hiBox]` to $[Y, Y^2]$ via `vvle_mono` proves that **every $y \in [Y, Y^2]$ simultaneously** enjoys `AllPredsAt P y indices`, `shaPageAt (canonicalDyadicPageFn scalePred y) y <= shaBound y`, and $S(y) \le 2^{e(y)} < 2 S(y)$!

---

## 19.3 Soundness Controls: Oscillating-Ramp Single-Point Failure & Dyadic Page Witness Necessity (`NC-23a` Part 3)

<!-- evidence:VOL2-CH19-NC23A3-OSCILLATING-RAMP-AND-PAGE-WITNESS -->

- **Single-Point Bounds Cannot Discharge Window Positivity (`single_point_bound_cannot_discharge_window_criterion`)**: Constructs the parity-oscillating ramp `oscRealRamp` ($0$ on all even $y = 2k$, $10$ on all odd $y = 2k+1$): although `oscRealRamp (2k) <=_R 1` holds at **every unbounded even sequence $2k \to \infty$**, every quadratic window $[Y, Y^2]$ ($Y \ge 2$) contains consecutive integers $\{Y, Y+1\}$, one of which is odd (`10 <=_R 1 -> Empty`), refuting `CofinalRpowWindowBound`!
- **Dyadic Page Bracket Witness Necessity (`vwin_requires_dyadic_page_witness`)**: Proves that the naive constant page selector $e(y) = 0$ fails `IsValidDyadicPageFn` at $S(y) = 2$ ($2 \le 2^0 = 1 \to \mathsf{Empty}$), whereas `canonicalDyadicPageFn` succeeds!

```en
import AlgebraicGeometry.PositiveLandauVWin

open HigherAlgebra
open AlgebraicGeometry

-- Positive constructive Landau zero-free window criterion (`0` axioms, `0` Classical.choice):
theorem live_positive_landau_zero_free
    (isZero : Complex1 -> Type)
    (gRamp : Nat -> CauchyReal1)
    (rpowEnv : ExactRat1 -> Nat -> CauchyReal1)
    (M : PositiveLandauMellinBridge isZero gRamp rpowEnv)
    (theta : ExactRat1)
    (hWin : CofinalRpowWindowBound gRamp rpowEnv theta)
    (s : Complex1)
    (hThetaLt : RealLt (realOfRat theta) (complexRe s))
    (hz : isZero s) :
    Empty :=
  zeroFree_of_rpow_window isZero gRamp rpowEnv M theta hWin s hThetaLt hz
```

```en invalid
import AlgebraicGeometry.PositiveLandauVWin

open AlgebraicGeometry

-- NC-23a guard: constant page e(y) = 0 violates S(y) <= 2^(e(y)) at S(y) = 2
-- and is deterministically rejected by the trusted kernel!
theorem invalid_const_zero_dyadic_page :
    IsValidDyadicPageFn (fun (_ : Nat) => 1) (fun (_ : Nat) => 0) :=
  fun (_ : Nat) => ((), ())
```
