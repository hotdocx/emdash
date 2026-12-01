<a id="chapter-21"></a>

# 21. Constructive Smith Normal Form (`by cas_smith`), DVR Cokernel Lengths, and Arakelov Quotient Slope Bounds

Between Chapter 19's **Harder–Narasimhan / Bost Slope Vanishing Inequality** ([Bost 1996](#ref-bost-slopes); @rh[Formalism.HarderNarasimhan.SlopeIneq]) and concrete finite-place vanishing multiplicities sits **Engine 1** of the arithmetic slope machine ([Smith 1861](#ref-smith-1861); [Alpöge 2026](#ref-alpoge-rh), @rh[Formalism.SmithDeterminants.StatementDVR], @rh[Formalism.SizeWindowBrackets.QuotientSlopeBoundsWith], @rh[Formalism.SizeWindowBrackets.SlopesFromSizeAndCount]; @stacks[00L0]; @ha[7.2.1.19]): how does divisibility of lattice transition matrices at finite places lift the minimal Harder–Narasimhan slope $\mu_{\min}(L)$ and cancel to produce the pointwise bracket bound $\mathrm{ASK}(u_0) \le \mathrm{Main}(u_0) + \mathrm{Err}(u_0)$?

In this chapter (`HigherAlgebra.SmithNormalFormQuotientSlopes` + `src/cas/smith_resultant_gauss.ts` + `src/stdlib/smith_resultant_gauss_bridge.ts`, `0` axioms), we formalize unimodular **Smith Normal Form** $U A V = \operatorname{diag}(d_1,\dots,d_r)$ ($d_1 \mid \dots \mid d_r$), prove **DVR cokernel valuation-length additivity** $v(\det A) = \sum_{i=1}^r v(d_i)$, introduce the zero-redex LCF tactic **`by cas_smith` (`SmithAlg.SmithDvrCert`)**, and derive **`quotient_slope_bounds_from_smith_gains`** and **`pointwise_ask_le_main_plus_err_of_bost_slope`** directly from Chapter 19's `bost_slope_inequality`!

---

## 21.1 Constructive Smith Invariant Factors and DVR Cokernel Valuation-Length Additivity

<!-- evidence:VOL1-CH21-SMITH-INVARIANT-FACTORS-AND-DVR-LENGTH -->

Packaging unimodular left/right transition witnesses $U U^{-1} = I$, $V V^{-1} = I$ with $U A V = \operatorname{diag}(d_1, d_2)$ and invariant-factor divisibility $d_1 \mid d_2$ into `SmithFactorization1` (@rh[Formalism.SmithDeterminants.StatementDVR], @stacks[00L0]):

1. **Multiplicativity & Unimodular Image Preservation (`mat2DetR_mul`, `smith_unimodular_image_iff`)**: Over any `CommRing1 R`, $\det(A B) = \det(A)\det(B)$, and right multiplication by unimodular $V \in \mathrm{GL}_2(R)$ preserves the column-span image sublattice `InImage2 R A w <-> InImage2 R (A V) w`;
2. **DVR Unit Annihilation & Cokernel Length Additivity (`dvr_unit_val_eq_zero`, `smith_det_valuation_eq_coker_length`, `smith_list_prod_val_eq_coker_length`)**: Over any constructive discrete valuation `V : DiscreteValuation1 R` ($v(xy) = v(x) + v(y)$ with nonnegative values on $R \setminus \{0\}$), every unit $u \in R^\times$ ($u u^{-1} = 1_R$) has $v(u) = 0$ because $v(u) + v(u^{-1}) = v(1_R) = 0$ in $\mathbb{N}$. Consequently, since $\det(U), \det(V) \in R^\times$, $U A V = \operatorname{diag}(d_1,\dots,d_r)$ implies:
   $$
   v(\det A) \;=\; v(\det(U A V)) \;=\; \sum_{i=1}^r v(d_i) \;=\; \operatorname{length}_{R_{\mathfrak{p}}}\!\bigl(\operatorname{coker}(A)\bigr)!
   $$

---

## 21.2 Arakelov Quotient Slope Bounds and Pointwise `ASK <= Main + Err` Cancellation

<!-- evidence:VOL1-CH21-QUOTIENT-SLOPES-AND-POINTWISE-ASK -->

When an evaluation morphism $\varphi : L \to M$ factors through an image sublattice $I \subseteq M$ cut out by finite-place Smith invariant-factor vanishing of per-rank gain $G = \mathrm{sumSmithGains}(\mathrm{gs}) \in \mathbb{N}$ (`SmithGainSlopeMor1`, @rh[Formalism.SizeWindowBrackets.QuotientSlopeBoundsWith]):

- **Quotient / Sublattice Slope Shift (`quotient_slope_bounds_from_smith_gains`)**: Shifting the image degree upward by $\operatorname{rk}(I)\cdot G$ maps `SmithGainSlopeMor1 muMinL muMaxM deltaInf G` via `smithGainMorToBounded` into Chapter 19's `BoundedSlopeMor1 (muMinL + G) muMaxM deltaInf` ([#chapter-19](#chapter-19)), proving that every nonzero $\varphi$ satisfies **$\mu_{\min}(L) + G \le_{\mathbb{Z}} \mu_{\max}(M) + \Delta_\infty$** (and vanishes whenever $\mu_{\min}(L) + G > \mu_{\max}(M) + \Delta_\infty$);
- **Pointwise Bracket Cancellation (`pointwise_ask_le_main_plus_err_of_bost_slope`, @rh[Formalism.SizeWindowBrackets.SlopesFromSizeAndCount])**: Combining source lower envelope $\mathrm{ASK}(u_0) \le \mu_{\min}(L) + \mathrm{Err}_{\mathrm{src}}(u_0)$ with target archimedean envelope $\mu_{\max}(M) + \Delta_\infty \le (\mathrm{Main}(u_0) + G) + \mathrm{Err}_{\mathrm{tgt}}(u_0)$ cancels $+G$ identically across $\mu_{\min}(L) + G \le \mu_{\max}(M) + \Delta_\infty$, establishing:
  $$
  \mathrm{ASK}(u_0) \;\le_{\mathbb{Z}}\; \mathrm{Main}(u_0) + \bigl(\mathrm{Err}_{\mathrm{src}}(u_0) + \mathrm{Err}_{\mathrm{tgt}}(u_0)\bigr)!
  $$

---

## 21.3 LCF-Certified Smith Factorizations (`by cas_smith`) and Soundness Controls (`NC-22a`)

<!-- evidence:VOL1-CH21-CERTIFIED-SMITH-AND-NC22A -->

Inside `Cat.SpectralSeq` (`src/stdlib/smith_resultant_gauss_bridge.ts`), `SmithAlg.SmithDvrCert` (`by cas_smith`) computes exact $n \times n$ integer Smith factorizations via `smithNormalForm(IntRing, ...)` and verifies **inside `src/check.ts`** (`0` let-redexes) $U U^{-1} = I_n$, $V V^{-1} = I_n$, $U A V = \operatorname{diag}(d_1,\dots,d_n)$, $d_i > 0$, divisibility chain $d_{i+1} = q_i d_i$, and $p$-adic cokernel length $\sum_i v_p(d_i) = v_p(\lvert\det A\rvert)$:

| Certified Theorem (`by cas_smith`) | $(n, p)$ | Invariant Factors `[d_1, ..., d_n]` | Certified `[rank, \|det A\|, len_{Z_(p)}(coker A)]` |
| --- | :---: | :---: | :---: |
| `smith_2x2_torsion_2_6_at_p2` | `(2, 2)` | `[2, 6]` ($\mathbb{Z}/2 \oplus \mathbb{Z}/6$) | **`[2, 12, 2]`** ($v_2(2)+v_2(6) = 1+1 = 2$) |
| `smith_2x2_torsion_2_6_at_p3` | `(2, 3)` | `[2, 6]` ($\mathbb{Z}/2 \oplus \mathbb{Z}/6$) | **`[2, 12, 1]`** ($v_3(2)+v_3(6) = 0+1 = 1$) |
| `smith_2x2_diag_4_6_normalizes_to_2_12` | `(2, 2)` | `[2, 12]` ($\operatorname{diag}(4,6) \leadsto \operatorname{diag}(2,12)$) | **`[2, 24, 3]`** ($v_2(2)+v_2(12) = 1+2 = 3$) |
| `smith_3x3_torsion_3_15_at_p3` | `(3, 3)` | `[1, 3, 15]` ($\mathbb{Z}/3 \oplus \mathbb{Z}/15$) | **`[3, 45, 2]`** ($0+1+1 = 2 = v_3(45)$) |
| `smith_3x3_torsion_3_15_at_p5` | `(3, 5)` | `[1, 3, 15]` ($\mathbb{Z}/3 \oplus \mathbb{Z}/15$) | **`[3, 45, 1]`** ($0+0+1 = 1 = v_5(45)$) |

- **`NC-22a` Negative Controls**: `non_smith_pair_4_6_fails_divisibility` proves $\forall q \in \mathbb{N},\; q \cdot 4 \neq 6$ (contrasting naive $\operatorname{diag}(4,6)$ against true SNF $\operatorname{diag}(2,12)$), and `pointwise_ask_bound_fails_without_divisor_gain` constructs an explicit nonzero $G = 0$ morphism violating $\mathrm{ASK} \le \mathrm{Main} + \mathrm{Err}$!

```en
import HigherAlgebra.SmithNormalFormQuotientSlopes

open HigherAlgebra

-- Unimodular normalization diag(4, 6) -> diag(2, 12) (`by cas_smith`) paired with
-- 0-axiom Arakelov Smith-gain cancellation (`pointwise_ask_le_main_plus_err_of_bost_slope`):
theorem live_smith_diag_4_6_to_2_12 :
    SmithAlg.SmithDvrCert 2 2
      (Int.ofNat 4 :: Int.ofNat 0 :: Int.ofNat 0 :: Int.ofNat 6 :: [])
      (2 :: 12 :: [])
      (2 :: 24 :: 3 :: []) := by
  cas_smith

theorem live_pointwise_ask_bound
    (askVal mainVal errSrc errTgt muMinL muMaxM deltaInf : SignedInt)
    (gs : List Nat)
    (phi : SmithGainSlopeMor1 muMinL muMaxM deltaInf (sumSmithGains gs))
    (hNz : @SmithGainSlopeMor1.isNonzero muMinL muMaxM deltaInf (sumSmithGains gs) phi = true)
    (hSrc : sintLe askVal (sintAdd muMinL errSrc))
    (hTgt :
      sintLe
        (sintAdd muMaxM deltaInf)
        (sintAdd (sintAdd mainVal (sintOfNat (sumSmithGains gs))) errTgt)) :
    sintLe askVal (sintAdd mainVal (sintAdd errSrc errTgt)) :=
  pointwise_ask_le_main_plus_err_of_bost_slope
    askVal mainVal errSrc errTgt muMinL muMaxM deltaInf gs phi hNz hSrc hTgt
```

```en invalid
import HigherAlgebra.SmithNormalFormQuotientSlopes

open HigherAlgebra

-- NC-22a guard: claiming non-dividing [4, 6] (`4 ∤ 6`) is in Smith Normal Form
-- is deterministically rejected by `SmithAlg.SmithDvrCert` inside `src/check.ts`!
theorem invalid_non_smith_4_6 :
    SmithAlg.SmithDvrCert 2 2
      (Int.ofNat 4 :: Int.ofNat 0 :: Int.ofNat 0 :: Int.ofNat 6 :: [])
      (4 :: 6 :: [])
      (2 :: 24 :: 3 :: []) := by
  cas_smith
```
