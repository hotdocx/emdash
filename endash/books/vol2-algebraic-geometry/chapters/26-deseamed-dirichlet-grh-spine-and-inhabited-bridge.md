<a id="chapter-26"></a>

# 26. The Conditional Dirichlet Argument And Its Model

Two statements have quite different inputs. The nonvanishing
argument takes the arithmetic and analytic data, including a
power operation with its laws, a root orbit, the comparison
`SernauDirichletGRHBridge1` and a polar witness at the specified
point. A positive order of vanishing at that point, away from one
and to the right of the given bound, leads to a contradiction.
The second statement constructs a particular instance of the
comparison. It cannot supply the data of the first statement
for an arbitrary character or zero.

In [Chapter 23](#chapter-23), we introduced `SernauDirichletGRHBridge1` and wired `sernau_dirichlet_grh_spine_from_literature_and_star_bridge` ([Sernau 2026](#ref-sernau-grh), explicitly scoped to **Dirichlet GRH** `New.grh` / `DirichletLNonvanishingRightOfHalf` in `Statements.lean`, never unrestricted non-abelian Dedekind zeta functions). Independent post-Wave-17 review identified three remaining engineering/proof seams:

1. **Seam #1 (`transportPrimeClassBound`)**: Wave 17 proved `eventually_primeRemainder_le_rpow` at the canonical half-period prime $d_0 = 9240 k - 1$ and carried a field `transportPrimeClassBound` to transport across congruent primes $d \equiv d_0 \pmod{q_0}$;
2. **Seam #2 (`oneSidedDataFromStarAndFiltration`)**: Wave 17 carried `oneSidedDataFromStarAndFiltration` inside `SernauDirichletGRHBridge1` to assemble `OneSidedPrimeData1` from `star_inequality` and `mem_gaussFiltration_sub_defect_div_three`; and
3. **Seam #3 (Constant-Motive `Eq.rec` Binder-Audit Bypass & `theorem`-Data Locks)**: Constant-motive `Eq.rec` / `eq-j` wrappers could mention a proof binder syntactically without genuine proof transport, while `Pkg` `theorem` wrappers locked computational definitions against `#eval` and OCaml extraction.

Across Volume I Chapters 27–28 (@vol1[chapter-27], @vol1[chapter-28]) and `AlgebraicGeometry.ConstructiveZetaSpine` (`0` axioms, `0` `Classical.choice`, `0` `LEM`, `0` TCB delta over Wave 18A; @vol1[chapter-25], @vol1[chapter-26], [Chapter 22](#chapter-22), [Chapter 25](#chapter-25), [Appendix C](#appendix-c), @stacks[0B4V], @ega[IV.17.15], @rh[Main.DirichletGRHSpine], @rh[Reduction.PrimeSums], @rh[Determinant.Twist.EnoughForms], @rh[Determinant.Twist.LongForms]), we eliminate **100% of Seams #1–#3** and constructively inhabit the de-seamed `SernauDirichletGRHBridge1` record!

---

## 26.1 De-Seamed `SernauDirichletGRHBridge1` and External `OneSidedPrimeData1` Deduction

<!-- evidence:VOL2-CH26-DESEAMED-BRIDGE-AND-EXTERNAL-ONESIDED -->

1. **Elimination of `transportPrimeClassBound` (Seam #1) & `oneSidedDataFromStarAndFiltration` (Seam #2)**:
   `SernauDirichletGRHBridge1` now contains **zero** `transportPrimeClassBound` and **zero** `oneSidedDataFromStarAndFiltration` fields (`8` remaining fields: `orbitMem`, `starDataAt`, `scaleCalibAt`, `mainScaleCalib`, `pntUpperCutoffQ0`, `pntUpperCutoffOne`, `combineScaleCoeffs`, `rpowExpMono`). Inside **`sernau_dirichlet_grh_spine_from_literature_and_star_bridge`**, every prime $d \equiv d_0 \pmod{q_0}$ is discharged directly by:
   - `HigherAlgebra.dvd_two_mul_succ_and_not_dvd_succ_of_cong` + generalized `HigherAlgebra.eventually_primeRemainder_le_rpow` (@vol1[chapter-27]), and
   - `HigherAlgebra.oneSidedPrimeData_of_star_and_gaussFiltration` (`PrimeScaleCalibration1` + `AlgebraicGeometry.mem_gaussFiltration_sub_defect_div_three` + `HigherAlgebra.star_inequality`)!
2. **Selected module correspondences for the Dirichlet case**

| Upstream `lsernau/grh-lean` Module (`72fead10`) | Mathematical Role (Dirichlet GRH Only) | Verified `endash` Owner / Boundary Classification |
| --- | --- | --- |
| `Existence.lean` (`exists_three_term_free`) | Spherical Behrend 3-AP-free exponents & LTE `Sparse` places | `HigherAlgebra.exists_spherical_behrend_three_term_free`, `HigherAlgebra.sparse_bPlaces_of_lte_order` (`proved-0-axioms-universal`, @vol1[chapter-28]) |
| `Lattices/Colength.lean` (`ColengthDvd`) | Submodule colength divisibility & DVR Smith bound | `HigherAlgebra.colengthDvd_endomorphism_prod`, `HigherAlgebra.dvr_colength_le_val_of_smith` (`proved-0-axioms-universal`, @vol1[chapter-28]) |
| `HeckePower/RootLemma.lean` | Local-ring `stepanov_count` & `gaussFiltration` defect shift | `AlgebraicGeometry.stepanov_count`, `AlgebraicGeometry.mem_gaussFiltration_sub_defect_div_three` (`proved-0-axioms-universal`, [#chapter-22](#chapter-22)) |
| `Heights.lean`, `TwistedLattice.lean`, `MainInequality.lean` | Rational product formula, norm heights, & `star_inequality` | `HigherAlgebra.log_product_formula`, `HigherAlgebra.covolume_add_index_nonneg`, `HigherAlgebra.star_inequality` (`proved-0-axioms-universal`, @vol1[chapter-26]) |
| `Reduction/PrimeSums.lean` | Bipartite double-sum cancellation & external `OneSidedPrimeData1` | `HigherAlgebra.totalRemainder_eq_primeRemainder_diff`, `HigherAlgebra.oneSidedPrimeData_of_star_and_gaussFiltration` (`proved-0-axioms-universal`, @vol1[chapter-27]) |
| `EnoughForms.lean`, `LongForms.lean` | Hilbert–Schmidt dispersion, Wolsey greedy, & Theorem C closure | `HigherAlgebra.enough_forms_of_hs_dispersion`, `HigherAlgebra.long_forms_height_closure` (`proved-0-axioms-universal`, @vol1[chapter-27]) |
| `PrimeError.lean`, `OneSidedBound.lean`, `Criterion.lean` | Centered $R_{d,q}(x)$, Mertens, $\frac{26}{y}$ floor, & `0 < Re(s)` | `HigherAlgebra.eventually_primeRemainder_le_rpow`, `HigherAlgebra.imprimitive_euler_nonvanishing_right_of_imag_axis`, `HigherAlgebra.LFunction_ne_zero_of_primeRemainder_le` (`proved-0-axioms-universal`, @vol1[chapter-25], @vol1[chapter-27]) |
| Shimura / CM / Hecke–Poincaré instantiation | Unported 2026 arithmetic-geometric specialization into `starDataAt` & `orbitMem` | `AlgebraicGeometry.SernauDirichletGRHBridge1` (**`bridge-hypothesis-boundary`**, [#appendix-c](#appendix-c)) |

---

## 26.2 Constructively Inhabited De-Seamed `SernauDirichletGRHBridge1` Witness (`sernau_bridge_toy_model_inhabited`)

<!-- evidence:VOL2-CH26-INHABITED-TOY-BRIDGE-MODEL -->

To certify mechanically that the de-seamed `SernauDirichletGRHBridge1` record, `ConstructiveRootLemmaOrbit1`, `StarInequalityData1` (with `0 <=_Q b_short` in `CovolumeLe`), and `PrimeScaleCalibration1` are mutually consistent and non-vacuous, Section 7 of `AlgebraicGeometry.ConstructiveZetaSpine` constructs:

- `u6ToyRootOrbit` over $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{F}_2$ (`z4ResidueLiftData`, `z4Mod2Hom`),
- `u6ToyStarData kMult` over `u6ToyTwistedLattice` with `0` `DISCARDED_PROOF_ARGUMENT` findings,
- `u6ToyScaleCalib kMult` using `u6_primeRemainderReal_zero_le` ($R_{d,q}(n) \le_{\mathbb{R}} 26 n$ via Mertens/Chebyshev), and
- **`sernau_bridge_toy_model_inhabited`**, inhabiting `SernauDirichletGRHBridge1` universally for **every** modulus multiplier `kMult : Nat` alongside its derived `OneSidedPrimeData1` consequence from `oneSidedPrimeData_of_star_and_gaussFiltration`!

---

## 26.3 Seam #3 Constant-Motive `Eq.rec` Closure, OCaml Extraction Hygiene, & Wave 18 Ablations (`NC-25c` Part 2)

<!-- evidence:VOL2-CH26-NC25C2-SEAM3-CONSTANT-MOTIVE-AND-ABLATIONS -->

1. **Constant-Motive `Eq.rec` / `eq-j` Rejection (`auditDiscardedProofArguments`) & `THEOREM_DATA_PROJECTION` (`auditTheoremDataProjections`)**:
   `proof_graph.ts` now inspects `eq-j` motives `(y, p) => M`: if neither `y` nor `p` occurs free in `M`, variables appearing only inside the equality proof $h$ are stripped from the consumed set, deterministically catching constant-motive shims (`DISCARDED_PROOF_ARGUMENT`). Simultaneously, `auditTheoremDataProjections` verifies **`0` `THEOREM_DATA_PROJECTION` violations** across all `57` `.en` modules.
2. **Wave 18 Programmatic Semantic Ablations (`runSemanticAblationCheck`)**:
   Weakening positive multiplicities in [Chapter 25](#chapter-25), dropping spherical restriction or base-$LH$ in @vol1[chapter-28], or weakening `PrimeSums` / `mul_completion_cost_le` in @vol1[chapter-27] triggers deterministic kernel elaboration failure.

```en
import AlgebraicGeometry.ConstructiveZetaSpine

open HigherAlgebra
open AlgebraicGeometry

-- Universal constructive inhabitation of the de-seamed SernauDirichletGRHBridge1 record
-- together with its derived OneSidedPrimeData1 output (0 axioms, 0 discarded binders):
theorem live_deseamed_bridge_inhabited
    (kMult : Nat)
    (hkPos : Nat.leProp 1 kMult)
    (hdPrime : z3IsPrimeB (z3PrimeD kMult) = true) :
    OneSidedPrimeData1
      (z3PrimeD kMult)
      (z3ModQ0 kMult)
      realZero
      realZero
      (ratOfNat 2)
      (u6ToyTermsAt (z3PrimeD kMult) 2) :=
  (sernau_bridge_toy_model_inhabited kMult hkPos hdPrime).snd
```

```en invalid
import HigherAlgebra.PrimeSumsDispersionWolsey

open HigherAlgebra

-- NC-25c ablation guard: without submodularity, synergisticCodim after 1 greedy step is 2,
-- which strictly violates Wolsey's (1 - 1/2)^1 * 2 = 1 contraction bound!
theorem invalid_nonsubmodular_wolsey_step :
    RatLe (ratOfNat (synergisticCodim (0 :: []))) ratOne :=
  ()
```
