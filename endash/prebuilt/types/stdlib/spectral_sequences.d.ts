/**
 * Phase S3 Standard Library (`Cat.SpectralSeq` — Benchmark B3 & `NC-13b` Part 2):
 *   1. Categorical **Massey Exact Couples** `ExactCouple(P)` in any `PreadditiveCat` `P`:
 *      `(D, E, i : D -> D, j : D -> E, k : E -> D)` with exactness `j ∘ i = 0`, `k ∘ j = 0`, `i ∘ k = 0`,
 *      page differential `d := j ∘ k : E -> E`, machine-checked proof **`d ∘ d = 0`**
 *      (`exactCoupleDiffSqZeroProof`), and canonical **Derived Page Homology**
 *      `E' := H(E, d)` (`derivedCoupleWindow`, reusing `chainComplexWindow1G` from `Cat.Homology`!);
 *   2. Categorical **2-Step Filtered Complexes** `FilteredComplex2(P)` (`0 -> F^1 C -> C -> G^0 C -> 0`);
 *   3. LCF-Certified **`CohomologyCert`** theorems across `Ext`/`Tor`, **UCSS**, and **AHSS**:
 *      - `ext1_z2_z2_cert` (`Ext^1_Z(Z/2, Z/2) = Z/2`),
 *      - `ext1_z4_z6_gcd2_cert` (`Ext^1_Z(Z/4, Z/6) = Z/gcd(4,6) = Z/2`),
 *      - `tor1_z4_z6_gcd2_cert` (`Tor_1^Z(Z/4, Z/6) = Z/2`),
 *      - `koszul_f2x_ext1_cert` (`Ext^1_{F_2[x]}(F_2, F_2) = F_2`),
 *      - `koszul_f2xy_ext2_cert` (`Ext^2_{F_2[x,y]}(F_2, F_2) = F_2`),
 *      - **UCSS on `RP^2`**: `ucss_rp2_h1_zero_cert` (`H^1(RP^2; Z) = 0`) &
 *        `ucss_rp2_h2_torsion_cert` (`H_1 = Z/2 => H^2(RP^2; Z) = Z/2`),
 *      - **AHSS on `S^1, T^2, RP^2, CP^2`, & `KU^*(RP^2)`**:
 *        `ahss_s1_h1_cert`, `ahss_torus_h1_cert`, `ahss_rp2_e2_torsion_cert`,
 *        `ahss_cp2_h2_cert`, and `ahss_ku_rp2_torsion_cert`!
 *
 * **`0 LOC` TCB delta**; **`0` axioms** (`axiomsUsed.size === 0`).
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/**
 * Massey Exact Couple in `P : PreadditiveCat`:
 *   `(D : Obj, E : Obj, i : D -> D, j : D -> E, k : E -> D)`
 * with exact-triangle zero-composition laws `j ∘ i = 0`, `k ∘ j = 0`, `i ∘ k = 0`!
 */
export declare function exactCoupleG(P: Term): Term;
export declare const ecObjD: (EC: Term) => Term;
export declare const ecObjE: (EC: Term) => Term;
export declare const ecMorI: (EC: Term) => Term;
export declare const ecMorJ: (EC: Term) => Term;
export declare const ecMorK: (EC: Term) => Term;
export declare const ecJiZero: (EC: Term) => Term;
export declare const ecKjZero: (EC: Term) => Term;
export declare const ecIkZero: (EC: Term) => Term;
/** Induced page differential `d := j ∘ k : E -> E` of a Massey exact couple. */
export declare function exactCoupleDiffTerm(P: Term, EC: Term): Term;
/**
 * **Theorem `exactCoupleDiffSqZeroProof` (`0` axioms!)**:
 * In ANY `PreadditiveCat` `P` and for ANY `EC : ExactCouple(P)`, the Massey differential
 * `d := j ∘ k : E -> E` satisfies `d ∘ d = 0`:
 *   `(j ∘ k) ∘ (j ∘ k) = j ∘ ((k ∘ j) ∘ k) = j ∘ (0 ∘ k) = j ∘ 0 = 0`!
 */
export declare const exactCoupleDiffSqZeroTy: Term;
export declare const exactCoupleDiffSqZeroProof: Term;
/**
 * **Derived Page Homology Window `derivedCouplePageWindow` (`0` axioms!)**:
 * Packages `(E --d--> E --d--> E)` + `exactCoupleDiffSqZeroProof` + `(kerD, cokerBeta)`
 * into a genuine `chainComplexWindow1G(P)` (`Cat.Homology`), whose homology object is `E' = H(E, d)`!
 */
export declare const derivedCouplePageWindowTy: Term;
export declare const derivedCouplePageWindowDef: Term;
/** Bounded 2-Step Filtered Chain Window `0 -> F^1 C --incl--> C --proj--> G^0 C -> 0` in `P : PreadditiveCat`. */
export declare function filteredComplex2G(P: Term): Term;
export declare function installSpectralSequences(env: ElabEnv): ElabEnv;
export declare function ensureSpectralSeqGlobals(): GlobalEnv;
