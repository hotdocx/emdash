/**
 * Phase S3 Typed CAS Engine & LCF Proof–CAS Bridge (`endash/src/cas/resolutions_spectral_seq.ts`):
 *   1. Canonical 2-Term Free Resolutions over any `EuclideanDomain<T>` (`Z`, `F_2[x]`, `Q[x]`)
 *      and Multivariate Schreyer Syzygy / Koszul Resolutions over `k[x, y]` (`groebner_syzygy.ts`);
 *   2. Exact Bifunctor Kronecker Total-Hom & Total-Tensor Complexes computing `Ext^n_R(M, N)`
 *      and `Tor_n^R(M, N)` for arbitrary finitely presented modules `M, N` (plus Koszul `Ext^k_{k[x,y]}(k, k)`);
 *   3. Exact Bounded Filtered Cochain Spectral Sequence Solver (`E_0 => E_1 => E_2 => ... => E_∞`
 *      via `Z_r^{p,q} / (Z_{r-1}^{p+1,q-1} + B_r^{p,q})` over `Z`, `F_2`, `Q`), UCSS solver, and
 *      Cellular Atiyah–Hirzebruch Spectral Sequence (AHSS) models on `S^1`, `T^2`, `RP^2`, `CP^2`;
 *   4. Air-tight LCF Kernel `CohomologyCert` (`dOut * dIn = 0`, `dOut * Z = 0`, `Z * RH = dIn`,
 *      `BasisChange(dOut)`, `BasisChange(RH)`) & `.en` tactics **`cas_ext`** and **`cas_spectral_seq`**,
 *      deterministically rejecting forged `d_r ∘ d_r != 0` or wrong invariant factors (`NC-13b` Part 2)!
 *
 * **`0 LOC` TCB delta**; **`0` axioms** (`axiomsUsed.size === 0`).
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { SnfCertificate } from './hnf_snf';
import { DenseMatrix } from './matrix';
import { ModuleClassification, PresentedModule } from './modules_complexes';
import { MultiPoly, MultivariatePolyRing } from './poly';
import { ReifyRingSpec } from './reify_proofs';
import { EuclideanDomain, ExactField } from './rings';
export interface FreeResolution2<T> {
    readonly domain: EuclideanDomain<T>;
    readonly genRank0: number;
    readonly relRank1: number;
    /** Injective `genRank0 x relRank1` presentation matrix `d_1` (`M ≅ coker(d_1)`). */
    readonly d1: DenseMatrix<T>;
    /** Witness `colLift` (`origRels.cols x relRank1`) with `d_1 = R_M * colLift`. */
    readonly colLift: DenseMatrix<T>;
    /** Witness `colBack` (`relRank1 x origRels.cols`) with `R_M = d_1 * colBack`. */
    readonly colBack: DenseMatrix<T>;
    readonly snf: SnfCertificate<T>;
}
/**
 * Construct a canonical short free resolution `0 -> R^{relRank1} --d1--> R^{genRank0} -> M -> 0`
 * over any `EuclideanDomain<T>` (`Z`, `F_p[x]`, `Q[x]`).
 */
export declare function computeFreeResolution2<T>(M: PresentedModule<T>): FreeResolution2<T>;
/** Kronecker tensor product `A ⊗ B` (`(A.rows * B.rows) x (A.cols * B.cols)`). */
export declare function kroneckerProduct<T>(dom: EuclideanDomain<T>, A: DenseMatrix<T>, B: DenseMatrix<T>): DenseMatrix<T>;
export interface CohomologyStepResult<T> {
    readonly domain: EuclideanDomain<T>;
    readonly dIn: DenseMatrix<T>;
    readonly dOut: DenseMatrix<T>;
    /** Kernel basis `Z` (`dOut.cols x zRank`) satisfying `dOut * Z = 0`. */
    readonly cycleBasis: DenseMatrix<T>;
    /** Relation matrix `RH` (`zRank x dIn.cols`) satisfying `Z * RH = dIn`. */
    readonly quotientRelations: DenseMatrix<T>;
    readonly presentedCohomology: PresentedModule<T>;
    readonly classification: ModuleClassification<T>;
    readonly snfOut: SnfCertificate<T>;
    readonly snfH: SnfCertificate<T>;
}
/**
 * Compute exact cohomology `H = ker(dOut) / im(dIn)` (`coker(RH)`) with full SNF witnesses.
 */
export declare function computeCohomologyStep<T>(domain: EuclideanDomain<T>, dIn: DenseMatrix<T>, dOut: DenseMatrix<T>): CohomologyStepResult<T>;
/**
 * Compute `Ext^n_R(M, N)` (`n in Z`) for arbitrary finitely presented modules `M, N`
 * over any PID / `EuclideanDomain<T>` via the total Hom cochain complex
 * `Tot Hom_R([R^{r_M} -> R^{g_M}], [R^{r_N} -> R^{g_N}])`!
 */
export declare function computeExtModule<T>(M: PresentedModule<T>, N: PresentedModule<T>, degree: number): CohomologyStepResult<T>;
/**
 * Compute `Tor_n^R(M, N)` (`n >= 0`) for arbitrary finitely presented modules `M, N`
 * over any PID / `EuclideanDomain<T>` via `Tot(P_*(M) ⊗_R P_*(N))`!
 */
export declare function computeTorModule<T>(M: PresentedModule<T>, N: PresentedModule<T>, degree: number): CohomologyStepResult<T>;
export interface MultivariateKoszulExt2Result<C> {
    readonly ring: MultivariatePolyRing<C>;
    /** `1 x 2` generator matrix `[x, y]`. */
    readonly d1: DenseMatrix<MultiPoly<C>>;
    /** `2 x k` Schreyer syzygy matrix (`[-y; x]` up to scalar) satisfying `d1 * d2 = 0`. */
    readonly d2: DenseMatrix<MultiPoly<C>>;
    /** Cochain differentials after applying `Hom_{k[x,y]}(-, k)` (evaluating at `(0, 0)`). */
    readonly d1StarAtOrigin: DenseMatrix<C>;
    readonly d2StarAtOrigin: DenseMatrix<C>;
    readonly ext0: CohomologyStepResult<C>;
    readonly ext1: CohomologyStepResult<C>;
    readonly ext2: CohomologyStepResult<C>;
}
/**
 * Construct the 2-variable Koszul resolution of `k = k[x, y] / (x, y)` via `syzygyModule`
 * (`src/cas/groebner_syzygy.ts`), verify `d1 * d2 = 0` in `k[x, y]`, and compute
 * `Ext^0_{k[x,y]}(k, k) ≅ k`, `Ext^1_{k[x,y]}(k, k) ≅ k^2`, `Ext^2_{k[x,y]}(k, k) ≅ k`!
 */
export declare function computeKoszulPoly2Ext<C>(field: ExactField<C>): MultivariateKoszulExt2Result<C>;
export interface FilteredBasisGenerator {
    readonly label: string;
    readonly totalDegree: number;
    readonly filtrationP: number;
}
export interface FilteredCochainComplex<T> {
    readonly domain: EuclideanDomain<T>;
    readonly generators: readonly FilteredBasisGenerator[];
    /**
     * Differential matrices `diffs.get(n)` : `dim(C^{n+1}) x dim(C^n)` on the generators
     * sorted in degree `n` and `n + 1`, preserving filtration `d(F^p C^n) ⊆ F^p C^{n+1}`!
     */
    readonly minDegree: number;
    readonly maxDegree: number;
    readonly diffs: ReadonlyMap<number, DenseMatrix<T>>;
}
export interface SpectralPageBidegreeEntry<T> {
    readonly r: number;
    readonly p: number;
    readonly q: number;
    readonly step: CohomologyStepResult<T>;
}
export interface SpectralSequenceSummary<T> {
    readonly pages: ReadonlyMap<string, SpectralPageBidegreeEntry<T>>;
    getEntry(r: number, p: number, q: number): SpectralPageBidegreeEntry<T>;
}
/**
 * Compute exact spectral sequence pages `E_r^{p,q} := Z_r^{p,q} / (Z_{r-1}^{p+1,q-1} + B_r^{p,q})`
 * for any bounded filtered cochain complex over a `EuclideanDomain<T>` (`Z`, `F_2`, `Q`),
 * verifying `d^{n+1} ∘ d^n = 0` and filtration compatibility `d(F^p) ⊆ F^p`!
 */
export declare function computeFilteredSpectralSequence<T>(fc: FilteredCochainComplex<T>, maxPageR: number, pRange: readonly [number, number], qRange: readonly [number, number]): SpectralSequenceSummary<T>;
/** Cellular skeletal filtration of `S^1` (`H^*(S^1; Z)`). */
export declare function buildCircleAhssComplex(): FilteredCochainComplex<bigint>;
/** Cellular skeletal filtration of `T^2 = S^1 × S^1` (`H^*(T^2; Z)`). */
export declare function buildTorusAhssComplex(): FilteredCochainComplex<bigint>;
/** Cellular skeletal filtration of `RP^2` (`d^1 = [2] : Z -> Z`, `H^2(RP^2; Z) = Z/2Z`!). */
export declare function buildRP2AhssComplex(): FilteredCochainComplex<bigint>;
/**
 * 2-Periodic Complex `K`-Theory AHSS on `RP^2` (`KU^*(RP^2)` in degrees `-1, 0, 1`):
 * `π_0(KU) = Z`, `π_1(KU) = 0`, `π_2(KU) = Z` (`q = 0, -1, -2`):
 *   - Total degree `0`: `(p=0, q=0)` (`e0`) and `(p=2, q=-2)` (`β * e2`)
 *   - Total degree `-1`: `(p=1, q=-2)` (`β * e1`), with `d_1 : (1, -2) -> (2, -2)` equal to `·2`!
 *   => `E_2^{0,0} = Z`, `E_2^{2,-2} = Z/2Z`, `KU^0(RP^2) = Z ⊕ Z/2Z`, `KU^{-1}(RP^2) = 0`!
 */
export declare function buildRP2ComplexKTheoryAhss(): FilteredCochainComplex<bigint>;
/** Even-dimensional CW filtration of `CP^2` (`p = 0, 2, 4` => `d_1 = d_2 = d_3 = 0`, `E_1 = E_∞`!). */
export declare function buildCP2AhssComplex(): FilteredCochainComplex<bigint>;
/**
 * Universal Coefficient Spectral Sequence (UCSS) verification helper on `RP^2`:
 * Computes homology `H_k(C_*)`, computes `Hom_Z(H_n, G)` and `Ext^1_Z(H_{n-1}, G)` via
 * `computeExtModule`, and compares with `H^n(Hom_Z(C_*, G))`!
 */
export interface UcssDegreeCheck<T> {
    readonly degree: number;
    readonly homHnG: CohomologyStepResult<T>;
    readonly ext1HnMinus1G: CohomologyStepResult<T>;
    readonly directCohomology: CohomologyStepResult<T>;
}
export declare function computeRP2IntegralUCSS(degree: number): UcssDegreeCheck<bigint>;
/**
 * Install `${ns}.matZero` and `${ns}.CohomologyCert` in an `ElabEnv` (or raw `GlobalEnv`).
 */
export declare function installCohomologyCertDefsWithCallback<T>(ns: string, spec: ReifyRingSpec<T>, defFn: (shortName: string, ty: Term, body: Term) => void): void;
export declare function getCohomologyKernelGlobalEnvFor<T>(spec: ReifyRingSpec<T>): GlobalEnv;
export interface VerifiedCohomologyCertBundle<T> {
    readonly step: CohomologyStepResult<T>;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
}
export declare function buildCohomologyCertWitnessTerm<T>(spec: ReifyRingSpec<T>, pRows: number, mMid: number, kCols: number, zCols: number, dOutTerm: Term, dInTerm: Term, dOutDiagTerm: Term, dHDiagTerm: Term, zTerm: Term, rhTerm: Term, snfOutWitness: {
    readonly U: DenseMatrix<T>;
    readonly UInv: DenseMatrix<T>;
    readonly V: DenseMatrix<T>;
    readonly VInv: DenseMatrix<T>;
}, snfHWitness: {
    readonly U: DenseMatrix<T>;
    readonly UInv: DenseMatrix<T>;
    readonly V: DenseMatrix<T>;
    readonly VInv: DenseMatrix<T>;
}): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
/**
 * Certify a cohomology/spectral-page step `(dIn, dOut)` inside the trusted `endash` kernel
 * (`declareTheorem` -> `checkTerm` + `axiomsUsed.size === 0`), supporting `forgedOverrides`
 * so `NC-13b` Part 2 verifies deterministic kernel rejection of forged `d_r ∘ d_r != 0`,
 * non-cycle `Z`, or wrong `D_H` invariant factors!
 */
export declare function certifyCohomologyStepInKernel<T>(spec: ReifyRingSpec<T>, dIn: DenseMatrix<T>, dOut: DenseMatrix<T>, forgedOverrides?: {
    readonly dIn?: DenseMatrix<T>;
    readonly dOut?: DenseMatrix<T>;
    readonly Z?: DenseMatrix<T>;
    readonly RH?: DenseMatrix<T>;
    readonly dOutDiag?: DenseMatrix<T>;
    readonly dHDiag?: DenseMatrix<T>;
}): VerifiedCohomologyCertBundle<T>;
/**
 * Attach `.en` tactics `cas_ext` and `cas_spectral_seq` to an `ElabEnv`
 * (called both during fresh `Cat.SpectralSeq` elaboration and snapshot hydration!).
 */
export declare function installSpectralSeqTacticsOnly(env: ElabEnv): ElabEnv;
