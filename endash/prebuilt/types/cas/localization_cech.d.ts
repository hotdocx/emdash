/**
 * Phase G5 Typed CAS (Geometry & Cohomology): Exact Ring/Module Localization `R[f^-1]`,
 * Varying-Ring Simplicial Čech Cochain Engine (`d^{p+1} o d^p = 0`), & LCF-Certified
 * Twisting-Sheaf Cohomology `H^i(P^1_k, O(n))` with Serre Duality & Riemann–Roch
 * (`endash/src/cas/localization_cech.ts`).
 *
 * Strict Isolation & Soundness Discipline:
 *   - 0 external npm runtime dependencies; 0 floating-point operations.
 *   - Lives 100% outside the trusted `endash` kernel (`0 LOC` TCB delta!).
 *   - Every twisting-sheaf cohomology computation reifies its SNF witness into the
 *     trusted `endash` kernel (`declareTheorem` / `checkTerm`, `axiomsUsed === 0`),
 *     deterministically rejecting any non-unit specialization or tampered certificate (`NC-11b`)!
 */
import { FreeKernelCertificate, SnfCertificate } from './hnf_snf';
import { DenseMatrix } from './matrix';
import { ReifyRingSpec, VerifiedSnfProofBundle, certifySnfInKernel } from './reify_proofs';
import { BigRat, ExactField, ExactRing } from './rings';
/** Canonical formal fraction `num / denom^exp` (`exp >= 0`) in `R[denom^-1]`. */
export interface LocFrac<T> {
    readonly num: T;
    readonly exp: number;
}
export interface LocalizedRing<T> extends ExactRing<LocFrac<T>> {
    readonly baseRing: ExactRing<T>;
    readonly denom: T;
    readonly isDegenerateZero: boolean;
    /** Canonical localization map `iota_f : R -> R[f^-1]`, `r |-> r / f^0`. */
    embed(r: T): LocFrac<T>;
    /** Canonical inverse `f^-1 = 1 / f^1` satisfying `embed(denom) * invGen = 1`. */
    readonly invGen: LocFrac<T>;
    /** Construct `num / denom^exp` (`exp >= 0`). */
    frac(num: T, exp: number): LocFrac<T>;
    /** Exact power `denom^k` in `baseRing` (`k >= 0`). */
    denomPow(k: number): T;
}
/**
 * Construct the exact localized commutative domain/ring `R[f^-1]` over `baseRing`
 * (assumed cancellation/torsion-free for `f != 0`, e.g. `Z`, `K[x]`, `K[x_1, ..., x_n]`;
 * if `f == 0`, `R[0^-1]` collapses to the degenerate zero ring matching `D(0)`!).
 */
export declare function mkLocalizedRing<T>(baseRing: ExactRing<T>, denom: T, exactDivFn?: (a: T, b: T) => T | null): LocalizedRing<T>;
/**
 * Universal Property of Localization (`LocUniv`, Chapter 22 & 24):
 * Given a ring homomorphism `phi : R -> S` and a candidate inverse `invWitness` for `phi(f)`,
 * verifies `phi(f) * invWitness == 1_S` and `invWitness * phi(f) == 1_S` (**throwing
 * `EndashCasError('NON_UNIT', ...)` on non-units — `NC-11b` Part 2!**), and returns the
 * unique ring homomorphism `phiBar : R[f^-1] -> S` with `phiBar o iota_f = phi`.
 */
export declare function liftLocalizedHom<T, S>(locRing: LocalizedRing<T>, targetRing: ExactRing<S>, phi: (r: T) => S, invWitness: S): (x: LocFrac<T>) => S;
export type SimplexBit = 'skip' | 'keep';
export interface CechPatch<T> {
    /** Strictly increasing indices `(i_0 < ... < i_p)` in `{0, ..., m - 1}`. */
    readonly indices: readonly number[];
    /** Key `"i_0,...,i_p"`. */
    readonly key: string;
    /** Exact `SimplexFaceCode(p + 1, m)` word (`'keep'` at `i in indices`, `'skip'` otherwise). */
    readonly faceCodeWord: readonly SimplexBit[];
    /** Overlap denominator `f_{i_0} * ... * f_{i_p}`. */
    readonly denom: T;
    /** Localized coordinate ring `R[(f_{i_0} * ... * f_{i_p})^-1]`. */
    readonly ring: LocalizedRing<T>;
}
export interface CechCochain<T> {
    readonly degree: number;
    /** Component in `patch.ring` keyed by `patch.key`. */
    readonly values: Readonly<Record<string, LocFrac<T>>>;
}
export interface SimplicialCancellationPair<T> {
    /** Target `(p + 3)`-tuple key `K = (k_0 < ... < k_{p+2})`. */
    readonly targetSimplexKey: string;
    /** Source `(p + 1)`-tuple key `K_{hat a, b}` reached by omitting both `a` and `b`. */
    readonly sourceSimplexKey: string;
    /** Simplicial omission positions `0 <= a < b <= p + 2` (`delta_b o delta_a = delta_a o delta_{b-1}`). */
    readonly a: number;
    readonly b: number;
    readonly signFirstBThenA: 1 | -1;
    readonly signFirstAThenBMinus1: 1 | -1;
    readonly termFirstBThenA: LocFrac<T>;
    readonly termFirstAThenBMinus1: LocFrac<T>;
    readonly cancelsToZero: boolean;
}
export interface CechDSquaredVerification<T> {
    readonly degree: number;
    readonly dCochain: CechCochain<T>;
    readonly ddCochain: CechCochain<T>;
    readonly isAllZero: boolean;
    readonly cancellationPairs: readonly SimplicialCancellationPair<T>[];
}
export interface AffineCechComplex<T> {
    readonly baseRing: ExactRing<T>;
    readonly coverGens: readonly T[];
    readonly numOpens: number;
    patchesAtDegree(p: number): readonly CechPatch<T>[];
    patchByKey(key: string): CechPatch<T>;
    /** Restriction homomorphism `rho^{I}_{J} : R_I -> R_J` when `I` is a subset of `J`. */
    restrict(fromKey: string, toKey: string, val: LocFrac<T>): LocFrac<T>;
    zeroCochain(p: number): CechCochain<T>;
    cochainEq(a: CechCochain<T>, b: CechCochain<T>): boolean;
    isZeroCochain(c: CechCochain<T>): boolean;
    /** Alternating simplicial Čech coboundary `d^p : C^p(U, O) -> C^{p+1}(U, O)`. */
    coboundary(p: number, c: CechCochain<T>): CechCochain<T>;
}
export declare function mkAffineCechComplex<T>(baseRing: ExactRing<T>, coverGens: readonly T[], exactDivFn?: (a: T, b: T) => T | null): AffineCechComplex<T>;
/**
 * Evaluate `d^{p+1}(d^p c)` AND record every simplicial repeated-face cancellation pair
 * `(a < b)` (`delta_b o delta_a = delta_a o delta_{b-1}` with opposite signs `(-1)^{a+b}` vs `-(-1)^{a+b}`)!
 */
export declare function verifyCechDSquaredZero<T>(complex: AffineCechComplex<T>, p: number, cochain: CechCochain<T>): CechDSquaredVerification<T>;
/**
 * Verify that `c0` is a genuine Čech 0-cocycle (`d^0 c0 == 0` on every pairwise overlap `U_i cap U_j`),
 * throwing `EndashCasError('NOT_EXACT_AT_DEGREE', ...)` if any overlap disagrees (`NC-11b` Part 2!).
 */
export declare function checkCechZeroCocycle<T>(complex: AffineCechComplex<T>, c0: CechCochain<T>): CechCochain<T>;
/**
 * Affine Sheaf Gluing via Partition of Unity (`sum_i u_i * f_i = 1_R`, e.g. `x + (1 - x) = 1`):
 * For any verified 0-cocycle `c0 = (r_i / f_i^{e_i})`, raises the partition of unity to an
 * exponent `sum_i g_i * f_i^E = 1_R` (`E >= max_i e_i`), reconstructs the unique global section
 * `s = sum_i g_i * r_i * f_i^{E - e_i} in R`, and verifies `iota_i(s) == c0_i` on every open `D(f_i)`!
 */
export declare function glueAffineZeroCocycleWithPartition<T>(complex: AffineCechComplex<T>, c0: CechCochain<T>, partitionCoeffs: readonly T[]): T;
export interface P1TwistingCechMatrix<K> {
    readonly twist: number;
    readonly minLaurentExp: number;
    readonly maxLaurentExp: number;
    readonly degChart0: number;
    readonly degChart1: number;
    /** Laurent exponents `[E_min, ..., E_max]` indexing rows of `d0Matrix`. */
    readonly rowLaurentExponents: readonly number[];
    /** Column labels `['t^0', ..., 't^{d0}', 'u^0', ..., 'u^{d1}']`. */
    readonly colBasisLabels: readonly string[];
    /** Exact Čech coboundary `d^0_n(p_0(t), p_1(u)) = t^n * p_1(t^-1) - p_0(t)`. */
    readonly d0Matrix: DenseMatrix<K>;
}
export interface P1CohomologySectionRep<K> {
    /** Coefficients `[a_0, ..., a_{d0}]` of `p_0(t) = sum_a a_a t^a` on `U_0`. */
    readonly chart0Coeffs: readonly K[];
    /** Coefficients `[b_0, ..., b_{d1}]` of `p_1(u) = sum_b b_b u^b` on `U_1`. */
    readonly chart1Coeffs: readonly K[];
}
export interface CertifiedP1TwistingCohomology<K> {
    readonly fieldName: string;
    readonly twist: number;
    readonly cechBlock: P1TwistingCechMatrix<K>;
    readonly snf: SnfCertificate<K>;
    readonly kernelCert: FreeKernelCertificate<K>;
    /**Trusted `endash` kernel SNF proof bundle (`declareTheorem`, `axiomsUsed === 0`!). */
    readonly kernelSnfBundle: VerifiedSnfProofBundle<K>;
    readonly dimH0: number;
    readonly dimH1: number;
    readonly eulerCharacteristic: number;
    /** Basis of `H^0(P^1_k, O(n))` as glued pairs `(p_0(t), p_1(u))`. */
    readonly h0Basis: readonly P1CohomologySectionRep<K>[];
    /** Basis of `H^1(P^1_k, O(n)) = coker(d^0_n)` as Laurent cocycles on `U_0 cap U_1` (`exp -> coeff`). */
    readonly h1LaurentCocycles: readonly Readonly<Record<number, K>>[];
}
/**
 * Build the exact finite-dimensional Čech coboundary matrix `d^0_n` for `O_{P^1_k}(n)`
 * over `U_0 = Spec k[t]`, `U_1 = Spec k[u]` (`u = t^-1`, `d^0_n(p_0, p_1) = t^n p_1(t^-1) - p_0(t)`).
 *
 * Exactness of the window `[E_min, E_max] = [min(0, n) - 1, max(0, n) + 1]`:
 *   - For `e > max(0, n)`, only `-p_0(t)` hits `t^e` (bijective on `e > max(0, n)`);
 *   - For `e < min(0, n)`, only `+t^n p_1(t^-1)` hits `t^e` (bijective on `e < min(0, n)`);
 *   - Hence `ker(d^0_n)` and `coker(d^0_n)` are 100% isomorphic to this `(E_max - E_min + 1)`-row block!
 */
export declare function buildP1TwistingCechMatrix<K>(field: ExactField<K>, twist: number): P1TwistingCechMatrix<K>;
/**
 * Compute `H^0(P^1_k, O(n))` and `H^1(P^1_k, O(n))` AND **verify the SNF witness inside
 * the trusted `endash` kernel (`declareTheorem`, `axiomsUsed === 0`)**!
 */
export declare function computeAndCertifyP1TwistingCohomology<K>(spec: ReifyRingSpec<K>, field: ExactField<K>, twist: number, forgedOverrides?: {
    readonly U?: DenseMatrix<K>;
    readonly UInv?: DenseMatrix<K>;
    readonly D?: DenseMatrix<K>;
    readonly V?: DenseMatrix<K>;
    readonly VInv?: DenseMatrix<K>;
}): CertifiedP1TwistingCohomology<K>;
export declare function computeAndCertifyP1TwistingCohomologyQ(twist: number, forgedOverrides?: Parameters<typeof certifySnfInKernel<BigRat>>[2]): CertifiedP1TwistingCohomology<BigRat>;
export declare function computeAndCertifyP1TwistingCohomologyF2(twist: number, forgedOverrides?: Parameters<typeof certifySnfInKernel<bigint>>[2]): CertifiedP1TwistingCohomology<bigint>;
export interface P1SerreDualityAuditRow {
    readonly n: number;
    readonly dualTwist: number;
    readonly dimH0_n: number;
    readonly dimH1_n: number;
    readonly dimH0_dual: number;
    readonly dimH1_dual: number;
    readonly eulerChar: number;
    readonly serreH0EqDualH1: boolean;
    readonly serreH1EqDualH0: boolean;
    readonly riemannRochHolds: boolean;
}
/**
 * Certify `O_{P^1_k}(n)` AND its Serre-dual partner `O_{P^1_k}(-n - 2)` inside the trusted
 * `endash` kernel across every `n in twists`, verifying both Serre duality
 * (`dim H^0(O(n)) = dim H^1(O(-n - 2))`, `dim H^1(O(n)) = dim H^0(O(-n - 2))`)
 * and Riemann–Roch (`chi(O(n)) = n + 1`)!
 */
export declare function verifyP1SerreDualityAndRiemannRoch<K>(spec: ReifyRingSpec<K>, field: ExactField<K>, twists?: readonly number[]): {
    readonly resultsByTwist: ReadonlyMap<number, CertifiedP1TwistingCohomology<K>>;
    readonly rows: readonly P1SerreDualityAuditRow[];
    readonly allVerified: boolean;
};
