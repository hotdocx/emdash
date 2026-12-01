/**
 * Phase H3 Typed CAS (Part 4): Certificate-Producing Hermite Normal Form (HNF),
 * Smith Normal Form (SNF), Linear System Solver, & Free-Module Kernel Basis
 * over ANY `EuclideanDomain<T>` (`Z`, `Q`, `F_p`, `Q[x]`, `F_p[x]`)
 * (`endash/src/cas/hnf_snf.ts`).
 *
 * Every normal-form routine maintains BOTH unimodular transformation matrices
 * AND their exact unimodular inverses (`U * UInv = I`, `V * VInv = I`) via
 * closed-form 2x2 Bézout steps, and self-verifies all certificates before returning!
 */
import { DenseMatrix } from './matrix';
import { EuclideanDomain } from './rings';
export interface HnfCertificate<T> {
    readonly U: DenseMatrix<T>;
    readonly UInv: DenseMatrix<T>;
    readonly H: DenseMatrix<T>;
    readonly pivotCols: readonly number[];
    readonly rank: number;
}
export interface SnfCertificate<T> {
    readonly U: DenseMatrix<T>;
    readonly UInv: DenseMatrix<T>;
    readonly D: DenseMatrix<T>;
    readonly V: DenseMatrix<T>;
    readonly VInv: DenseMatrix<T>;
    readonly invariantFactors: readonly T[];
    /** Witness `divWitnesses[i]` such that `invariantFactors[i + 1] = divWitnesses[i] * invariantFactors[i]`. */
    readonly divWitnesses: readonly T[];
    readonly rank: number;
}
export interface FreeKernelCertificate<T> {
    /** Basis columns `K` (`n x nullity`) such that `M * K = 0`. */
    readonly basis: DenseMatrix<T>;
    /** Retraction `KPlus` (`nullity x n`) such that `KPlus * K = I_nullity`. */
    readonly retraction: DenseMatrix<T>;
    readonly nullity: number;
}
export declare function hermiteNormalForm<T>(domain: EuclideanDomain<T>, M: DenseMatrix<T>): HnfCertificate<T>;
export declare function smithNormalForm<T>(domain: EuclideanDomain<T>, M: DenseMatrix<T>): SnfCertificate<T>;
/**
 * Exact free basis `K` (`n x (n - rank)`) of `ker(M)` over any Euclidean integral domain,
 * together with split left-inverse `retraction * basis = I`!
 */
export declare function kernelFromSnf<T>(M: DenseMatrix<T>, snf: SnfCertificate<T>): FreeKernelCertificate<T>;
/**
 * Exact matrix linear solver: finds `X` (`n x k`) with `A * X = B`, or returns `null` if
 * no solution exists over `domain`.
 */
export declare function solveLinearSystem<T>(domain: EuclideanDomain<T>, A: DenseMatrix<T>, B: DenseMatrix<T>): DenseMatrix<T> | null;
