/**
 * Phase H3 Typed CAS (Part 3): Immutable Dense & Block Matrices over any
 * `ExactRing<T>` + Bird's Division-Free Exact Determinant (`endash/src/cas/matrix.ts`).
 *
 * Strict Isolation & Soundness Discipline:
 *   - 0 external npm dependencies, 0 `any` casts, 0 floating-point operations.
 *   - Bird (2011) O(n^4) division-free determinant works over EVERY commutative
 *     `ExactRing<T>` (Z, Q, F_p, K[x], R[x_1,...,x_d]).
 */
import { ExactRing } from './rings';
export interface DenseMatrix<T> {
    readonly ring: ExactRing<T>;
    readonly rows: number;
    readonly cols: number;
    readonly entries: readonly (readonly T[])[];
}
export declare function mkMatrix<T>(ring: ExactRing<T>, rows: number, cols: number, entries: readonly (readonly T[])[]): DenseMatrix<T>;
export declare function zeroMatrix<T>(ring: ExactRing<T>, rows: number, cols: number): DenseMatrix<T>;
export declare function identityMatrix<T>(ring: ExactRing<T>, n: number): DenseMatrix<T>;
export declare function diagMatrix<T>(ring: ExactRing<T>, rows: number, cols: number, diag: readonly T[]): DenseMatrix<T>;
export declare function fromBigIntMatrix<T>(ring: ExactRing<T>, rows: number, cols: number, data: readonly (readonly bigint[])[]): DenseMatrix<T>;
export declare function colVector<T>(ring: ExactRing<T>, col: readonly T[]): DenseMatrix<T>;
export declare function rowVector<T>(ring: ExactRing<T>, row: readonly T[]): DenseMatrix<T>;
export declare function matGet<T>(M: DenseMatrix<T>, r: number, c: number): T;
export declare function matGetCol<T>(M: DenseMatrix<T>, c: number): T[];
export declare function matFromCols<T>(ring: ExactRing<T>, rows: number, cols: readonly (readonly T[])[]): DenseMatrix<T>;
export declare function matEq<T>(A: DenseMatrix<T>, B: DenseMatrix<T>): boolean;
export declare function isZeroMatrix<T>(M: DenseMatrix<T>): boolean;
export declare function isIdentityMatrix<T>(M: DenseMatrix<T>): boolean;
export declare function matAdd<T>(A: DenseMatrix<T>, B: DenseMatrix<T>): DenseMatrix<T>;
export declare function matSub<T>(A: DenseMatrix<T>, B: DenseMatrix<T>): DenseMatrix<T>;
export declare function matNeg<T>(A: DenseMatrix<T>): DenseMatrix<T>;
export declare function matScale<T>(s: T, A: DenseMatrix<T>): DenseMatrix<T>;
export declare function matMul<T>(A: DenseMatrix<T>, B: DenseMatrix<T>): DenseMatrix<T>;
export declare function matTranspose<T>(A: DenseMatrix<T>): DenseMatrix<T>;
export declare function hstack<T>(A: DenseMatrix<T>, B: DenseMatrix<T>): DenseMatrix<T>;
export declare function vstack<T>(A: DenseMatrix<T>, B: DenseMatrix<T>): DenseMatrix<T>;
export declare function blockDiag<T>(A: DenseMatrix<T>, B: DenseMatrix<T>): DenseMatrix<T>;
export declare function submatrix<T>(A: DenseMatrix<T>, r0: number, r1: number, c0: number, c1: number): DenseMatrix<T>;
/**
 * Bird (2011) O(n^4) division-free determinant over ANY commutative `ExactRing<T>`.
 */
export declare function matDet<T>(A: DenseMatrix<T>): T;
export declare function isUnimodularPair<T>(U: DenseMatrix<T>, UInv: DenseMatrix<T>): boolean;
export declare function formatMatrix<T>(M: DenseMatrix<T>): string;
