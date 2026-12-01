/**
 * Phase B5 Multiplicative Graded `Ext` Yoneda-Product Algebra CAS & LCF Proof Bridge
 * (`endash/src/cas/ext_algebra.ts`).
 *
 * Implements constructive chain-map lifting of cocycles across projective resolutions
 * (Lurie *Higher Algebra* §1.1.2.15 & §1.3.2 / Kerodon `017P` / Weibel §2.7) together
 * with an air-tight `0`-axiom LCF kernel certificate (`ExtAlg.YonedaNonzeroCert` &
 * `ExtAlg.YonedaZeroCert`) and `.en` tactic **`cas_ext_mul`**:
 *   1. Solves the exact chain-map lifting equation `d_1 * alpha_1 = alpha_0 * d_2`
 *      over both the dual numbers `R = F_2[x]/(x^2)` (`modX2 = true`) and the bivariate
 *      Koszul polynomial ring `R = F_2[x, y]` (`modX2 = false`);
 *   2. Evaluates the Yoneda cup product cocycle `gamma = aug(beta_0 * alpha_1)` in
 *      `Hom_R(P_2, F_2)`;
 *   3. Certifies either non-vanishing `[gamma] != 0 in Ext^2_R(F_2, F_2)` via a
 *      separating hyperplane column `w` (`aug(d_2) * w = 0` and `gamma * w = [[true]]`)
 *      or vanishing `[gamma] = 0` via an explicit coboundary `u` (`u * aug(d_2) = gamma`);
 *   4. Deterministically rejects forged non-chain-map lifts (`d_1 * alpha_1 != alpha_0 * d_2`)
 *      and forged Yoneda-product classes (`NC-14b` Part 2).
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` Node built-ins** (browser-safe!).
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { DenseMatrix } from './matrix';
/**
 * Normalized polynomial `sum_{i >= 0} c_i(y) * x^i` in `F_2[x, y]` where each
 * `c_i(y)` is a normalized `boolean[]` (`sum_{j >= 0} c_{i,j} * y^j`) with no trailing `false`s,
 * and `Poly2Val` has no trailing empty `[]` coefficients.
 */
export type Poly2Val = readonly (readonly boolean[])[];
export declare function normPoly2(rows: readonly (readonly boolean[])[]): Poly2Val;
export declare const POLY2_ZERO: Poly2Val;
export declare const POLY2_ONE: Poly2Val;
export declare const POLY2_X: Poly2Val;
export declare const POLY2_Y: Poly2Val;
export declare function poly2Add(p: Poly2Val, q: Poly2Val): Poly2Val;
export declare function poly2Mul(modX2: boolean, p: Poly2Val, q: Poly2Val): Poly2Val;
export declare function poly2Eq(p: Poly2Val, q: Poly2Val): boolean;
export declare function poly2Aug(p: Poly2Val): boolean;
export interface Poly2Matrix {
    readonly rows: number;
    readonly cols: number;
    readonly entries: readonly (readonly Poly2Val[])[];
}
export declare function mkPoly2Matrix(rows: number, cols: number, entries: readonly (readonly Poly2Val[])[]): Poly2Matrix;
export declare function poly2MatMul(modX2: boolean, A: Poly2Matrix, B: Poly2Matrix): Poly2Matrix;
export declare function poly2MatEq(A: Poly2Matrix, B: Poly2Matrix): boolean;
export declare function poly2MatIsZero(A: Poly2Matrix): boolean;
export declare function poly2AugMatrix(A: Poly2Matrix): DenseMatrix<bigint>;
export interface YonedaCupInput {
    readonly modX2: boolean;
    readonly r0: number;
    readonly r1: number;
    readonly r2: number;
    readonly d1: Poly2Matrix;
    readonly d2: Poly2Matrix;
    /** Lifted 1-cocycle `alpha_0 : P_1 -> P_0` (`1 x r1` with `r0 = 1`). */
    readonly alpha0: Poly2Matrix;
    /** Lifted 1-cocycle `beta_0 : P_1 -> P_0` (`1 x r1` with `r0 = 1`). */
    readonly beta0: Poly2Matrix;
}
export interface YonedaCupResult {
    readonly input: YonedaCupInput;
    /** Lifted chain map component `alpha_1 : P_2 -> P_1` (`r1 x r2`) with `d_1 * alpha_1 = alpha_0 * d_2`. */
    readonly alpha1: Poly2Matrix;
    /** Yoneda cup cocycle `gamma = aug(beta_0 * alpha_1) : P_2 -> F_2` (`1 x r2`). */
    readonly gamma: DenseMatrix<bigint>;
    readonly isNonzeroClass: boolean;
    /** Present when `isNonzeroClass === true`: `aug(d_2) * w = 0` & `gamma * w = [[1n]]`. */
    readonly separatingColW?: DenseMatrix<bigint>;
    /** Present when `isNonzeroClass === false`: `u * aug(d_2) = gamma`. */
    readonly coboundaryRowU?: DenseMatrix<bigint>;
}
/**
 * Solve `d_1 * alpha_1 = rhs` (`r0 x r1` times `r1 x r2` = `r0 x r2`) over `F_2[x, y]`
 * or `F_2[x]/(x^2)` by bounded monomial-basis expansion over `F_2` (`solveLinearSystem`).
 */
export declare function solvePoly2ChainLift(modX2: boolean, d1: Poly2Matrix, rhs: Poly2Matrix, maxDeg?: number): Poly2Matrix | null;
/**
 * Full constructive Yoneda cup product solver (`[beta] ⌣ [alpha] in Ext^2_R(F_2, F_2)`).
 */
export declare function computeYonedaCupProduct2(input: YonedaCupInput): YonedaCupResult;
/** Benchmark 1: Dual numbers `R = F_2[x]/(x^2)`, generator `v in Ext^1`, `v ⌣ v != 0 in Ext^2`! */
export declare function buildF2DualNumbersYonedaInput(): YonedaCupInput;
/** Benchmark 2: Koszul `R = F_2[x, y]`, generators `e_1 = [1, 0]` and `e_2 = [0, 1]` in `Ext^1`! */
export declare function buildKoszulF2xyYonedaInput(whichBeta: 1 | 2, whichAlpha: 1 | 2): YonedaCupInput;
export declare function reifyPoly2Term(p: Poly2Val): Term;
export declare function reifyPoly2MatrixTerm(M: Poly2Matrix): Term;
export declare function installExtAlgebraDefsWithCallback(defFn: (fullName: string, ty: Term, body: Term) => void): void;
export declare function getExtAlgebraKernelGlobalEnv(): GlobalEnv;
export declare function buildYonedaCupCertWitnessTerm(res: YonedaCupResult): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
/**
 * Certify a Yoneda cup-product step in the trusted `endash` kernel (`declareTheorem` -> `checkTerm`,
 * `0` axioms!), supporting `forgedOverrides` so `NC-14b` Part 2 verifies deterministic kernel rejection
 * of forged non-chain-map cocycle lifts (`d_1 * alpha_1 != alpha_0 * d_2`) and forged cohort classes!
 */
export declare function certifyYonedaCupInKernel(input: YonedaCupInput, forgedOverrides?: {
    readonly alpha1?: Poly2Matrix;
    readonly gamma?: DenseMatrix<bigint>;
    readonly separatingColW?: DenseMatrix<bigint>;
    readonly coboundaryRowU?: DenseMatrix<bigint>;
    readonly forceNonzeroClass?: boolean;
}): {
    readonly solved: YonedaCupResult;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function installExtAlgebraTacticOnly(env: ElabEnv): ElabEnv;
