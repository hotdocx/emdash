/**
 * Phase D5 LCF-Certified Symbolic Polynomial Jacobian, Kähler Differentials `Ω^1_{B/R}`,
 * Naive Cotangent Complex `L_{B/R}`, Leibniz Derivations, & HKR Comparison CAS + Tactic Engine
 * (`endash/src/cas/cotangent_deformation.ts`).
 *
 * Implements:
 *   1. Exact multivariate polynomial presentations `B = R[x_1,...,x_n]/(f_1,...,f_m)` and
 *      symbolic partial differentiation `∂f_k / ∂x_j` over any `EuclideanDomain<T>` (`F_2`, `Z`, `Q`);
 *   2. Evaluation at a commutative unital associative `R`-algebra point `(d, leftMats, genRows)`
 *      verifying relation annihilation `f_k(\bar{x}_1,...,\bar{x}_n) = 0` and constructing the
 *      exact `(n * d) x (m * d)` Conormal-to-Kähler Jacobian differential
 *      `d_{L} : A^{\oplus m} -> A^{\oplus n}`;
 *   3. Saturated SNF homology certificates `CotangentCert` for `H_0(L_{B/R}) = Ω^1_{B/R}` (`deg = 0`)
 *      and `H_1(L_{B/R})` (`deg = 1`), plus `DerivationCert` verifying `D(1) = 0` and the matrix
 *      Leibniz rule `D(a * b) = a · D(b) + b · D(a)`;
 *   4. `.en` tactic **`by cas_cotangent`** solving `{F2Field,IntRing,RatRing}.{CotangentCert,DerivationCert}`.
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` Node built-ins** (browser-safe!).
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
import { FiniteAlgebra, LeftFiniteModule } from './bar_hochschild';
import { DenseMatrix } from './matrix';
import { ReifyRingSpec } from './reify_proofs';
import { CohomologyStepResult } from './resolutions_spectral_seq';
import { EuclideanDomain } from './rings';
export interface CotangentMonomial<T> {
    readonly coeff: T;
    readonly exps: readonly number[];
}
export interface CotangentPoly<T> {
    readonly nVars: number;
    readonly terms: readonly CotangentMonomial<T>[];
}
export declare function mkCotangentPoly<T>(dom: EuclideanDomain<T>, nVars: number, rawTerms: readonly CotangentMonomial<T>[]): CotangentPoly<T>;
export declare function natScaleRingElem<T>(dom: EuclideanDomain<T>, k: number, c: T): T;
/** Symbolic formal partial derivative `∂f / ∂x_{varIdx}`. */
export declare function cotangentPolyPartial<T>(dom: EuclideanDomain<T>, poly: CotangentPoly<T>, varIdx: number): CotangentPoly<T>;
/** Symbolic `nVars x mRels` polynomial Jacobian transpose `(∂f_k / ∂x_j)_{0 <= j < nVars, 0 <= k < mRels}`. */
export declare function computeSymbolicJacobian<T>(dom: EuclideanDomain<T>, nVars: number, relations: readonly CotangentPoly<T>[]): readonly (readonly CotangentPoly<T>[])[];
export interface CotangentPresentation<T> {
    readonly alg: FiniteAlgebra<T>;
    readonly nVars: number;
    readonly mRels: number;
    /** `nVars x d` matrix whose row `j` gives the coordinates of `\bar{x}_j \in A` in basis `e_0=1, ..., e_{d-1}`. */
    readonly genRows: DenseMatrix<T>;
    /** Raw exponent tables `relExps[k][t][j]` matching the kernel representation `List (List (List Nat))`. */
    readonly relExps: readonly (readonly (readonly number[])[])[];
    /** `mRels`-row coefficient jagged/matrix `relCoeffs[k][t]` matching kernel `Mat`. */
    readonly relCoeffs: readonly (readonly T[])[];
}
export interface CotangentHomologyResult<T> {
    readonly pres: CotangentPresentation<T>;
    readonly degree: 0 | 1;
    readonly jacobianMat: DenseMatrix<T>;
    readonly dOut: DenseMatrix<T>;
    readonly dIn: DenseMatrix<T>;
    readonly step: CohomologyStepResult<T>;
    readonly zLeftInv: DenseMatrix<T>;
}
export declare function verifyCommutativeFiniteAlgebra<T>(alg: FiniteAlgebra<T>): void;
export declare function linCombAlgebraMat<T>(alg: FiniteAlgebra<T>, rowCoords: readonly T[]): DenseMatrix<T>;
export declare function matPowSquare<T>(dom: EuclideanDomain<T>, d: number, M: DenseMatrix<T>, e: number): DenseMatrix<T>;
export declare function evalMonomialInAlg<T>(alg: FiniteAlgebra<T>, nVars: number, genRows: DenseMatrix<T>, coeff: T, exps: readonly number[]): DenseMatrix<T>;
export declare function evalPolyInAlg<T>(alg: FiniteAlgebra<T>, nVars: number, genRows: DenseMatrix<T>, expList: readonly (readonly number[])[], coeffRow: readonly T[]): DenseMatrix<T>;
export declare function evalPartialInAlg<T>(alg: FiniteAlgebra<T>, nVars: number, genRows: DenseMatrix<T>, expList: readonly (readonly number[])[], coeffRow: readonly T[], varIdx: number): DenseMatrix<T>;
export declare function assembleJacobianBlockMat<T>(pres: CotangentPresentation<T>): DenseMatrix<T>;
export declare function verifyCotangentPresentation<T>(pres: CotangentPresentation<T>): void;
export declare function computeCotangentHomology<T>(pres: CotangentPresentation<T>, degree: 0 | 1, opts?: {
    readonly skipLawCheck?: boolean;
}): CotangentHomologyResult<T>;
export declare function verifyDerivationOperator<T>(alg: FiniteAlgebra<T>, modM: LeftFiniteModule<T>, derMat: DenseMatrix<T>): void;
/** Étale separable idempotent algebra `B = R[e]/(e^2 - e) ≅ R × R` (`d = 2, n = 1, m = 1`). */
export declare function buildEtaleIdempotentCotangentPresentation<T>(dom: EuclideanDomain<T>): CotangentPresentation<T>;
/** Smooth Laurent hyperbola `B = R[x, y]/(x * y - 1)` pulled back to the smooth `R`-point `(x, y) = (1, 1)`. */
export declare function buildSmoothLaurentPointCotangentPresentation<T>(dom: EuclideanDomain<T>): CotangentPresentation<T>;
/** Singular dual numbers algebra `B = R[x]/(x^2)` (`d = 2, n = 1, m = 1`). */
export declare function buildDualNumbersCotangentPresentation<T>(dom: EuclideanDomain<T>): CotangentPresentation<T>;
export declare function reifyRelExpsTerm(relExps: readonly (readonly (readonly number[])[])[]): Term;
export declare function reifyRelCoeffsTerm<T>(spec: ReifyRingSpec<T>, relCoeffs: readonly (readonly T[])[]): Term;
export declare function buildCotangentCertWitnessTerm<T>(spec: ReifyRingSpec<T>, res: CotangentHomologyResult<T>, overrides?: {
    readonly leftMats?: readonly DenseMatrix<T>[];
    readonly genRows?: DenseMatrix<T>;
    readonly relExps?: readonly (readonly (readonly number[])[])[];
    readonly relCoeffs?: readonly (readonly T[])[];
    readonly zCols?: number;
    readonly zBasis?: DenseMatrix<T>;
    readonly zLeftInv?: DenseMatrix<T>;
    readonly rhMat?: DenseMatrix<T>;
    readonly dOutDiag?: DenseMatrix<T>;
    readonly dHDiag?: DenseMatrix<T>;
}): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function buildDerivationCertWitnessTerm<T>(spec: ReifyRingSpec<T>, alg: FiniteAlgebra<T>, modM: LeftFiniteModule<T>, derMat: DenseMatrix<T>): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function installCotangentTacticsOnly(env: ElabEnv): ElabEnv;
