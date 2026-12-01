/**
 * Phase M5 LCF-Certified Two-Sided Bar Resolution, Derived Relative Tensor `Tor^A_*`,
 * & Cyclic Hochschild Homology `HH_*(A)` CAS + Tactic Engine (`endash/src/cas/bar_hochschild.ts`).
 *
 * Implements normalized two-sided Bar complexes `B_*(M, A, N)` (Lurie *Higher Algebra* §4.4.2 & §5.2.2,
 * Kerodon `01BA`) and normalized cyclic Hochschild complexes `\bar{C}_*(A, A)` (*Higher Algebra* §5.3.3,
 * Stacks `09PF`, Loday §1.1.14) over arbitrary exact `EuclideanDomain<T>` rings (`F_2`, `Z`, `Q`),
 * witness reification into `${ns}.BarTorCert` & `${ns}.HochschildCert`, and `.en` tactics
 * **`cas_bar_tor`** and **`cas_hochschild`**.
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` Node built-ins** (browser-safe!).
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
import { DenseMatrix } from './matrix';
import { EuclideanDomain } from './rings';
import { ReifyRingSpec } from './reify_proofs';
import { CohomologyStepResult } from './resolutions_spectral_seq';
export interface FiniteAlgebra<T> {
    readonly domain: EuclideanDomain<T>;
    /** Rank `d >= 1` over `R`; basis `e_0 = 1_A`, `e_1 .. e_{d-1}` span `\bar{A} = A / (R * 1_A)`. */
    readonly dim: number;
    /** Left-multiplication matrices `L_a` (`d x d`): column `b` of `L_a` is `e_a * e_b`. */
    readonly leftMats: readonly DenseMatrix<T>[];
    /** Right-multiplication matrices `R_b` (`d x d`): column `a` of `R_b` is `e_a * e_b`. */
    readonly rightMats: readonly DenseMatrix<T>[];
}
export interface RightFiniteModule<T> {
    readonly domain: EuclideanDomain<T>;
    readonly algDim: number;
    readonly rank: number;
    /** Right action matrices `\rho_a` (`r_M x r_M`): column `m` of `\rho_a` is `e_m * e_a`. */
    readonly actRight: readonly DenseMatrix<T>[];
}
export interface LeftFiniteModule<T> {
    readonly domain: EuclideanDomain<T>;
    readonly algDim: number;
    readonly rank: number;
    /** Left action matrices `\lambda_a` (`r_N x r_N`): column `n` of `\lambda_a` is `e_a * f_n`. */
    readonly actLeft: readonly DenseMatrix<T>[];
}
export declare function deriveRightMatsFromLeft<T>(dom: EuclideanDomain<T>, dim: number, leftMats: readonly DenseMatrix<T>[]): readonly DenseMatrix<T>[];
export declare function verifyFiniteAlgebraLaws<T>(alg: FiniteAlgebra<T>): void;
export declare function mkFiniteAlgebra<T>(dom: EuclideanDomain<T>, dim: number, leftMats: readonly DenseMatrix<T>[], opts?: {
    readonly skipVerify?: boolean;
}): FiniteAlgebra<T>;
export declare function verifyRightModuleLaws<T>(alg: FiniteAlgebra<T>, mod: RightFiniteModule<T>): void;
export declare function verifyLeftModuleLaws<T>(alg: FiniteAlgebra<T>, mod: LeftFiniteModule<T>): void;
export declare function computeBarDifferential<T>(alg: FiniteAlgebra<T>, M: RightFiniteModule<T>, N: LeftFiniteModule<T>, deg: number): DenseMatrix<T>;
export declare function computeHochschildDifferential<T>(alg: FiniteAlgebra<T>, deg: number): DenseMatrix<T>;
export interface BarTorResult<T> {
    readonly alg: FiniteAlgebra<T>;
    readonly M: RightFiniteModule<T>;
    readonly N: LeftFiniteModule<T>;
    readonly degree: number;
    readonly step: CohomologyStepResult<T>;
    readonly zLeftInv: DenseMatrix<T>;
}
export declare function computeBarTor<T>(alg: FiniteAlgebra<T>, M: RightFiniteModule<T>, N: LeftFiniteModule<T>, degree: number, opts?: {
    readonly skipLawCheck?: boolean;
}): BarTorResult<T>;
export interface HochschildHomologyResult<T> {
    readonly alg: FiniteAlgebra<T>;
    readonly degree: number;
    readonly step: CohomologyStepResult<T>;
    readonly zLeftInv: DenseMatrix<T>;
}
export declare function computeHochschildHomology<T>(alg: FiniteAlgebra<T>, degree: number, opts?: {
    readonly skipLawCheck?: boolean;
}): HochschildHomologyResult<T>;
export declare function buildEtaleProductAlgebra<T>(dom: EuclideanDomain<T>): FiniteAlgebra<T>;
export declare function buildDualNumbersAlgebra<T>(dom: EuclideanDomain<T>): FiniteAlgebra<T>;
export declare function buildCyclic2GroupAlgebra<T>(dom: EuclideanDomain<T>): FiniteAlgebra<T>;
export declare function buildRank1ModulePair<T>(dom: EuclideanDomain<T>, scalarOnGen1: T): {
    readonly right: RightFiniteModule<T>;
    readonly left: LeftFiniteModule<T>;
};
export declare function buildNonAssociative3DAlgebra<T>(dom: EuclideanDomain<T>): FiniteAlgebra<T>;
export declare function reifyMatListForSpecNs<T>(spec: ReifyRingSpec<T>, mats: readonly DenseMatrix<T>[]): Term;
export declare function buildHochschildCertWitnessTerm<T>(spec: ReifyRingSpec<T>, res: HochschildHomologyResult<T>, overrides?: {
    readonly leftMats?: readonly DenseMatrix<T>[];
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
export declare function buildBarTorCertWitnessTerm<T>(spec: ReifyRingSpec<T>, res: BarTorResult<T>, overrides?: {
    readonly leftMats?: readonly DenseMatrix<T>[];
    readonly actRight?: readonly DenseMatrix<T>[];
    readonly actLeft?: readonly DenseMatrix<T>[];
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
export declare function installBarHochschildTacticsOnly(env: ElabEnv): ElabEnv;
