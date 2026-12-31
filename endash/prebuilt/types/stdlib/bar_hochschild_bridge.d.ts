/**
 * Phase M5 Standard Library Bridge (`BarHH` / `${ns}.{HochschildCert,BarTorCert}` in `Cat.SpectralSeq`):
 *
 * Installs the `0`-axiom LCF trusted-kernel definitions for `AlgAssocUnital`, `BarModuleLaws`,
 * `hochschildDiff`, `barDiff`, `HochschildCert`, and `BarTorCert` across `F2Field`, `IntRing`,
 * and `RatRing`, pre-certifies canonical étale vs. singular Hochschild & two-sided Bar theorems,
 * and exposes `certifyHochschildInKernel` / `certifyBarTorInKernel` (`NC-15b` Part 3).
 *
 * Kept in `src/stdlib/` so `dist/endash-browser.js` stays `< 190 KiB` gzipped while hydrating
 * `${ns}.{HochschildCert,BarTorCert}` via `VerifiedStdlibBundleCache` (`dist/endash-stdlib-pack.js`).
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { BarTorResult, FiniteAlgebra, HochschildHomologyResult, LeftFiniteModule, RightFiniteModule } from '../cas/bar_hochschild';
import { DenseMatrix } from '../cas/matrix';
import { ReifyRingSpec } from '../cas/reify_proofs';
export declare function installBarHochschildDefsWithCallback<T>(ns: string, spec: ReifyRingSpec<T>, defFn: (shortName: string, ty: Term, body: Term) => void): void;
export declare function getBarHochschildKernelGlobalEnvFor<T>(spec: ReifyRingSpec<T>): GlobalEnv;
export declare function certifyHochschildInKernel<T>(spec: ReifyRingSpec<T>, alg: FiniteAlgebra<T>, degree: number, forgedOverrides?: {
    readonly skipCasLawCheck?: boolean;
    readonly baseValidAlg?: FiniteAlgebra<T>;
    readonly leftMats?: readonly DenseMatrix<T>[];
    readonly zCols?: number;
    readonly zBasis?: DenseMatrix<T>;
    readonly zLeftInv?: DenseMatrix<T>;
    readonly rhMat?: DenseMatrix<T>;
    readonly dOutDiag?: DenseMatrix<T>;
    readonly dHDiag?: DenseMatrix<T>;
}): {
    readonly solved: HochschildHomologyResult<T>;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function certifyBarTorInKernel<T>(spec: ReifyRingSpec<T>, alg: FiniteAlgebra<T>, M: RightFiniteModule<T>, N: LeftFiniteModule<T>, degree: number, forgedOverrides?: {
    readonly skipCasLawCheck?: boolean;
    readonly baseValidAlg?: FiniteAlgebra<T>;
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
    readonly solved: BarTorResult<T>;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function installBarHochschildBridge(env: ElabEnv): ElabEnv;
