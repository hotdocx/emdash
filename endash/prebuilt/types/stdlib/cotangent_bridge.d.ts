/**
 * Phase D5 Standard Library Bridge (`Cotangent` / `${ns}.{CotangentCert,DerivationCert}` in `Cat.SpectralSeq`):
 *
 * Installs the `0`-axiom LCF trusted-kernel definitions for polynomial evaluation, formal partial
 * differentiation, Conormal-to-Kähler Jacobian differentials `cotangentDiff`, `CotangentCert`,
 * and `DerivationCert` across `F2Field`, `IntRing`, and `RatRing`, pre-certifies canonical
 * étale (`R[e]/(e^2 - e)`), smooth Laurent (`R[x,y]/(xy - 1)`), and singular (`R[x]/(x^2)`)
 * cotangent homology theorems (including `Ω^1_{Z[x]/(x^2)/Z} ≅ Z ⊕ Z/2Z` matching Wave 8 HKR!),
 * and exposes `certifyCotangentInKernel` / `certifyDerivationInKernel` (`NC-16b` Part 3).
 *
 * Kept in `src/stdlib/` so `dist/endash-browser.js` stays `< 190 KiB` gzipped while hydrating
 * via `VerifiedStdlibBundleCache` (`dist/endash-stdlib-pack.js`).
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { FiniteAlgebra, LeftFiniteModule } from '../cas/bar_hochschild';
import { CotangentHomologyResult, CotangentPresentation } from '../cas/cotangent_deformation';
import { DenseMatrix } from '../cas/matrix';
import { ReifyRingSpec } from '../cas/reify_proofs';
export declare function installCotangentDefsWithCallback<T>(ns: string, spec: ReifyRingSpec<T>, defFn: (shortName: string, ty: Term, body: Term) => void): void;
export declare function getCotangentKernelGlobalEnvFor<T>(spec: ReifyRingSpec<T>): GlobalEnv;
export declare function certifyCotangentInKernel<T>(spec: ReifyRingSpec<T>, pres: CotangentPresentation<T>, degree: 0 | 1, forgedOverrides?: {
    readonly skipCasLawCheck?: boolean;
    readonly baseValidPres?: CotangentPresentation<T>;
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
    readonly solved: CotangentHomologyResult<T>;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function certifyDerivationInKernel<T>(spec: ReifyRingSpec<T>, alg: FiniteAlgebra<T>, modM: LeftFiniteModule<T>, derMat: DenseMatrix<T>, opts?: {
    readonly skipCasLawCheck?: boolean;
}): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function installCotangentBridge(env: ElabEnv): ElabEnv;
