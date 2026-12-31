/**
 * Wave 15 Standard Library Bridge (`SmithAlg` in `Cat.SpectralSeq`):
 *   - Part 1 (Phase N2): `SmithAlg.SmithDvrCert` (`by cas_smith`)
 *   - Part 2 (Phase N3): `SmithAlg.ResultantLteCert` (`by cas_resultant`)
 *   - Part 3 (Phase N4): `SmithAlg.GaussGrowthCert` (`by cas_gauss`)
 *
 * `0` let-redexes, `0` axioms, `0 LOC` TCB delta.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { ForgedGaussGrowthOverrides, ForgedResultantLteOverrides, ForgedSmithDvrOverrides, GaussGrowthCertResult, ResultantLteCertResult, SmithDvrCertResult } from '../cas/smith_resultant_gauss';
export declare function installSmithResultantGaussDefsWithCallback(defFn: (fullName: string, ty: Term, body: Term) => void): void;
export declare function getSmithResultantGaussKernelGlobalEnv(): GlobalEnv;
export declare function installSmithResultantGaussBridge(env: ElabEnv): ElabEnv;
export declare function certifySmithDvrInKernel(n: number, p: number, matFlat: readonly (number | bigint)[], theoremName?: string, overrides?: ForgedSmithDvrOverrides): {
    readonly solved: SmithDvrCertResult;
    readonly checkedEnv: GlobalEnv;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function certifyResultantLteInKernel(fCoeffs: readonly (number | bigint)[], gCoeffs: readonly (number | bigint)[], lteSpec: readonly number[], theoremName?: string, overrides?: ForgedResultantLteOverrides): {
    readonly solved: ResultantLteCertResult;
    readonly checkedEnv: GlobalEnv;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function certifyGaussGrowthInKernel(gaussSpec: readonly number[], zeroSumVec: readonly (number | bigint)[], thickComponents: readonly (number | bigint)[], winSpec: readonly number[], theoremName?: string, overrides?: ForgedGaussGrowthOverrides): {
    readonly solved: GaussGrowthCertResult;
    readonly checkedEnv: GlobalEnv;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
