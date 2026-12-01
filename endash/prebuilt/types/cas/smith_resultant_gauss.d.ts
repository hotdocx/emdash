/**
 * Wave 15 Unified Browser-Safe LCF CAS Certifiers (`endash/src/cas/smith_resultant_gauss.ts`):
 *   - Part 1 (Phase N2): Constructive Smith Normal Form & p-adic DVR Cokernel Lengths (`by cas_smith`, `SmithAlg.SmithDvrCert`)
 *   - Part 2 (Phase N3): Sylvester Resultants, Bezout Cofactors, & Odd-Prime LTE (`by cas_resultant`, `SmithAlg.ResultantLteCert`)
 *   - Part 3 (Phase N4): Finite Fourier–Gauss Duality, 4-Character Translate Mean, & `SizeWindows` (`by cas_gauss`, `SmithAlg.GaussGrowthCert`)
 *
 * `0` Node built-ins, `0` `src/stdlib/*` imports, `0` `any` casts.
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
import { ProofState } from '../elab/tactics';
export interface SmithDvrCertResult {
    readonly n: number;
    readonly p: number;
    readonly matFlat: readonly bigint[];
    readonly uFlat: readonly bigint[];
    readonly uInvFlat: readonly bigint[];
    readonly vFlat: readonly bigint[];
    readonly vInvFlat: readonly bigint[];
    readonly invFactors: readonly number[];
    readonly divQuots: readonly number[];
    readonly valExps: readonly number[];
    readonly valUnits: readonly number[];
    readonly detUnit: number;
    readonly rank: number;
    readonly absDet: number;
    readonly cokerLenAtP: number;
    readonly cokerSummary: readonly [number, number, number];
}
export interface ForgedSmithDvrOverrides {
    readonly p?: number;
    readonly matFlat?: readonly bigint[];
    readonly uFlat?: readonly bigint[];
    readonly uInvFlat?: readonly bigint[];
    readonly vFlat?: readonly bigint[];
    readonly vInvFlat?: readonly bigint[];
    readonly invFactors?: readonly number[];
    readonly divQuots?: readonly number[];
    readonly valExps?: readonly number[];
    readonly valUnits?: readonly number[];
    readonly detUnit?: number;
    readonly cokerSummary?: readonly number[];
}
export declare function computeSmithDvrCertData(n: number, p: number, matFlatInput: readonly (number | bigint)[]): SmithDvrCertResult;
export declare function mkSmithWitnessDataTupleType(): Term;
export declare function buildSmithDvrCertWitnessTerm(solved: SmithDvrCertResult, overrides?: ForgedSmithDvrOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function trySolveSmithGoal(state: ProofState): boolean;
export interface ResultantLteCertResult {
    readonly fCoeffs: readonly bigint[];
    readonly gCoeffs: readonly bigint[];
    readonly degF: number;
    readonly degG: number;
    readonly lteSpec: readonly [number, number, number];
    readonly uCoeffs: readonly bigint[];
    readonly vCoeffs: readonly bigint[];
    readonly sUFlat: readonly bigint[];
    readonly sUInvFlat: readonly bigint[];
    readonly sVFlat: readonly bigint[];
    readonly sVInvFlat: readonly bigint[];
    readonly sDiag: readonly number[];
    readonly lteUnits: readonly [number, number, number, number, number];
    readonly resVal: bigint;
    readonly valResAtP: number;
    readonly valLteAtP: number;
    readonly summary: readonly [bigint, bigint, bigint];
}
export interface ForgedResultantLteOverrides {
    readonly lteSpec?: readonly number[];
    readonly uCoeffs?: readonly bigint[];
    readonly vCoeffs?: readonly bigint[];
    readonly sUFlat?: readonly bigint[];
    readonly sDiag?: readonly number[];
    readonly lteUnits?: readonly number[];
    readonly summary?: readonly bigint[];
}
export declare function computeResultantLteCertData(fCoeffsInput: readonly (number | bigint)[], gCoeffsInput: readonly (number | bigint)[], lteSpecInput: readonly number[]): ResultantLteCertResult;
export declare function mkResultantWitnessDataTupleType(): Term;
export declare function buildResultantLteCertWitnessTerm(solved: ResultantLteCertResult, overrides?: ForgedResultantLteOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function trySolveResultantGoal(state: ProofState): boolean;
export interface GaussGrowthCertResult {
    readonly p: number;
    readonly psiCoeff: number;
    readonly zeroSumVec: readonly bigint[];
    readonly thickComponents: readonly [bigint, bigint, bigint, bigint];
    readonly winSpec: readonly [number, number, number];
    readonly invTable: readonly number[];
    readonly kLowerSlack: number;
    readonly kUpperSlack: number;
    readonly scaledVec0: bigint;
    readonly fourGSig: bigint;
    readonly winLower: bigint;
    readonly summary: readonly [bigint, bigint, bigint];
}
export interface ForgedGaussGrowthOverrides {
    readonly gaussSpec?: readonly number[];
    readonly zeroSumVec?: readonly bigint[];
    readonly winSpec?: readonly number[];
    readonly invTable?: readonly number[];
    readonly kLowerSlack?: number;
    readonly kUpperSlack?: number;
    readonly summary?: readonly bigint[];
}
export declare function computeGaussGrowthCertData(gaussSpecInput: readonly number[], zeroSumVecInput: readonly (number | bigint)[], thickInput: readonly (number | bigint)[], winSpecInput: readonly number[]): GaussGrowthCertResult;
export declare function mkGaussWitnessDataTupleType(): Term;
export declare function buildGaussGrowthCertWitnessTerm(solved: GaussGrowthCertResult, overrides?: ForgedGaussGrowthOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function trySolveGaussGoal(state: ProofState): boolean;
export declare function installSmithResultantGaussTacticsOnly(env: ElabEnv): ElabEnv;
export declare function buildSmith2x2Torsion2And6At2Spec(): {
    readonly n: number;
    readonly p: number;
    readonly matFlat: readonly bigint[];
};
export declare function buildSmith2x2Diag4And6To2And12At2Spec(): {
    readonly n: number;
    readonly p: number;
    readonly matFlat: readonly bigint[];
};
export declare function buildSmith3x3Torsion3And15At3Spec(): {
    readonly n: number;
    readonly p: number;
    readonly matFlat: readonly bigint[];
};
export declare function buildResultantQuadLinP3Spec(): {
    readonly fCoeffs: readonly bigint[];
    readonly gCoeffs: readonly bigint[];
    readonly lteSpec: readonly [number, number, number];
};
export declare function buildResultantQuadLinP5Spec(): {
    readonly fCoeffs: readonly bigint[];
    readonly gCoeffs: readonly bigint[];
    readonly lteSpec: readonly [number, number, number];
};
export declare function buildResultantTwoQuadsP7Spec(): {
    readonly fCoeffs: readonly bigint[];
    readonly gCoeffs: readonly bigint[];
    readonly lteSpec: readonly [number, number, number];
};
export declare function buildGaussF3Psi1Spec(): {
    readonly gaussSpec: readonly [number, number];
    readonly zeroSumVec: readonly bigint[];
    readonly thick: readonly [bigint, bigint, bigint, bigint];
    readonly winSpec: readonly [number, number, number];
};
export declare function buildGaussF5Psi2Spec(): {
    readonly gaussSpec: readonly [number, number];
    readonly zeroSumVec: readonly bigint[];
    readonly thick: readonly [bigint, bigint, bigint, bigint];
    readonly winSpec: readonly [number, number, number];
};
export declare function buildGaussF7Psi3Spec(): {
    readonly gaussSpec: readonly [number, number];
    readonly zeroSumVec: readonly bigint[];
    readonly thick: readonly [bigint, bigint, bigint, bigint];
    readonly winSpec: readonly [number, number, number];
};
