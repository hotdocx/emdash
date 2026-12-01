/**
 * Phase A5 Browser-Safe Projective Gröbner & Hilbert–Serre CAS Solver + `by cas_hilbert` Tactic
 * (`endash/src/cas/hilbert_proj_ag.ts`, `0` Node built-ins, `0` `src/stdlib/*` imports, `0` `any` casts).
 *
 * Computes exact reduced `degrevlex` Gröbner bases over `Q[x_0, ..., x_{n-1}]`, clears rational
 * denominators to exact `BigInt` certificates (`D_L * G = L_Z * F`, `D_B * F = B_Z * G`, and
 * Buchberger S-polynomial standard representations `D_S * S_Z(g_i, g_j) = sum_k q_k * g_k` with
 * strict `degrevlex` quotient bounds), computes exact graded Hilbert functions `HF_{S/I}(d)` and
 * exact **Hilbert–Serre binomial polynomials** `HP_{S/I}(d) = sum_{k=0}^{dim X} c_k * C(d, k)`,
 * and constructs packed zero-redex LCF witness terms verified by `GradedAlg.HilbertCert`!
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
import { Monomial } from './poly';
export interface IntPolyTerm {
    readonly coeff: bigint;
    readonly exp: readonly number[];
}
export type IntSparsePoly = readonly IntPolyTerm[];
export interface IntSPairWitness {
    readonly denomS: number;
    readonly quotients: readonly IntSparsePoly[];
}
export interface ProjectiveHilbertResult {
    readonly nVars: number;
    /** Canonical descending `degrevlex` homogeneous input generators. */
    readonly canonGens: readonly IntSparsePoly[];
    /** Primitive positive-LC reduced `degrevlex` Gröbner basis over `Z[x_0, ..., x_{n-1}]`. */
    readonly gbBasis: readonly IntSparsePoly[];
    readonly denomL: number;
    readonly liftMat: readonly (readonly IntSparsePoly[])[];
    readonly denomB: number;
    readonly backMat: readonly (readonly IntSparsePoly[])[];
    /** Triangular S-pair witness rows (`sPairRows[i]` has length `|G| - 1 - i` for `j = i+1 .. |G|-1`, plus `[]` at `s - 1`? Wait: exact length `|G|`, where `sPairRows[i]` pairs `g_i` with `g_{i+1..s-1}`). */
    readonly sPairRows: readonly (readonly IntSPairWitness[])[];
    readonly leadingMonomials: readonly Monomial[];
    readonly hfValues: readonly number[];
    /** Exact integer binomial-basis coefficients `[c_0, ..., c_{projDim}]` of `HP_{S/I}(d) = ∑ c_k C(d, k)`. */
    readonly hpBinomCoeffs: readonly bigint[];
    readonly projDim: number;
    readonly projDeg: number;
    readonly arithGenus: bigint;
}
export interface ForgedHilbertOverrides {
    readonly gens?: readonly IntSparsePoly[];
    readonly gbBasis?: readonly IntSparsePoly[];
    readonly denomL?: number;
    readonly liftMat?: readonly (readonly IntSparsePoly[])[];
    readonly denomB?: number;
    readonly backMat?: readonly (readonly IntSparsePoly[])[];
    readonly sPairRows?: readonly (readonly IntSPairWitness[])[];
    readonly hfValues?: readonly number[];
    readonly hpBinomCoeffs?: readonly bigint[];
    readonly projDim?: number;
    readonly projDeg?: number;
    readonly arithGenus?: bigint;
}
export declare function evalExactHilbertFnByIncExc(nVars: number, lms: readonly Monomial[], d: number): number;
export declare function computeProjectiveHilbertCertData(nVars: number, rawGens: readonly IntSparsePoly[], hfPrefixLen?: number): ProjectiveHilbertResult;
export declare function reifySignedIntTerm(z: bigint): Term;
export declare function reifyNatListTerm(xs: readonly number[]): Term;
export declare function reifyIntListTerm(xs: readonly bigint[]): Term;
export declare function reifyIntSparsePolyTerm(p: IntSparsePoly): Term;
export declare function reifyIntSparsePolyListTerm(ps: readonly IntSparsePoly[]): Term;
export declare function reifyIntSparsePolyMatTerm(mat: readonly (readonly IntSparsePoly[])[]): Term;
export declare function reifySPairRowsTerm(rows: readonly (readonly IntSPairWitness[])[]): Term;
export declare function mkHilbertWitnessDataTupleType(): Term;
export declare function packHilbertWitnessTupleTerm(gbBasisT: Term, denomLT: Term, liftMatT: Term, denomBT: Term, backMatT: Term, sPairRowsT: Term): Term;
export declare function buildHilbertCertWitnessTerm(solved: ProjectiveHilbertResult, overrides?: ForgedHilbertOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function buildProjPlaneP2Gens(): {
    readonly nVars: number;
    readonly gens: readonly IntSparsePoly[];
};
export declare function buildSmoothConicP2Gens(): {
    readonly nVars: number;
    readonly gens: readonly IntSparsePoly[];
};
export declare function buildEllipticCubicP2Gens(): {
    readonly nVars: number;
    readonly gens: readonly IntSparsePoly[];
};
export declare function buildTwistedCubicP3Gens(): {
    readonly nVars: number;
    readonly gens: readonly IntSparsePoly[];
};
export declare function buildBezoutConicLineP2Gens(): {
    readonly nVars: number;
    readonly gens: readonly IntSparsePoly[];
};
export declare function buildBlowupA2ReesGens(): {
    readonly nVars: number;
    readonly gens: readonly IntSparsePoly[];
};
export declare function installHilbertAgTacticsOnly(env: ElabEnv): ElabEnv;
