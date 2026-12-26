/**
 * Phase H5 Proof–CAS Bridge & Custom `.en` Tactics (`endash/src/cas/reify_proofs.ts`):
 *
 * Connects the untrusted zero-dependency `BigInt` Typed CAS (`endash/src/cas/*`)
 * to the trusted `endash` kernel (`checkTerm` / `declareTheorem`) across an
 * air-tight LCF certificate boundary:
 *   1. CAS computes unimodular SNF matrices `(U, UInv, D, V, VInv)` and LES/Snake
 *      lifts heuristically in fast V8 `BigInt` arithmetic;
 *   2. `reify_proofs.ts` reifies those matrices into explicit `endash` `Term`s
 *      paired with `refl` equations (`U*UInv = I`, `V*VInv = I`, `U*M*V = D`);
 *   3. `checkTerm` verifies every equation by NbE conversion with **0 axioms** —
 *      and deterministically rejects any forged certificate (`NC-10b`)!
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { ProofState } from '../elab/tactics';
import { Value } from '../value';
import { SnfCertificate } from './hnf_snf';
import { DenseMatrix } from './matrix';
import { UniPoly } from './poly';
import { BigRat, EuclideanDomain } from './rings';
export interface ReifyRingSpec<T> {
    readonly ns: string;
    readonly domain: EuclideanDomain<T>;
    readonly carrierG: Term;
    readonly zeroTerm: Term;
    readonly oneTerm: Term;
    readonly addFn: Term;
    readonly mulFn: Term;
    reifyElem(x: T): Term;
    extractElem?(v: Value): T | null;
}
export declare function extractNatVal(rawV: Value, session?: ProofState['session']): number | null;
export declare function extractIntVal(rawV: Value, session?: ProofState['session']): bigint | null;
export declare function extractListVals(rawV: Value, session?: ProofState['session']): Value[] | null;
export declare function extractBoolVal(rawV: Value): boolean | null;
export declare const IntReifySpec: ReifyRingSpec<bigint>;
export declare const F2FieldDomain: import("./rings").ExactField<bigint>;
export declare const F2FieldReifySpec: ReifyRingSpec<bigint>;
export declare const F2PolyDomain: import("./poly").UnivariatePolyRing<bigint>;
export declare const F2PolyReifySpec: ReifyRingSpec<UniPoly<bigint>>;
export declare const QPolyDomain: import("./poly").UnivariatePolyRing<BigRat>;
export declare function reifyRatTerm(r: BigRat): Term;
/**
 * Sigma-free canonical rational carrier `RatBox := List Int` (`[num, inl(den - 1)]`):
 * Avoiding Sigma (`Int × Nat`) prevents judgmental Sigma η-duplication (`fst`/`snd`)
 * during symbolic `convGrpd` on matrix certificates, keeping `RatRing.BasisChange` O(k) (`< 250 ms`)!
 */
export declare const ratBoxCarrierG: Term;
export declare function reifyRatBoxTerm(r: BigRat): Term;
export declare const RatFieldReifySpec: ReifyRingSpec<BigRat>;
export declare const QPolyReifySpec: ReifyRingSpec<UniPoly<BigRat>>;
export declare function reifyMatrix<T>(spec: ReifyRingSpec<T>, M: DenseMatrix<T>): Term;
export declare function extractMatrixFromVal<T>(spec: ReifyRingSpec<T>, rows: number, cols: number, v: Value): DenseMatrix<T> | null;
export declare function getCasKernelGlobalEnvFor<T>(spec: ReifyRingSpec<T>): GlobalEnv;
export declare function getCasKernelGlobalEnv(): GlobalEnv;
export declare function buildBasisChangeWitnessTerm<T>(spec: ReifyRingSpec<T>, m: number, n: number, mTerm: Term, dTerm: Term, uTerm: Term, uInvTerm: Term, vTerm: Term, vInvTerm: Term): MatrixProof & {
    readonly lawsType: Term;
    readonly lawsProof: Term;
};
export type BasisWitness<T> = Pick<SnfCertificate<T>, 'U' | 'UInv' | 'V' | 'VInv' | 'D'>;
export interface MatrixProof {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
}
export interface VerifiedBasisChange<T> {
    readonly domain: string;
    readonly input: DenseMatrix<T>;
    readonly witness: BasisWitness<T>;
    readonly equations: MatrixProof;
    readonly shapes: MatrixProof;
}
export interface VerifiedSnfProofBundle<T> {
    readonly basis: VerifiedBasisChange<T>;
    readonly snf: SnfCertificate<T>;
    readonly diagonal: MatrixProof;
    readonly rank: MatrixProof;
    readonly normalization: MatrixProof;
    readonly divisibility: MatrixProof;
}
export declare function verifyBasisChange<T>(spec: ReifyRingSpec<T>, matrix: DenseMatrix<T>, candidate: BasisWitness<T>): VerifiedBasisChange<T>;
export declare function verifySmithWitness<T>(spec: ReifyRingSpec<T>, matrix: DenseMatrix<T>, candidate: SnfCertificate<T>): VerifiedSnfProofBundle<T>;
export declare function certifySnfInKernel<T>(spec: ReifyRingSpec<T>, M: DenseMatrix<T>): VerifiedSnfProofBundle<T>;
/**
 * Verify in the trusted `endash` kernel that `dPrev * dCurr = 0` (`NC-10b` rejects `d o d' != 0`!).
 */
export declare function certifyChainZeroInKernel<T>(spec: ReifyRingSpec<T>, dPrev: DenseMatrix<T>, dCurr: DenseMatrix<T>): {
    readonly tyTerm: Term;
    readonly proofTerm: Term;
};
/**
 * Verify a cycle-lift witness `[A | R_dst] * stackedLift = target` inside the trusted `endash` kernel!
 * (`NC-10b` deterministically rejects any forged lift `stackedLift`!)
 */
export declare function certifyLinearLiftInKernel<T>(spec: ReifyRingSpec<T>, augMatrix: DenseMatrix<T>, target: DenseMatrix<T>, forgedWitness?: DenseMatrix<T>): {
    readonly tyTerm: Term;
    readonly proofTerm: Term;
};
export declare function trySolveBasisChangeGoalWithSpec<T>(state: ProofState, spec: ReifyRingSpec<T>): boolean;
export declare function installCasBridgeAndTactics(env: ElabEnv): ElabEnv;
/**
 * Attach custom JS tactic handlers (`cas_matrix_eq`, `cas_basis_change`, `cas_homology`)
 * to an `ElabEnv` (used both during fresh elaboration and when hydrating
 * `Algebra.CAS` / `Algebra.Geometry` from a verified Core snapshot!).
 */
export declare function installCasTacticsOnly(env: ElabEnv): ElabEnv;
