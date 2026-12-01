/**
 * Phase W5 Browser-Safe Grothendieck–Lefschetz Frobenius Trace, Elliptic Zeta
 * Polynomials `P_1(t) = 1 - a_p t + p t^2`, & Lagrange 4-Square Hasse–Weil Certifier
 * (`endash/src/cas/lefschetz_weil.ts`, `0` Node built-ins, `0` `src/stdlib/*` imports, `0` `any` casts).
 *
 * Certifies general projective Weierstrass cubics `E / F_p`:
 *   `Y^2 Z + a_1 X Y Z + a_3 Y Z^2 = X^3 + a_2 X^2 Z + a_4 X Z^2 + a_6 Z^3`
 * (`coeffs = [a1, a2, a3, a4, a6]`, valid in ALL characteristics `p >= 2`, including `p = 2` and `p = 3`!),
 * verifying inside `src/check.ts` (`WeilAlg.WeilTraceCert p coeffs [N1, N2, ap]`):
 *   1. `p` is prime (`p >= 2`), `len(coeffs) == 5`, and `len(summary) == 3`;
 *   2. **Geometric Smoothness over `F_p^{alg}`**: Tate's universal Weierstrass discriminant
 *      `Δ(a_1, a_2, a_3, a_4, a_6)` satisfies `disc * discInv == 1 + p * qDisc` (rejecting
 *      singular nodal and cuspidal cubics!);
 *   3. **Genuine Quadratic Field Extension `F_{p^2} = F_p[α]/(α^2 + c_1 α + c_0)`**:
 *      `z^2 + c_1 z + c_0 == r_z + p * q_z` with `1 <= r_z < p` for all `z ∈ 0..p-1`;
 *   4. **Exact Base & Quadratic Point Counts (`0` Neutral `natMod` Quotient Witnesses)**:
 *      `N_1 = |E(F_p)|` and `N_2 = |E(F_{p^2})|` (direct constant-field enumeration for `p = 2`,
 *      and `O(p^2)` division-free quotient-witness Euler/Vieta fiber certificates for odd `p >= 3`
 *      with `η^{(p^2 - 1)/2} = (p - 1, 0)`);
 *   5. **Grothendieck–Lefschetz Trace & Quadratic Newton Recurrence**:
 *      `a_p + N_1 == p + 1` and `N_2 + |a_p|^2 == (p + 1)^2`;
 *   6. **Deligne / Hasse–Weil Riemann Hypothesis (`|a_p| <= 2√p`)**:
 *      Lagrange four-square identity `|a_p|^2 + s_0^2 + s_1^2 + s_2^2 + s_3^2 == 4 p`!
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
import { ProofState } from '../elab/tactics';
export type WeierstrassCoeffs = readonly [bigint, bigint, bigint, bigint, bigint];
export type NatPair = readonly [number, number];
export interface Fp2PowStepWitness {
    readonly bit: boolean;
    readonly nextAcc: NatPair;
    readonly qAcc: NatPair;
    readonly nextCur: NatPair;
    readonly qCur: NatPair;
}
export interface Fp2FiberQuotWitness {
    readonly x2: NatPair;
    readonly qX2: NatPair;
    readonly dx: NatPair;
    readonly qDx: NatPair;
    readonly isSquare: boolean;
    readonly u: NatPair;
    readonly uSq: NatPair;
    readonly qUSq: NatPair;
    readonly qEtaUSq: NatPair;
}
export interface WeilCertResult {
    readonly p: number;
    readonly coeffs: WeierstrassCoeffs;
    readonly N1: number;
    readonly N2: number;
    readonly ap: bigint;
    readonly discModP: number;
    readonly discInv: number;
    readonly qDisc: number;
    readonly c1: number;
    readonly negC1: number;
    readonly c0: number;
    readonly negC0: number;
    readonly quadNonRootWits: readonly NatPair[];
    readonly eta: NatPair;
    readonly powSteps: readonly Fp2PowStepWitness[];
    readonly fp2FiberWitnesses: readonly Fp2FiberQuotWitness[];
    readonly lagrangeSquares: readonly [number, number, number, number];
    /** `[N1, N2, ap]` */
    readonly summary: readonly [bigint, bigint, bigint];
}
export interface ForgedWeilOverrides {
    readonly p?: number;
    readonly coeffs?: readonly bigint[];
    readonly summary?: readonly bigint[];
    readonly discInv?: number;
    readonly qDisc?: number;
    readonly c1?: number;
    readonly c0?: number;
    readonly lagrangeSquares?: readonly [number, number, number, number];
}
/**
 * Tate's universal Weierstrass discriminant `Δ(a_1, a_2, a_3, a_4, a_6)` over `Z`,
 * valid in ALL characteristics `p >= 2` (including `p = 2` and `p = 3`).
 */
export declare function computeTateDiscriminant(coeffs: WeierstrassCoeffs): bigint;
export declare function computeWeilTraceCertData(p: number, coeffsInput: readonly (number | bigint)[]): WeilCertResult;
/**
 * `(discInv, (qDisc, (c1, (negC1, (c0, (negC0, (quadWits, (eta, (powSteps, (fiberWits, sq4))))))))))`
 */
export declare function mkWeilWitnessDataTupleType(): Term;
export declare function buildWeilTraceCertWitnessTerm(solved: WeilCertResult, overrides?: ForgedWeilOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function trySolveWeilTraceGoal(state: ProofState): boolean;
export declare function installLefschetzTacticsOnly(env: ElabEnv): ElabEnv;
/** `p = 2`: Supersingular `E_2 : y^2 + y = x^3` (`[0, 0, 1, 0, 0]`, `N_1 = 3, N_2 = 9, a_2 = 0`). */
export declare function buildEllipticF2SupersingularWeilSpec(): {
    readonly p: number;
    readonly coeffs: WeierstrassCoeffs;
};
/** `p = 3`: Gauss CM `E_3 : y^2 = x^3 - x` (`[0, 0, 0, -1, 0]`, `N_1 = 4, N_2 = 16, a_3 = 0`). */
export declare function buildEllipticF3GaussWeilSpec(): {
    readonly p: number;
    readonly coeffs: WeierstrassCoeffs;
};
/** `p = 5`: Ordinary `E_5 : y^2 = x^3 + x + 1` (`[0, 0, 0, 1, 1]`, `N_1 = 9, N_2 = 27, a_5 = -3`). */
export declare function buildEllipticF5OrdinaryWeilSpec(): {
    readonly p: number;
    readonly coeffs: WeierstrassCoeffs;
};
/** `p = 7`: Eisenstein CM `E_7 : y^2 = x^3 + 2` (`[0, 0, 0, 0, 2]`, `N_1 = 9, N_2 = 63, a_7 = -1`). */
export declare function buildEllipticF7EisensteinWeilSpec(): {
    readonly p: number;
    readonly coeffs: WeierstrassCoeffs;
};
