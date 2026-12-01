/**
 * Phase W2 Browser-Safe Kassel–Loday Mixed Complexes, Cyclic / Negative / Periodic
 * Homology (`HC, HC^-, HP`), Goodwillie Nilpotent Invariance, & `by cas_cyclic` Tactic
 * (`endash/src/cas/cyclic_homology.ts`, `0` Node built-ins, `0` `src/stdlib/*` imports, `0` `any` casts).
 *
 * Certifies truncated 3-stage mixed complexes `(M_0, M_1, M_2; b_1, b_2; B_0, B_1)` over BOTH
 * characteristic `0` (`charMod = 0`, exact `Q` via unimodular `Z`-SNF witnesses) and prime
 * characteristic `p >= 2` (`charMod = p`, exact `GL(F_p)` Gauss–Jordan witnesses), verifying
 * inside `src/check.ts` (`CyclicAlg.CyclicCert`):
 *   1. Matrix shapes `b1 : m0 x m1`, `b2 : m1 x m2`, `B0 : m1 x m0`, `B1 : m2 x m1`, and
 *      6-tuple `ranks = [hh0, hh1, hc0, hc1, hpEven, hpOdd]`;
 *   2. Field characteristic validity (`charMod = 0` or `charMod >= 2` prime);
 *   3. All 5 Kassel–Loday mixed-complex identities:
 *        - `b1 * b2 == 0` (`b^2 = 0`),
 *        - `B1 * B0 == 0` (`B^2 = 0`),
 *        - `b1 * B0 == 0` (degree-0 anti-commutation),
 *        - `B1 * b2 == 0` (truncated degree-2 anti-commutation),
 *        - `B0 * b1 + b2 * B1 == 0` (degree-1 anti-commutation `b B + B b = 0`!);
 *   4. Exact invertible left/right change-of-basis matrices diagonalizing:
 *        - `b1` (`m0 x m1`) to rank `r_b1`,
 *        - `b2` (`m1 x m2`) to rank `r_b2`,
 *        - `D_even = [B0 | b2]` (`m1 x (m0 + m2)`) to rank `r_ev`,
 *        - `D_odd  = [[b1]; [B1]]` (`(m0 + m2) x m1`) to rank `r_od`;
 *   5. Simultaneous homology & cyclic / periodic rank equations:
 *        - `hh0 + r_b1 = m0`, `hh1 + r_b1 + r_b2 = m1`,
 *        - `hc0 = hh0`,       `hc1 + r_b1 + r_ev = m1`,
 *        - `hpEven + r_ev + r_od = m0 + m2`, `hpOdd + r_od + r_ev = m1`!
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
import { DeRhamRankWitness, IntMatrix2D } from './derham_hkr';
export interface CyclicCertResult {
    readonly charMod: number;
    readonly m0: number;
    readonly m1: number;
    readonly m2: number;
    readonly b1: IntMatrix2D;
    readonly b2: IntMatrix2D;
    readonly B0: IntMatrix2D;
    readonly B1: IntMatrix2D;
    readonly rkB1: DeRhamRankWitness;
    readonly rkB2: DeRhamRankWitness;
    readonly rkEven: DeRhamRankWitness;
    readonly rkOdd: DeRhamRankWitness;
    /** `[hh0, hh1, hc0, hc1, hpEven, hpOdd]` */
    readonly ranks: readonly [number, number, number, number, number, number];
}
export interface ForgedCyclicOverrides {
    readonly charMod?: number;
    readonly m0?: number;
    readonly m1?: number;
    readonly m2?: number;
    readonly b1?: IntMatrix2D;
    readonly b2?: IntMatrix2D;
    readonly B0?: IntMatrix2D;
    readonly B1?: IntMatrix2D;
    readonly ranks?: readonly number[];
    readonly rkB1?: Partial<DeRhamRankWitness>;
    readonly rkB2?: Partial<DeRhamRankWitness>;
    readonly rkEven?: Partial<DeRhamRankWitness>;
    readonly rkOdd?: Partial<DeRhamRankWitness>;
}
export declare function computeCyclicCertData(charMod: number, m0: number, m1: number, m2: number, b1: IntMatrix2D, b2: IntMatrix2D, B0: IntMatrix2D, B1: IntMatrix2D): CyclicCertResult;
export declare function mkSingleRankWitnessTupleType(): Term;
export declare function mkCyclicWitnessDataTupleType(): Term;
export declare function buildCyclicCertWitnessTerm(solved: CyclicCertResult, overrides?: ForgedCyclicOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export interface CyclicMixedComplexSpec {
    readonly charMod: number;
    readonly m0: number;
    readonly m1: number;
    readonly m2: number;
    readonly b1: IntMatrix2D;
    readonly b2: IntMatrix2D;
    readonly B0: IntMatrix2D;
    readonly B1: IntMatrix2D;
}
/** 1. Base field `Q`: `[hh0, hh1, hc0, hc1, hpEven, hpOdd] = [1, 0, 1, 0, 1, 0]`. */
export declare function buildBaseFieldRatCyclicSpec(): CyclicMixedComplexSpec;
/**
 * 2. Characteristic-0 Dual Numbers `Q[x]/(x^2)` on normalized chains `M_0 = {1, x}`,
 *    `M_1 = {1⊗x, x⊗x}`, `M_2 = {1⊗x⊗x}` (`b2(1⊗x⊗x) = 2(x⊗x)`, `B0(x) = 1⊗x`):
 *    Certifies `[2, 1, 2, 0, 1, 0]` — Goodwillie's nilpotent invariance `HP_*(Q[x]/(x^2)) = [1, 0] = HP_*(Q)`!
 */
export declare function buildDualNumbersRatGoodwillieSpec(): CyclicMixedComplexSpec;
/**
 * 3. Characteristic-2 Dual Numbers `F_2[x]/(x^2)` on the EXACT SAME integral mixed complex (`charMod = 2`):
 *    Since `2 ≡ 0 (mod 2)`, `b2 ≡ 0` and `[x⊗x]` + `[1⊗x⊗x]` survive, certifying `[2, 2, 2, 1, 2, 1]`
 *    (failure of Goodwillie nilpotent invariance in positive characteristic)!
 */
export declare function buildChar2DualNumbersSurvivalSpec(): CyclicMixedComplexSpec;
/**
 * 4. Punctured Multiplicative Group `G_{m,Q} = Spec Q[t, t^{-1}]` on Laurent HKR window `{t^{-1}, 1, t}`:
 *    `M_0 = span{t^{-1}, 1, t}`, `M_1 = span{t^{-2}dt, t^{-1}dt, dt}`, `M_2 = 0`, `B0 = diag(-1, 0, 1)`:
 *    Certifies `[3, 3, 3, 1, 1, 1]`, matching `HP_even(G_m) ≅ Q` and `HP_odd(G_m) ≅ Q·[dt/t]`!
 */
export declare function buildPuncturedGmLaurentCyclicSpec(): CyclicMixedComplexSpec;
export declare function installCyclicTacticsOnly(env: ElabEnv): ElabEnv;
