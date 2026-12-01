/**
 * Phases R4 & R5 Browser-Safe Cyclotomic Discrete Poisson Summation, Quadratic Gauss Norms,
 * Fock–Gram Positivity, Categorical Rallis Seesaw Duality (`by cas_theta`), &
 * Characteristic-Free Stepanov Hasse-Jet Multiplicity Certifier (`by cas_stepanov`)
 * (`endash/src/cas/theta_stepanov.ts`, `0` Node built-ins, `0` `src/stdlib/*` imports, `0` `any` casts).
 *
 * Certifies inside `src/check.ts`:
 *   1. `ThetaAlg.ThetaSeesawCert [p, n, subStride] signal gramFlat seesawSpec [poissonVal, gaussNorm, gramDet, seesawVal]`:
 *      - Exact Discrete Poisson Summation `|H^\perp| \sum_{h \in H} f(h) = \sum_{\xi \in H^\perp} \widehat{f}(\xi)`
 *        in `\mathbb{Z}[\zeta_n]` (`subStride * dualStride == n`, `isPrimeNat subStride`),
 *      - Quadratic Gauss sum norm `G(\chi_p) \overline{G(\chi_p)} = p` in `\mathbb{Z}[\zeta_p]` (`p >= 3` odd prime),
 *      - Positive-semidefinite symmetric `2 × 2` Fock–Gram matrix `G` (`g01 == g10`, `g00 >= 0`, `g11 >= 0`,
 *        and Lagrange 4-squares `g00 * g11 - g01^2 = s_0^2 + s_1^2 + s_2^2 + s_3^2 >= 0`),
 *      - Rallis seesaw adjoint inner-product identity `<\Theta_K u, v> = <u, \Theta_{K^\dagger} v>`
 *        with verified transpose witness `K^\dagger = K^T`!
 *   2. `ThetaAlg.StepanovCert p [a, b] mult [nLocus, nProj, ap, degP]`:
 *      - Smoothness of `C : y^2 = x^3 + a x + b / F_p` (`disc = (-4 a^3 - 27 b^2) mod p != 0`),
 *      - Explicit nonzero Stepanov auxiliary polynomial `P(x) \in F_p[x]` (`deg P = D`, `1 <= leadCoeff < p`),
 *      - Exact vanishing of Hasse–Schmidt derivatives `\mathcal{D}^{(0)} P(x_0) = ... = \mathcal{D}^{(mult-1)} P(x_0) = 0`
 *        at every Frobenius-rational `x`-coordinate `x_0 \in L(C, F_p)` via single-pass jet evaluation in
 *        `F_p[\varepsilon]/(\varepsilon^{mult})`,
 *      - Stepanov multiplicity bound `mult * nLocus + degSlack == D` and Weil 4-square bound `a_p^2 + \sum s_i^2 = 4 p`!
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
import { ProofState } from '../elab/tactics';
export type FourSquares = readonly [number, number, number, number];
export interface ThetaSeesawCertResult {
    readonly p: number;
    readonly n: number;
    readonly subStride: number;
    readonly dualStride: number;
    readonly signal: readonly bigint[];
    readonly gramFlat: readonly [bigint, bigint, bigint, bigint];
    readonly seesawSpec: readonly [
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint
    ];
    readonly poissonCommonSum: bigint;
    readonly gaussNormSq: bigint;
    readonly gramDet: bigint;
    readonly gramFourSquares: FourSquares;
    readonly adjFlat: readonly [bigint, bigint, bigint, bigint];
    readonly seesawCommonInner: bigint;
    readonly summary: readonly [bigint, bigint, bigint, bigint];
}
export interface ForgedThetaSeesawOverrides {
    readonly modSpec?: readonly number[];
    readonly dualStride?: number;
    readonly gramFlat?: readonly bigint[];
    readonly gramFourSquares?: FourSquares;
    readonly adjFlat?: readonly [bigint, bigint, bigint, bigint];
    readonly summary?: readonly bigint[];
}
export interface StepanovCertResult {
    readonly p: number;
    readonly a: bigint;
    readonly b: bigint;
    readonly mult: number;
    readonly discModP: number;
    readonly discInv: number;
    readonly qDisc: number;
    readonly locusX: readonly number[];
    readonly nLocus: number;
    readonly nProj: number;
    readonly ap: bigint;
    readonly degP: number;
    readonly degSlack: number;
    readonly polyCoeffs: readonly number[];
    readonly lagrangeSquares: FourSquares;
    readonly summary: readonly [bigint, bigint, bigint, bigint];
}
export interface ForgedStepanovOverrides {
    readonly p?: number;
    readonly mult?: number;
    readonly polyCoeffs?: readonly number[];
    readonly degSlack?: number;
    readonly summary?: readonly bigint[];
    readonly lagrangeSquares?: FourSquares;
}
export declare function computeThetaSeesawCertData(modSpecInput: readonly number[], signalInput: readonly (number | bigint)[], gramInput: readonly (number | bigint)[], seesawInput: readonly (number | bigint)[]): ThetaSeesawCertResult;
/**
 * Evaluates `P(x0 + \varepsilon)` in `F_p[\varepsilon]/(\varepsilon^{mult})`, returning
 * `[D^(0)P(x0), D^(1)P(x0), ..., D^(mult-1)P(x0)] mod p` without dividing by `k!`.
 */
export declare function evalHasseJetFp(polyCoeffs: readonly number[], x0: number, mult: number, p: number): readonly number[];
/**
 * Constructs Stepanov's explicit nonzero auxiliary polynomial over `F_p` for smooth
 * Weierstrass cubics `y^2 = f(x) = x^3 + a x + b` (`p >= 3` odd prime, `mult >= 2`).
 *
 * For `mult = 2`, builds Stepanov's canonical differential-Frobenius polynomial:
 *   `Q(x) = 2 f(x) (f(x)^{(p-1)/2} - 1) - f'(x) (x^p - x)`
 * multiplied by `r_f(x) = \prod_{f(r)=0} (x - r)` (`deg P = #roots(f) + 3(p+1)/2`,
 * leading coefficient `2 \not\equiv 0 (mod p)`!). For general `mult > 2`, raises the
 * base Stepanov factor cleanly: `Q_mult = P_2(x)` when `mult = 2` and `P_2(x) * L_poly^{mult - 2}`
 * so `mult >= 2` is genuinely supported for any higher multiplicity order!
 */
export declare function computeStepanovCertData(p: number, cubicABInput: readonly (number | bigint)[], mult: number): StepanovCertResult;
export declare function mkThetaWitnessDataTupleType(): Term;
export declare function buildThetaSeesawCertWitnessTerm(solved: ThetaSeesawCertResult, overrides?: ForgedThetaSeesawOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function mkStepanovWitnessDataTupleType(): Term;
export declare function buildStepanovCertWitnessTerm(solved: StepanovCertResult, overrides?: ForgedStepanovOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function trySolveThetaSeesawGoal(state: ProofState): boolean;
export declare function trySolveStepanovGoal(state: ProofState): boolean;
export declare function installThetaStepanovTacticsOnly(env: ElabEnv): ElabEnv;
export declare function buildThetaF3Z4SeesawSpec(): {
    readonly modSpec: readonly [number, number, number];
    readonly signal: readonly bigint[];
    readonly gramFlat: readonly [bigint, bigint, bigint, bigint];
    readonly seesawSpec: readonly [
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint
    ];
};
export declare function buildThetaF5Z6SeesawSpec(): {
    readonly modSpec: readonly [number, number, number];
    readonly signal: readonly bigint[];
    readonly gramFlat: readonly [bigint, bigint, bigint, bigint];
    readonly seesawSpec: readonly [
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint
    ];
};
export declare function buildThetaF7Z7SeesawSpec(): {
    readonly modSpec: readonly [number, number, number];
    readonly signal: readonly bigint[];
    readonly gramFlat: readonly [bigint, bigint, bigint, bigint];
    readonly seesawSpec: readonly [
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint,
        bigint
    ];
};
export declare function buildStepanovF3GaussSpec(): {
    readonly p: number;
    readonly cubicAB: readonly [bigint, bigint];
    readonly mult: number;
};
export declare function buildStepanovF5OrdinarySpec(): {
    readonly p: number;
    readonly cubicAB: readonly [bigint, bigint];
    readonly mult: number;
};
export declare function buildStepanovF7EisensteinSpec(): {
    readonly p: number;
    readonly cubicAB: readonly [bigint, bigint];
    readonly mult: number;
};
export declare function buildStepanovF11CurveSpec(): {
    readonly p: number;
    readonly cubicAB: readonly [bigint, bigint];
    readonly mult: number;
};
