/**
 * Phases R4 & R5 Standard Library Bridge (`ThetaAlg` in `Cat.SpectralSeq`):
 *
 * Installs `0`-axiom LCF trusted-kernel definitions (`0` let-redexes, `< 20 ms` initialization!) for:
 *   1. `ThetaAlg.ThetaSeesawCert modSpec signal gramFlat seesawSpec summary` (`by cas_theta`):
 *      - Cyclotomic Discrete Poisson Summation `|H^\perp| \sum_{h \in H} f(h) = \sum_{\xi \in H^\perp} \widehat{f}(\xi)`,
 *      - Quadratic Gauss sum norm `|G(\chi_p)|^2 = p` in `\mathbb{Z}[\zeta_p]` (`p >= 3` odd prime),
 *      - Symmetric `2 × 2` Fock–Gram PSD & Lagrange 4-squares `g_{00} g_{11} - g_{01}^2 = \sum s_i^2 >= 0`,
 *      - Rallis seesaw adjoint inner-product identity `<\Theta_K u, v> = <u, \Theta_{K^\dagger} v>`!
 *   2. `ThetaAlg.StepanovCert p [a, b] mult [nLocus, nProj, ap, degP]` (`by cas_stepanov`):
 *      - Smoothness of `C : y^2 = x^3 + a x + b / F_p` (`disc * discInv == 1 + p * qDisc`),
 *      - Nonzero auxiliary polynomial `P(x) \in F_p[x]` (`deg P = D`, `1 <= leadCoeff < p`),
 *      - Single-pass truncated-jet evaluation in `F_p[\varepsilon]/(\varepsilon^{mult})` verifying
 *        `\mathcal{D}^{(0)} P(x_0) = ... = \mathcal{D}^{(mult-1)} P(x_0) = 0` at every `x_0 \in L(C, F_p)`,
 *      - Stepanov multiplicity bound `mult * nLocus + degSlack == D` & Weil 4-square bound!
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { ForgedStepanovOverrides, ForgedThetaSeesawOverrides, StepanovCertResult, ThetaSeesawCertResult } from '../cas/theta_stepanov';
export declare function installThetaStepanovDefsWithCallback(defFn: (fullName: string, ty: Term, body: Term) => void): void;
export declare function getThetaStepanovKernelGlobalEnv(): GlobalEnv;
export declare function installThetaStepanovBridge(env: ElabEnv): ElabEnv;
export declare function certifyThetaSeesawInKernel(modSpec: readonly number[], signal: readonly (number | bigint)[], gramFlat: readonly (number | bigint)[], seesawSpec: readonly (number | bigint)[], theoremName?: string, overrides?: ForgedThetaSeesawOverrides): {
    readonly solved: ThetaSeesawCertResult;
    readonly checkedEnv: GlobalEnv;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function certifyStepanovInKernel(p: number, cubicAB: readonly (number | bigint)[], mult: number, theoremName?: string, overrides?: ForgedStepanovOverrides): {
    readonly solved: StepanovCertResult;
    readonly checkedEnv: GlobalEnv;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
