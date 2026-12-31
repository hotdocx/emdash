/**
 * Phase A5 Standard Library Bridge (`GradedAlg` in `Cat.SpectralSeq`):
 *
 * Installs the `0`-axiom LCF trusted-kernel definitions (with `0` `appG(lamG(...))` let-redexes
 * and `O(1)` packed non-dependent witness tuples for `< 100 ms` initialization!) for:
 *   - `GradedAlg.HilbertCert nVars gens hfPrefix hpBinomCoeffs projDim projDeg arithGenus`
 *     verifying inside `src/check.ts`:
 *       1. Non-zero homogeneous generators of degree `>= 1` in `nVars` variables;
 *       2. Reduced `degrevlex` Gröbner basis `G` with positive integer leading coefficients;
 *       3. Exact integer-cleared mutual ideal equality `D_L * G = L * F` and `D_B * F = B * G`;
 *       4. Buchberger S-polynomial standard representations `D_S * S_Z(g_i, g_j) = ∑_k q_k * g_k`
 *          with strict `degrevlex` quotient bounds `exp(t) + LM(g_k) <_{degrevlex} lcm(LM(g_i), LM(g_j))`;
 *       5. Exact Macaulay inclusion-exclusion graded Hilbert function `HF_{S/I}(d)`;
 *       6. Exact **Hilbert–Serre binomial polynomial** `HP_{S/I}(d) = ∑_{k=0}^{dim X} c_k C(d, k)`
 *          across `nVars + 1` consecutive post-regularity degrees, certifying projective dimension
 *          `dim X`, degree `deg X`, and arithmetic genus `p_a(X) = (-1)^{dim X}(HP_X(0) - 1)`!
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { ForgedHilbertOverrides, IntSparsePoly, ProjectiveHilbertResult } from '../cas/hilbert_proj_ag';
export declare function installHilbertAgDefsWithCallback(defFn: (fullName: string, ty: Term, body: Term) => void): void;
export declare function getHilbertAgKernelGlobalEnv(): GlobalEnv;
export declare function certifyHilbertInKernel(nVars: number, rawGens: readonly IntSparsePoly[], hfPrefixLen?: number, forgedOverrides?: ForgedHilbertOverrides): {
    readonly solved: ProjectiveHilbertResult;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function installHilbertAgBridge(env: ElabEnv): ElabEnv;
