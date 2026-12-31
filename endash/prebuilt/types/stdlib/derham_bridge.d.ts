/**
 * Phase F5 Standard Library Bridge (`DeRhamAlg` in `Cat.SpectralSeq`):
 *
 * Installs the `0`-axiom LCF trusted-kernel definitions (`0` `appG(lamG(...))` let-redexes,
 * packed `O(1)` non-dependent witness tuples, `< 30 ms` initialization) for:
 *   - `DeRhamAlg.DeRhamCert charMod n0 n1 n2 d0 d1 betti`
 *     verifying inside `src/check.ts`:
 *       1. Exact matrix shapes `d0 : n1 x n0`, `d1 : n2 x n1`, and `betti = [h0, h1, h2]`;
 *       2. Field characteristic validity (`charMod = 0` for `Q`, or `charMod >= 2` prime for `F_p`);
 *       3. Cochain condition `d1 * d0 == 0` (exact over `Z ⊂ Q`, or modulo `p` over `F_p`);
 *       4. Invertible change-of-basis witnesses `U_k * U_k^{-1} = I`, `V_k * V_k^{-1} = I`
 *          diagonalizing `U_k * d_k * V_k` to exact rank `r_k` (`k = 0, 1`);
 *       5. Cohomology Betti equations `h0 + r0 = n0`, `h1 + r0 + r1 = n1`, `h2 + r1 = n2`!
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { DeRhamCertResult, ForgedDeRhamOverrides, IntMatrix2D } from '../cas/derham_hkr';
export declare function installDeRhamDefsWithCallback(defFn: (fullName: string, ty: Term, body: Term) => void): void;
export declare function getDeRhamKernelGlobalEnv(): GlobalEnv;
export declare function certifyDeRhamInKernel(charMod: number, n0: number, n1: number, n2: number, d0: IntMatrix2D, d1: IntMatrix2D, forgedOverrides?: ForgedDeRhamOverrides): {
    readonly solved: DeRhamCertResult;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function installDeRhamBridge(env: ElabEnv): ElabEnv;
