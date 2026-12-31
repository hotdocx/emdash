/**
 * Phase W2 Standard Library Bridge (`CyclicAlg` in `Cat.SpectralSeq`):
 *
 * Installs `0`-axiom LCF trusted-kernel definitions (`0` let-redexes, reusing `DeRhamAlg._dr*`
 * matrix/SNF/mod-p primitives, `< 10 ms` initialization) for:
 *   - `CyclicAlg.CyclicCert charMod m0 m1 m2 b1 b2 B0 B1 ranks`
 *     verifying inside `src/check.ts`:
 *       1. Exact matrix shapes `b1 : m0 x m1`, `b2 : m1 x m2`, `B0 : m1 x m0`, `B1 : m2 x m1`,
 *          and 6-element `ranks = [hh0, hh1, hc0, hc1, hpEven, hpOdd]`;
 *       2. Field characteristic validity (`charMod = 0` for `Q`, or `charMod >= 2` prime for `F_p`);
 *       3. All 5 Kassel–Loday mixed-complex identities:
 *            `b1 * b2 == 0`, `B1 * B0 == 0`, `b1 * B0 == 0`, `B1 * b2 == 0`,
 *            and `B0 * b1 + b2 * B1 == 0` (`b B + B b = 0`);
 *       4. Invertible change-of-basis witnesses diagonalizing `b1`, `b2`,
 *          `D_even = [B0 | b2]`, and `D_odd = [[b1]; [B1]]` to exact ranks `r_b1, r_b2, r_ev, r_od`;
 *       5. Simultaneous `HH_*`, `HC_*`, and `HP_*` rank equations!
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { CyclicCertResult, ForgedCyclicOverrides } from '../cas/cyclic_homology';
import { IntMatrix2D } from '../cas/derham_hkr';
export declare function installCyclicDefsWithCallback(defFn: (fullName: string, ty: Term, body: Term) => void): void;
export declare function getCyclicKernelGlobalEnv(): GlobalEnv;
export declare function certifyCyclicInKernel(charMod: number, m0: number, m1: number, m2: number, b1: IntMatrix2D, b2: IntMatrix2D, B0: IntMatrix2D, B1: IntMatrix2D, forgedOverrides?: ForgedCyclicOverrides): {
    readonly solved: CyclicCertResult;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export declare function installCyclicBridge(env: ElabEnv): ElabEnv;
