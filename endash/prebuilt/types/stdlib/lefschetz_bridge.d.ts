/**
 * Phase W5 Standard Library Bridge (`WeilAlg` in `Cat.SpectralSeq`):
 *
 * Installs `0`-axiom LCF trusted-kernel definitions (`0` let-redexes, `0` `natMod` calls on
 * neutral witness variables, `< 25 ms` initialization, `< 50 ms` per curve!) for:
 *   - `WeilAlg.WeilTraceCert p coeffs summary`
 *     verifying inside `src/check.ts`:
 *       1. `isPrimeNat p`, `len(coeffs) == 5`, `len(summary) == 3`;
 *       2. Tate universal Weierstrass discriminant `disc * discInv == 1 + p * qDisc`;
 *       3. Irreducibility of `T^2 + c_1 T + c_0` over `F_p` (`z^2 + c_1 z + c_0 == r_z + p * q_z`
 *          with `1 <= r_z < p` for `z = 0..p-1`);
 *       4. Exact projective point counts `N_1 = |E(F_p)|` and `N_2 = |E(F_{p^2})|`
 *          (constant `F_4` enumeration for `p = 2`, and `O(p^2)` quotient-witness Euler/Vieta
 *          fiber certificates `u^2 = D_x` vs. `η · u^2 = D_x` with `η^{(p^2 - 1)/2} = (p - 1, 0)`
 *          for odd primes `p >= 3` — ZERO `natMod` calls on witness variables!);
 *       5. Grothendieck–Lefschetz trace `a_p + N_1 == p + 1` and quadratic Newton–Lefschetz
 *          recurrence `N_2 + |a_p|^2 == (p + 1)^2`;
 *       6. Lagrange 4-square Hasse–Weil Riemann Hypothesis bound
 *          `|a_p|^2 + s_0^2 + s_1^2 + s_2^2 + s_3^2 == 4 p`!
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { ForgedWeilOverrides, WeilCertResult, buildEllipticF2SupersingularWeilSpec, buildEllipticF3GaussWeilSpec, buildEllipticF5OrdinaryWeilSpec, buildEllipticF7EisensteinWeilSpec } from '../cas/lefschetz_weil';
export declare function installLefschetzDefsWithCallback(defFn: (fullName: string, ty: Term, body: Term) => void): void;
export declare function getLefschetzKernelGlobalEnv(): GlobalEnv;
export declare function installLefschetzBridge(env: ElabEnv): ElabEnv;
export declare function certifyLefschetzInKernel(p: number, coeffs: readonly (number | bigint)[], theoremName?: string, overrides?: ForgedWeilOverrides): {
    readonly solved: WeilCertResult;
    readonly checkedEnv: GlobalEnv;
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
export { buildEllipticF2SupersingularWeilSpec, buildEllipticF3GaussWeilSpec, buildEllipticF5OrdinaryWeilSpec, buildEllipticF7EisensteinWeilSpec, };
