/**
 * Phase F5 Browser-Safe Algebraic de Rham Cohomology, Cartier Characteristic-p Survival,
 * & Singular Cusp Kähler Torsion CAS Solver + `by cas_derham` Tactic
 * (`endash/src/cas/derham_hkr.ts`, `0` Node built-ins, `0` `src/stdlib/*` imports, `0` `any` casts).
 *
 * Certifies exact 3-term truncated algebraic de Rham cochain complexes
 *   `0 -> Ω^0 --d0--> Ω^1 --d1--> Ω^2 -> 0`
 * over BOTH characteristic `0` (`charMod = 0`, exact rational `Q` via unimodular `Z`-SNF
 * rank witnesses) and prime characteristic `p >= 2` (`charMod = p`, exact `GL(F_p)` Gauss–Jordan
 * rank witnesses), verifying inside `src/check.ts` (`DeRhamAlg.DeRhamCert`):
 *   1. Matrix dimensions `d0 : n1 x n0`, `d1 : n2 x n1`, and `betti = [h0, h1, h2]`;
 *   2. Field characteristic validity (`charMod = 0` or `charMod >= 2` prime);
 *   3. Exact cochain condition `d1 * d0 == 0` (over `Q` or `F_p`);
 *   4. Exact invertible left/right change-of-basis matrices `(U_k, U_k^{-1}, V_k, V_k^{-1})`
 *      diagonalizing `U_k * d_k * V_k` to rank `r_k` (`k = 0, 1`);
 *   5. Cohomology rank equations `h0 + r0 = n0`, `h1 + r0 + r1 = n1`, `h2 + r1 = n2`!
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
export type IntMatrix2D = readonly (readonly bigint[])[];
export interface DeRhamRankWitness {
    readonly rank: number;
    readonly U: IntMatrix2D;
    readonly UInv: IntMatrix2D;
    readonly V: IntMatrix2D;
    readonly VInv: IntMatrix2D;
}
export interface DeRhamCertResult {
    readonly charMod: number;
    readonly n0: number;
    readonly n1: number;
    readonly n2: number;
    readonly d0: IntMatrix2D;
    readonly d1: IntMatrix2D;
    readonly rk0: DeRhamRankWitness;
    readonly rk1: DeRhamRankWitness;
    readonly betti: readonly [number, number, number];
}
export interface ForgedDeRhamOverrides {
    readonly charMod?: number;
    readonly n0?: number;
    readonly n1?: number;
    readonly n2?: number;
    readonly d0?: IntMatrix2D;
    readonly d1?: IntMatrix2D;
    readonly betti?: readonly number[];
    readonly rk0?: Partial<DeRhamRankWitness>;
    readonly rk1?: Partial<DeRhamRankWitness>;
}
export declare function computeDeRhamCertData(charMod: number, n0: number, n1: number, n2: number, d0: IntMatrix2D, d1: IntMatrix2D): DeRhamCertResult;
export declare function reifySignedBigIntTerm(z: bigint): Term;
export declare function reifyIntMat2DTerm(mat: IntMatrix2D): Term;
export declare function reifyNatArrayTerm(xs: readonly number[]): Term;
export declare function mkDeRhamWitnessDataTupleType(): Term;
export declare function buildDeRhamCertWitnessTerm(solved: DeRhamCertResult, overrides?: ForgedDeRhamOverrides): {
    readonly certTypeTerm: Term;
    readonly certProofTerm: Term;
};
/**
 * 1. Polynomial Plane `A^2_Q = Spec Q[x, y]` truncated at total degree `<= 2`:
 *    - `Ω^0_{<=2}` basis `{1, x, y, x^2, xy, y^2}` (`n0 = 6`)
 *    - `Ω^1_{<=1}` basis `{dx, x dx, y dx, dy, x dy, y dy}` (`n1 = 6`)
 *    - `Ω^2_{<=0}` basis `{dx ∧ dy}` (`n2 = 1`)
 *    Certifies algebraic Poincaré vanishing `betti = [1, 0, 0]`!
 */
export declare function buildAffinePlaneA2RatDeRhamSpec(): {
    readonly charMod: number;
    readonly n0: number;
    readonly n1: number;
    readonly n2: number;
    readonly d0: IntMatrix2D;
    readonly d1: IntMatrix2D;
};
/**
 * 2. Punctured Multiplicative Group `G_{m,Q} = Spec Q[t, t^{-1}]` on Laurent window `t^{-2}..t^2`:
 *    - `Ω^0` basis `{t^{-2}, t^{-1}, 1, t, t^2}` (`n0 = 5`)
 *    - `Ω^1` basis `{t^{-3} dt, t^{-2} dt, t^{-1} dt, dt, t dt}` (`n1 = 5`)
 *    - `Ω^2 = 0` (`n2 = 0`)
 *    Certifies `[1, 1, 0]`: `H^0_{dR} ≅ Q·1` and `H^1_{dR}(G_{m,Q}) ≅ Q·[dt / t] ≠ 0`!
 */
export declare function buildPuncturedGmRatDeRhamSpec(): {
    readonly charMod: number;
    readonly n0: number;
    readonly n1: number;
    readonly n2: number;
    readonly d0: IntMatrix2D;
    readonly d1: IntMatrix2D;
};
/**
 * 3. Characteristic-2 Cartier Cohomology Survival on `F_2[x]_{<4}` (`charMod = 2`, `Stacks 0FKL` / `SGA 7`):
 *    - `Ω^0` basis `{1, x, x^2, x^3}` (`n0 = 4`)
 *    - `Ω^1` basis `{dx, x dx, x^2 dx}` (`n1 = 3`)
 *    - `Ω^2 = 0` (`n2 = 0`)
 *    Since `d(x^2) = 2x dx ≡ 0 (mod 2)`, `ker(d0) = span{1, x^2}` (`h0 = 2`) and `[x dx] ∉ im(d0)` (`h1 = 1`)!
 */
export declare function buildChar2CartierF2xDeRhamSpec(): {
    readonly charMod: number;
    readonly n0: number;
    readonly n1: number;
    readonly n2: number;
    readonly d0: IntMatrix2D;
    readonly d1: IntMatrix2D;
};
/**
 * 4. Singular Cusp Curve `C = Spec Q[x, y]/(y^2 - x^3)` in weighted degree `5` (`wt(x)=2, wt(y)=3`):
 *    - Curve Kähler 1-form complex `0 -> B_5 -> Ω^1_{B/Q, 5} -> 0` (`n0 = 1`: `{xy}`, `n1 = 2`: `{y dx, x dy}`, `n2 = 0`):
 *      `d0(xy) = y dx + x dy`, leaving the singular Kähler torsion 1-form `[y dx - x dy] ≠ 0` (`betti = [0, 1, 0]`)!
 */
export declare function buildSingularCuspKahlerJumpRatSpec(): {
    readonly charMod: number;
    readonly n0: number;
    readonly n1: number;
    readonly n2: number;
    readonly d0: IntMatrix2D;
    readonly d1: IntMatrix2D;
};
export declare function installDeRhamTacticsOnly(env: ElabEnv): ElabEnv;
