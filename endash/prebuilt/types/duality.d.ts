/**
 * Exact eventually 2-periodic bitstream duality algebra for omega-categories (`v2.4.0`).
 *
 * Every element `sigma` in `D_{2-per} ~= Z_2^* x Z_2^2` specifies which positive
 * dimensions `d >= 1` reverse direction, using the canonical difference-from-periodic-tail
 * representation `{ diff: bigint, tail: boolean, evenTail?: boolean }` (`evenTail`
 * defaults to `tail` for legacy eventually-constant snapshots/literals):
 *
 *   revDim(sigma, d) = (d % 2 === 1 ? sigma.tail : (sigma.evenTail ?? sigma.tail))
 *                      XOR Boolean((sigma.diff >> (d - 1)) & 1)
 *
 * Because `diff` is a nonnegative BigInt whose top set bit (if any) automatically
 * differs from `0`, EVERY `{ diff, tail, evenTail }` with `diff >= 0n` is already in
 * unique canonical normal form without any stripping pass!
 */
export type NonCartTransfMode = 'lax' | 'oplax' | 'gray-oplax' | 'lax-oplax';
export type TransfMode = 'cart' | NonCartTransfMode;
/**
 * 2D Diamond Category Profile Lattice (`v2.7.0`):
 *
 *               'lax'
 *             /       \
 *         'gray'     'pseudo'
 *             \       /
 *             'strict'
 *
 * `catProfileLeq('gray', 'pseudo') === false` and `catProfileLeq('pseudo', 'gray') === false`:
 * `GrayCat` (`FunCatLax`) admits directed non-invertible Gray interchangers (`WalkingArrow.seg`)
 * with 1D strict composition, whereas `PseudoCat` (`WeakPath`, `SpanPseudoCat`, `Bicat`)
 * requires invertible (`OmegaEquiv`) structural comparisons with weak 1D composition/units.
 */
export type CatProfile = 'strict' | 'gray' | 'pseudo' | 'lax';
export type LaxFunMode = 'strict' | 'normal-lax' | 'lax' | 'oplax' | 'pseudo';
export type DecDir = 'in' | 'out';
export declare function isStrictProfile(p: CatProfile): boolean;
export declare function is1StrictProfile(p: CatProfile): boolean;
export declare function isPseudoProfile(p: CatProfile): boolean;
export declare function catProfileLeq(sub: CatProfile, sup: CatProfile): boolean;
export declare function joinCatProfile(a: CatProfile, b: CatProfile): CatProfile;
/**
 * Duality admissibility on `CatProfile` (`NC-47a`):
 * - `'strict'`, `'gray'`, `'pseudo'`: all 2-periodic dualities `D_{2-per}` are admitted.
 * - `'lax'` (directed 1-skew): admitted iff `d` is `DUAL_ID` or `DUAL_TOTAL_OP` (`TotalOp`),
 *   where `revDim(d, k)` is constant across all `k >= 1`, preserving `alpha` and swapping `lambda <-> rho`.
 */
export declare function isDualityAdmittedOnProfile(profile: CatProfile, sigma: Duality): boolean;
/**
 * Subtyping order on unary `LaxFunMode` (`v2.7.0`):
 * - `'strict'` embeds into all modes (`'pseudo'` additionally requires `PseudoCat` endpoints);
 * - `'normal-lax' <= 'lax'`;
 * - `'pseudo' <= 'lax'` (forward `OmegaEquiv` leg; `'pseudo' -> 'oplax'` uses `promote-lax-fun`).
 */
export declare function laxFunModeLeq(sub: LaxFunMode, sup: LaxFunMode): boolean;
export interface Duality {
    readonly diff: bigint;
    /** Odd-dimension asymptotic tail (`d = 1, 3, 5, ...`). */
    readonly tail: boolean;
    /** Even-dimension asymptotic tail (`d = 2, 4, 6, ...`); defaults to `tail` when omitted. */
    readonly evenTail?: boolean;
}
export declare const makeDuality: (diff: bigint, tail: boolean, evenTail?: boolean) => Duality;
/** Identity duality: reverses no dimensions. */
export declare const DUAL_ID: Duality;
/** Total duality `O = TotalOp_cat`: reverses all dimensions d >= 1. */
export declare const DUAL_TOTAL_OP: Duality;
/** Dimension-1 duality `T = Op_cat`: reverses dimension 1 only. */
export declare const DUAL_OP: Duality;
/** Dimension-2 duality `C_2 = CoAt2_cat`: reverses dimension 2 only. */
export declare const DUAL_CO_AT_2: Duality;
/** Dimension-3 duality `C_3`: reverses dimension 3 only (`familyBaseShift(C_2)`). */
export declare const DUAL_CO_AT_3: Duality;
/** Above-1 duality `R = CoAbove2_cat`: keeps dim 1, reverses all dimensions d >= 2. */
export declare const DUAL_CO_ABOVE_2: Duality;
/** Odd-periodic duality `op_omega = 101010...`: reverses all odd dimensions `1, 3, 5, ...`. */
export declare const DUAL_ODD_OP: Duality;
/** Even-periodic duality `co_omega = 010101...`: reverses all even dimensions `2, 4, 6, ...`. */
export declare const DUAL_EVEN_OP: Duality;
/** Single-dimension reversal `C_d` for d >= 1. */
export declare function dualAtDim(d: number): Duality;
/** Reverses all dimensions >= d, preserving dimensions < d. */
export declare function dualAboveOrEqualDim(d: number): Duality;
/** Exact syntactic/semantic equality (O(1)). */
export declare function dualityEqual(a: Duality, b: Duality): boolean;
export declare function isIdentityDuality(sigma: Duality): boolean;
/** Involutive group multiplication (bitwise XOR; every element has order <= 2). */
export declare function composeDuality(outer: Duality, inner: Duality): Duality;
/** Query whether dimension d >= 1 is reversed by `sigma`. */
export declare function revDim(sigma: Duality, d: number): boolean;
/**
 * Left-shift when descending into `Hom_cat`:
 *   homShift(sigma)(d) = sigma(d + 1).
 * Swaps odd and even asymptotic tails (`homShift(op_omega) = co_omega` and vice versa).
 */
export declare function homShift(sigma: Duality): Duality;
/**
 * Right-shift induced on the base category `K` when applying fibrewise `sigma`
 * to a `Cat_cart`-valued family `E : K -> Cat_cart`:
 *   familyBaseShift(sigma)(1) = false
 *   familyBaseShift(sigma)(d + 1) = sigma(d).
 *
 * Satisfies `homShift(familyBaseShift(sigma)) === sigma` for all `sigma in D_{2-per}`
 * and `familyBaseShift(op_omega) === co_omega`.
 */
export declare function familyBaseShift(sigma: Duality): Duality;
/** Head (dimension-1 square) polarity: true iff `'oplax'` or `'gray-oplax'`. */
export declare function isHeadOplax(mode: TransfMode): boolean;
/** Hereditary higher-cylinder (`dim >= 2`) polarity: true iff `'gray-oplax'` or `'lax-oplax'`. */
export declare function isTailOplax(mode: TransfMode): boolean;
/** Mode of `.laxity(x, y)` on a non-Cartesian transformation of mode `mode`. */
export declare function transfNextMode(mode: NonCartTransfMode): 'lax' | 'gray-oplax';
/**
 * Compute the transformed `TransfMode` when applying `sigma` to a transformation
 * in `FunctorCat(mode, A, B)`, or `undefined` if `sigma` breaks higher cylinder coherence.
 *
 * - For `'cart'`: ALL bitstreams `sigma` in `D_{2-per}` are valid.
 * - For non-Cartesian modes (`(head, tail*)` in `{'lax','oplax','gray-oplax','lax-oplax'}`):
 *   valid iff `homShift(sigma).diff === 0n` (the 8-element subgroup
 *   `{Id, T, R, O, op_omega, co_omega, T o op_omega, T o co_omega}`, still rejecting `C_2`, `C_3`, ...).
 */
export declare function transfModeUnderDuality(mode: TransfMode, sigma: Duality): TransfMode | undefined;
/** Compact human-readable notation for diagnostics and pretty-printing. */
export declare function formatDuality(sigma: Duality): string;
