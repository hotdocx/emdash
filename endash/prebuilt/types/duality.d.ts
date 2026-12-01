/**
 * Exact eventually-constant bitstream duality algebra for omega-categories.
 *
 * Every element sigma in Z_2^* . {0^omega, 1^omega} specifies which positive
 * dimensions d >= 1 reverse direction, using the canonical difference-from-tail
 * representation:
 *
 *   revDim(sigma, d) = sigma.tail XOR Boolean((sigma.diff >> (d - 1)) & 1)
 *
 * Because `diff` is a nonnegative BigInt whose top set bit (if any) automatically
 * differs from `0`, EVERY `{ diff: bigint, tail: boolean }` with `diff >= 0n` is
 * already in unique canonical normal form without any stripping pass!
 */
export type TransfMode = 'cart' | 'lax' | 'oplax';
export interface Duality {
    readonly diff: bigint;
    readonly tail: boolean;
}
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
 * Whether `Hom` swaps its two object endpoints is `revDim(sigma, 1)`.
 */
export declare function homShift(sigma: Duality): Duality;
/**
 * Right-shift induced on the base category `K` when applying fibrewise `sigma`
 * to a `Cat_cart`-valued family `E : K -> Cat_cart`:
 *   familyBaseShift(sigma)(1) = false
 *   familyBaseShift(sigma)(d + 1) = sigma(d).
 *
 * Examples:
 *   familyBaseShift(T)  = C_2
 *   familyBaseShift(C_2) = C_3
 *   familyBaseShift(O)  = R (CoAbove2)
 *   homShift(familyBaseShift(sigma)) === sigma  (exact left inverse!).
 */
export declare function familyBaseShift(sigma: Duality): Duality;
/**
 * Compute the transformed `TransfMode` when applying `sigma` to a transformation
 * in `FunctorCat(mode, A, B)`, or `undefined` if `sigma` does not preserve the
 * coherent omega-transformation profile.
 *
 * - For `'cart'` (`StrictTransfor`): ALL bitstreams `sigma` are valid because all
 *   higher laxity cells are identities.
 * - For `'lax'` / `'oplax'`: valid iff `homShift(sigma)` is `ID` or `TOTAL_OP`
 *   (i.e. `sigma` is in `{ID, OP, CO_ABOVE_2, TOTAL_OP}`), transforming polarity
 *   by `pol' = pol XOR revDim(sigma, 1) XOR revDim(sigma, 2)`:
 *     - `ID` and `TOTAL_OP` preserve `'lax'` / `'oplax'`;
 *     - `OP` (`T`) and `CO_ABOVE_2` (`R`) swap `'lax' <-> 'oplax'`.
 */
export declare function transfModeUnderDuality(mode: TransfMode, sigma: Duality): TransfMode | undefined;
/** Compact human-readable notation for diagnostics and pretty-printing. */
export declare function formatDuality(sigma: Duality): string;
