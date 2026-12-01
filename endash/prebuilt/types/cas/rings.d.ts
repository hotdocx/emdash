/**
 * Phase H3 Typed CAS (Part 1): Exact Coefficient Domains (`BigInt` Z, Q, F_p)
 * and Euclidean / Field Algebraic Interfaces (`endash/src/cas/rings.ts`).
 *
 * Strict Isolation & Soundness Discipline:
 *   - 0 external npm dependencies (uses native V8 `BigInt`).
 *   - 0 floating-point operations (`number` is never used for ring elements).
 *   - Lives 100% outside the trusted `endash` kernel TCB.
 */
export type EndashCasErrorCode = 'DIV_BY_ZERO' | 'NON_UNIT' | 'NON_PRIME_MODULUS' | 'DIMENSION_MISMATCH' | 'INDEX_OUT_OF_BOUNDS' | 'NOT_CHAIN_COMPLEX' | 'RELATION_NOT_PRESERVED' | 'NOT_EXACT_AT_DEGREE' | 'CERTIFICATE_INVALID';
export declare class EndashCasError extends Error {
    readonly code: EndashCasErrorCode;
    constructor(code: EndashCasErrorCode, message: string);
}
export interface ExactRing<T> {
    readonly name: string;
    readonly zero: T;
    readonly one: T;
    eq(a: T, b: T): boolean;
    isZero(a: T): boolean;
    isOne(a: T): boolean;
    add(a: T, b: T): T;
    sub(a: T, b: T): T;
    neg(a: T): T;
    mul(a: T, b: T): T;
    fromBigInt(n: bigint): T;
    isUnit(a: T): boolean;
    invUnit(a: T): T;
    /** Canonical unit factor `u` so that `mul(u, a)` is canonical (e.g. non-negative in Z, monic in K[x]). */
    canonicalUnit(a: T): T;
    format(a: T): string;
}
export interface ExtendedGcdResult<T> {
    readonly g: T;
    readonly s: T;
    readonly t: T;
}
export interface EuclideanDomain<T> extends ExactRing<T> {
    /** Euclidean size (`-1n` for `0`, `>= 0n` for nonzero elements). */
    euclideanSize(a: T): bigint;
    /** Exact division with remainder: `a = add(mul(q, b), r)` with `r = 0` or `size(r) < size(b)`. */
    divRem(a: T, b: T): {
        readonly q: T;
        readonly r: T;
    };
    /** Exact division when `b` divides `a` (returns `null` if `r != 0`). */
    exactDiv(a: T, b: T): T | null;
    /** Canonical extended GCD `s*a + t*b = g` with `g` normalized by `canonicalUnit`. */
    xgcd(a: T, b: T): ExtendedGcdResult<T>;
}
export interface ExactField<T> extends EuclideanDomain<T> {
    inv(a: T): T;
    div(a: T, b: T): T;
}
export declare function absBigInt(n: bigint): bigint;
export declare function gcdBigInt(a: bigint, b: bigint): bigint;
export declare function xgcdBigInt(a: bigint, b: bigint): ExtendedGcdResult<bigint>;
/** Euclidean division on `bigint` with non-negative remainder `0 <= r < |b|`. */
export declare function euclideanDivRemBigInt(a: bigint, b: bigint): {
    readonly q: bigint;
    readonly r: bigint;
};
export declare const IntRing: EuclideanDomain<bigint>;
export interface BigRat {
    readonly num: bigint;
    readonly den: bigint;
}
export declare function mkRat(num: bigint, den?: bigint): BigRat;
export declare const RatField: ExactField<BigRat>;
export declare function mkFpField(p: bigint): ExactField<bigint>;
