/**
 * Phase H3 Typed CAS (Part 2): Univariate Euclidean Polynomials `K[x]` &
 * Multivariate Polynomial Rings `R[x_1, ..., x_n]` (`lex` / `degrevlex`)
 * (`endash/src/cas/poly.ts`).
 *
 * Strict Isolation & Soundness Discipline:
 *   - 0 external npm dependencies; exact coefficient rings/fields only.
 *   - `UnivariatePolyRing<K>` implements `EuclideanDomain<UniPoly<K>>` over any
 *     `ExactField<K>` (e.g. `RatField` Q[x] or `mkFpField(p)` F_p[x]), enabling
 *     certificate-producing HNF and SNF uniformly over Z and K[x]!
 */
import { EuclideanDomain, ExactField, ExactRing } from './rings';
/** Canonical dense low-to-high polynomial `coeffs[0] + coeffs[1]*x + ...` with no trailing zeros. */
export interface UniPoly<K> {
    readonly coeffs: readonly K[];
}
export interface UnivariatePolyRing<K> extends EuclideanDomain<UniPoly<K>> {
    readonly field: ExactField<K>;
    readonly varName: string;
    readonly gen: UniPoly<K>;
    constPoly(c: K): UniPoly<K>;
    fromCoeffs(coeffs: readonly K[]): UniPoly<K>;
    degree(p: UniPoly<K>): number;
    leadCoeff(p: UniPoly<K>): K;
    monic(p: UniPoly<K>): UniPoly<K>;
    scale(c: K, p: UniPoly<K>): UniPoly<K>;
    evalAt(p: UniPoly<K>, x: K): K;
}
export declare function mkUnivariatePolyRing<K>(field: ExactField<K>, varName?: string): UnivariatePolyRing<K>;
export type Monomial = readonly number[];
export type MonomialOrder = 'lex' | 'degrevlex';
export interface MultiTerm<C> {
    readonly coeff: C;
    readonly exp: Monomial;
}
/** Canonical sparse polynomial with nonzero terms sorted strictly descending by `order`. */
export interface MultiPoly<C> {
    readonly terms: readonly MultiTerm<C>[];
}
export interface MultivariateDivisionResult<C> {
    readonly quotients: readonly MultiPoly<C>[];
    readonly remainder: MultiPoly<C>;
}
export interface MultivariatePolyRing<C> extends ExactRing<MultiPoly<C>> {
    readonly coeffRing: ExactRing<C>;
    readonly varNames: readonly string[];
    readonly order: MonomialOrder;
    readonly vars: readonly MultiPoly<C>[];
    readonly zeroMonomial: Monomial;
    compareMonomials(a: Monomial, b: Monomial): number;
    monomialAdd(a: Monomial, b: Monomial): Monomial;
    monomialDivides(divisor: Monomial, target: Monomial): boolean;
    monomialSub(target: Monomial, divisor: Monomial): Monomial;
    monomialLcm(a: Monomial, b: Monomial): Monomial;
    constPoly(c: C): MultiPoly<C>;
    monomial(coeff: C, exp: Monomial): MultiPoly<C>;
    fromTerms(terms: readonly MultiTerm<C>[]): MultiPoly<C>;
    leadTerm(p: MultiPoly<C>): MultiTerm<C> | null;
    leadMonomial(p: MultiPoly<C>): Monomial | null;
    leadCoeff(p: MultiPoly<C>): C;
    scale(c: C, p: MultiPoly<C>): MultiPoly<C>;
    mulTerm(t: MultiTerm<C>, p: MultiPoly<C>): MultiPoly<C>;
    /** Exact multivariate division over a field coefficient ring (`f = sum_i q_i * g_i + r`). */
    divRemGenerators(field: ExactField<C>, f: MultiPoly<C>, generators: readonly MultiPoly<C>[]): MultivariateDivisionResult<C>;
}
export declare function mkMultivariatePolyRing<C>(coeffRing: ExactRing<C>, varNames: readonly string[], order?: MonomialOrder): MultivariatePolyRing<C>;
