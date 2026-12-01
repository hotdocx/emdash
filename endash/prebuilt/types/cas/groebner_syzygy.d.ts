/**
 * Phase H3 Typed CAS (Part 5): Certificate-Producing Buchberger Gröbner Bases,
 * Ideal Membership Cofactors, & Schreyer Syzygy Modules (`endash/src/cas/groebner_syzygy.ts`).
 *
 * Every basis element carries an explicit polynomial transformation row over the
 * input generators (`G = liftMatrix * F` and `F = backMatrix * G`), and every
 * syzygy column is verified to annihilate `F` (`row(F) * syzBasis = 0`)!
 */
import { DenseMatrix } from './matrix';
import { MultiPoly, MultivariatePolyRing } from './poly';
import { ExactField } from './rings';
export interface GroebnerCertificate<C> {
    readonly basis: readonly MultiPoly<C>[];
    /** `s x m` matrix over `ring` such that `col(basis) = liftMatrix * col(generators)`. */
    readonly liftMatrix: DenseMatrix<MultiPoly<C>>;
    /** `m x s` matrix over `ring` such that `col(generators) = backMatrix * col(basis)`. */
    readonly backMatrix: DenseMatrix<MultiPoly<C>>;
}
export interface IdealMembershipCertificate<C> {
    readonly inIdeal: boolean;
    readonly remainder: MultiPoly<C>;
    /** Length-`m` cofactors `[c_0, ..., c_{m-1}]` with `h = sum_j c_j * generators[j]` when `inIdeal`. */
    readonly cofactors: readonly MultiPoly<C>[] | null;
}
export interface SyzygyCertificate<C> {
    /** `m x k` matrix over `ring` whose columns generate `Syz(generators)` (`row(F) * basis = 0`). */
    readonly basis: DenseMatrix<MultiPoly<C>>;
    readonly groebner: GroebnerCertificate<C>;
}
/**
 * Compute a monic reduced Gröbner basis of `generators` over `ring` (with field coefficients),
 * tracking exact transformation matrices `liftMatrix` (`G = L * F`) and `backMatrix` (`F = B * G`).
 */
export declare function groebnerBasis<C>(field: ExactField<C>, ring: MultivariatePolyRing<C>, generators: readonly MultiPoly<C>[]): GroebnerCertificate<C>;
/**
 * Decide ideal membership `h in <generators>` and produce exact cofactors `c_j` over
 * the ORIGINAL `generators` when `inIdeal === true`.
 */
export declare function idealMember<C>(field: ExactField<C>, ring: MultivariatePolyRing<C>, generators: readonly MultiPoly<C>[], gb: GroebnerCertificate<C>, h: MultiPoly<C>): IdealMembershipCertificate<C>;
/**
 * Schreyer's theorem: compute a complete generating matrix (`m x k`) for `Syz(generators)`.
 */
export declare function syzygyModule<C>(field: ExactField<C>, ring: MultivariatePolyRing<C>, generators: readonly MultiPoly<C>[]): SyzygyCertificate<C>;
