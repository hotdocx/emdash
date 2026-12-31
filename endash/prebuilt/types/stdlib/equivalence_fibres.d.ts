/**
 * Equivalences by contractible homotopy fibres. Everything here builds
 * ordinary Core. No extra equality rule or choice operation is required.
 */
import { Term } from '../ast';
export declare function homotopyFibreG(A: Term, B: Term, f: Term, b: Term): Term;
export declare function contractibleG(A: Term): Term;
export declare function isEquivMapG(A: Term, B: Term, f: Term): Term;
export declare function typeEquivG(A: Term, B: Term): Term;
export declare function mkTypeEquiv(A: Term, B: Term, f: Term, fibres: Term): Term;
export declare function equivEvidenceIsProp(A: Term, B: Term, f: Term, left: Term, right: Term): Term;
export declare function identityEquivG(A: Term): Term;
/** The centre selects the inverse and counit. The contraction supplies the unit. */
export declare function inverseDataOfEquiv(A: Term, B: Term, e: Term): Term;
export declare function isSetFromEquiv(A: Term, B: Term, e: Term, isSetB: Term): Term;
export declare function adjustCounit(A: Term, B: Term, f: Term, g: Term, eta: Term, eps: Term): Term;
/** ap f (eta a) = eps'(f a). No cancellation is assumed by conversion. */
export declare function adjustedTriangle(A: Term, B: Term, f: Term, g: Term, eta: Term, eps: Term, a: Term): Term;
/** Contract a fibre using the adjusted triangle, then recenter at the
 * original (g b, eps b) so both projections compute on the supplied data. */
export declare function isEquivByInverse(A: Term, B: Term, f: Term, g: Term, eta: Term, eps: Term): Term;
export declare function equivOfInverseData(A: Term, B: Term, raw: Term): Term;
export declare function equivTriangle(A: Term, B: Term, e: Term, a: Term): Term;
/** ap g (eps b) = eta (g b) for the very same extracted witnesses. */
export declare function inverseTriangle(A: Term, B: Term, e: Term, b: Term): Term;
/** Equality of the maps is enough for equality of the fibre packages. */
export declare function equivExt(A: Term, B: Term, left: Term, right: Term, path: Term): Term;
export declare function idToEquiv(A: Term, B: Term, p: Term, level?: number): Term;
export declare function inverseDataPath(A: Term, B: Term, d: Term, level?: number): Term;
export declare function equivPath(A: Term, B: Term, e: Term, level?: number): Term;
export declare function pathRoundTrip(A: Term, B: Term, p: Term, level?: number): Term;
export declare function equivalenceRoundTrip(A: Term, B: Term, e: Term, level?: number): Term;
