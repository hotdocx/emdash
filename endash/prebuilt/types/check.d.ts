/**
 * Bidirectional Type, Universe, Mode & Duality Checker for `endash`.
 *
 * Enforces all six mathematical soundness invariants (`NC-1` through `NC-6`):
 * - `NC-1`: `CatLax(u)` (`isStrict = false`) vs `CatCart(u)` (`isStrict = true`);
 *   `comp-prod-fun`, `hom-rep-fun`, diagonal Cartesian `fapp0`, and curried
 *   Cartesian `lam-fun` require `isStrict === true` (`Cart` mode).
 * - `NC-2`: Exact `{ diff, tail }` duality checks; `dual-transf` checks
 *   `transfModeUnderDuality(mode, dual)` (rejecting `T` on lax transfors);
 *   `family-dual-fun` shifts the base by `familyBaseShift(dual)`.
 * - `NC-3`: Functor conversion uses `mkFunVar` (`convFun`), never collapsing
 *   1-object non-terminal categories to `TerminalCat`.
 * - `NC-4`: 2-periodic `Sigma(+)` / `Sigma(-)` checks `fam : base -> CatCart`
 *   (for `+`) and `fam : Dual(T, base) -> CatCart` (for `-`).
 * - `NC-5`: Bunched `;` vs `,` contexts track duality locks per stage; lax
 *   diagonal contraction and cross-stage exchange are rejected.
 */
import { CatTerm, NaturalCellTerm, Term, VarSym } from './ast';
import { BunchedContext, GlobalEnv } from './context';
import { CatProfile, TransfMode } from './duality';
import { displayedBodyMentionsVar, naturalCellMentionsVar } from './eval';
import { VCat, VFun, VGrpd, VGrpdWhnf, Value } from './value';
export type EndashTypeErrorCode = 'EXPECTED_STRICT_CAT' | 'EXPECTED_1STRICT_CAT' | 'EXPECTED_PSEUDO_CAT' | 'EXPECTED_STRUCT_CAT' | 'EXPECTED_TRANSFER_PSEUDO_CAT' | 'EXPECTED_CAT_UNIVERSE' | 'EXPECTED_GRPD' | 'EXPECTED_PI_GRPD' | 'EXPECTED_SIGMA_GRPD' | 'EXPECTED_FUNCTOR_TYPE' | 'EXPECTED_LAX_FUN_TYPE' | 'EXPECTED_TRANSF_TYPE' | 'TYPE_MISMATCH' | 'CATEGORY_MISMATCH' | 'FUNCTOR_ENDPOINT_MISMATCH' | 'UNIVERSE_LEVEL_MISMATCH' | 'INVALID_TRANSF_DUALITY' | 'INVALID_FUNCTORIAL_BODY' | 'INVALID_NATURAL_CELL' | 'INVALID_DISPLAYED_BODY' | 'INVALID_COMMA_LIFT';
export declare class EndashTypeError extends Error {
    readonly code: EndashTypeErrorCode;
    constructor(code: EndashTypeErrorCode, message: string);
}
export interface CheckedCat {
    readonly level: number;
    readonly isStrict: boolean;
    readonly catProfile: CatProfile;
    readonly val: VCat;
}
export declare function catProfileToGrpdU(profile: CatProfile, level: number): VGrpd;
export declare function grpdUToCatProfile(g: VGrpdWhnf): {
    readonly profile: CatProfile;
    readonly level: number;
} | undefined;
export interface CheckedGrpd {
    readonly level: number;
    readonly val: VGrpd;
}
export interface InferredTerm {
    readonly ty: VGrpd;
    readonly val: Value;
}
export declare function checkCat(ctx: BunchedContext, cat: CatTerm): CheckedCat;
export declare function checkGrpd(ctx: BunchedContext, term: Term): CheckedGrpd;
export declare function checkTerm(ctx: BunchedContext, term: Term, expectedTy: VGrpd): Value;
export declare function inferTerm(ctx: BunchedContext, term: Term): InferredTerm;
export declare function checkFunctorialObj(ctx: BunchedContext, term: Term, targetCat: VCat): Value;
export declare function checkNaturalCell(baseCtx: BunchedContext, mode: TransfMode, natSym: VarSym, domCat: VCat, codCat: VCat, srcFun: VFun, dstFun: VFun, cell: NaturalCellTerm): void;
/**
 * Typecheck a closed transparent definition `name : typeTerm := bodyTerm` in `globals`
 * and return the extended `GlobalEnv` caching its `VGrpd`, NbE `Value`, and transitive `axiomsUsed`.
 */
export declare function declareDef(globals: GlobalEnv, name: string, typeTerm: Term, bodyTerm: Term): GlobalEnv;
/**
 * Typecheck a closed theorem `name : typeTerm := proofTerm` in `globals`, seal its
 * runtime NbE value as `{ tag: 'n-global-opaque', name, ty }` (`NC-7a`), and record
 * its transitive `axiomsUsed` footprint (`NC-9a`).
 */
export declare function declareTheorem(globals: GlobalEnv, name: string, typeTerm: Term, proofTerm: Term): GlobalEnv;
/**
 * Typecheck a closed axiom `axiom name : typeTerm` in `globals`, seal its runtime NbE
 * value as `{ tag: 'n-global-opaque', name, ty }`, and seed `axiomsUsed` with `name`
 * (plus any axioms referenced in `typeTerm`) so `#print axioms` catches every transitive
 * dependency in O(1) (`NC-9a`).
 */
export declare function declareAxiom(globals: GlobalEnv, name: string, typeTerm: Term): GlobalEnv;
export { displayedBodyMentionsVar, naturalCellMentionsVar };
