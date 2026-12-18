/**
 * Untrusted Polymorphic Elaboration Helpers for `v2.7.0` Weak `(∞, ω)` Categories,
 * First-Class Whole & Relative `Homd`, Coinductive `OmegaEquiv`, & Unary `LaxFun`
 * (`endash/src/elab/elab_weak_ops.ts`).
 *
 * Strict Trust Boundary:
 *   Every term / category produced here is immediately re-verified by the trusted
 *   kernel (`checkCat` / `inferTerm` in `src/check.ts`) after metavariable zonking.
 */
import { CatTerm } from '../ast';
import { VCat } from '../value';
import { ElabCatTerm, ElabTerm } from './elab_ast';
import { InferredRaw } from './elaborate';
import { ElabSession, LocalVarEntry } from './unify';
export declare function elabWeakCatSurface(session: ElabSession, locals: readonly LocalVarEntry[], catSurface: Extract<ElabCatTerm, {
    readonly tag: 'ec-homd' | 'ec-skew-lax' | 'ec-transfer-pseudo';
}>): {
    readonly catTerm: CatTerm;
    readonly catVal: VCat;
};
export declare function elabWeakOpTerm(session: ElabSession, locals: readonly LocalVarEntry[], op: string, cats: readonly ElabCatTerm[], args: readonly ElabTerm[]): InferredRaw;
