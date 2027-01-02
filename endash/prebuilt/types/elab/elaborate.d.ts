/**
 * Bidirectional Elaborator & Declaration Frontend for `endash`.
 *
 * Translates untrusted `ElabTerm` / `ElabCatTerm` expressions (with implicit `{x}`
 * binders, `[C x]` typeclass constraints, holes `_`, named `(x := val)` overrides,
 * `@explicit` references, pair/structure projections, and implicit-endpoint
 * `StrictCat` operations) into explicit, metavariable-free kernel `Term`s, then
 * delegates final verification to the trusted kernel (`checkTerm`, `declareDef`,
 * `declareTheorem`).
 */
import { CatTerm, Term } from '../ast';
import { checkCat } from '../check';
import { VCat, VGrpd, Value } from '../value';
import { ElabBinder, ElabCatTerm, ElabTerm } from './elab_ast';
import { DefTransparency, ElabDeclInfo, ElabEnv, RegisteredBinder } from './env';
import { ElabSession, LocalVarEntry } from './unify';
export interface ElabResult {
    readonly term: Term;
    readonly tyTerm: Term;
    readonly tyVal: VGrpd;
    readonly val: Value;
}
export interface ElabDefOptions {
    readonly name: string;
    readonly binders?: readonly ElabBinder[];
    readonly ty?: ElabTerm;
    readonly body: ElabTerm;
    readonly isInstance?: boolean;
    readonly instanceClass?: string;
    readonly priority?: number;
    readonly isSimp?: boolean;
    readonly transparency?: DefTransparency;
}
export interface ElabTheoremOptions {
    readonly name: string;
    readonly binders?: readonly ElabBinder[];
    readonly ty: ElabTerm;
    readonly proof: ElabTerm;
    readonly isSimp?: boolean;
    readonly priority?: number;
}
export interface ElabAxiomOptions {
    readonly name: string;
    readonly binders?: readonly ElabBinder[];
    readonly ty: ElabTerm;
}
/**
 * Materialize any `sorry` placeholders recorded during `session` as explicitly
 * tracked kernel `axiom` declarations (`__sorry_N`) so the declaration still
 * typechecks cleanly while `printAxioms` / `assertAxiomFree` catches it (`NC-9a`).
 */
export declare function materializePendingSorries(session: ElabSession): void;
export declare function allocateSorryHole(session: ElabSession, locals: readonly LocalVarEntry[], expectedTy: VGrpd, label?: string, placeholder?: 'sorry' | 'goal'): {
    readonly term: Term;
    readonly val: Value;
};
/**
 * Solve all queued `[C ...]` typeclass goals in `session`.
 * Runs multiple passes if solving one instance refines metavariables in another.
 */
export declare function resolvePendingInstances(session: ElabSession, opportunistic?: boolean): void;
export declare function elaborateTerm(env: ElabEnv, surface: ElabTerm, expectedSurfaceTy?: ElabTerm): ElabResult;
/**
 * Elaborate and kernel-verify a transparent global `def` in `env`.
 */
export declare function elabDef(env: ElabEnv, opts: ElabDefOptions): ElabDeclInfo;
/**
 * Elaborate and kernel-verify an opaque global `theorem` in `env`.
 */
export declare function elabTheorem(env: ElabEnv, opts: ElabTheoremOptions): ElabDeclInfo;
/**
 * Elaborate and kernel-verify a global `axiom` declaration in `env` (`NC-9a`).
 */
export declare function elabAxiom(env: ElabEnv, opts: ElabAxiomOptions): ElabDeclInfo;
export declare function inferHeadClassName(tyTerm: Term): string | undefined;
export declare function elabGrpd(session: ElabSession, locals: readonly LocalVarEntry[], surface: ElabTerm): {
    readonly term: Term;
    readonly grpdVal: VGrpd;
    readonly level: number;
};
export declare function elabCat(session: ElabSession, locals: readonly LocalVarEntry[], catSurface: ElabCatTerm): {
    readonly catTerm: CatTerm;
    readonly catVal: VCat;
};
export interface InferredRaw {
    readonly term: Term;
    readonly val: Value;
    readonly tyVal: VGrpd;
    readonly binderSpecs: readonly RegisteredBinder[];
}
export declare function inferElab(session: ElabSession, locals: readonly LocalVarEntry[], surface: ElabTerm, autoInstantiate: boolean): {
    readonly term: Term;
    readonly val: Value;
    readonly tyVal: VGrpd;
};
export declare function trySyntacticFunctorCats(session: ElabSession, locals: readonly LocalVarEntry[], funTerm: Term): {
    readonly domT: CatTerm;
    readonly codT: CatTerm;
} | undefined;
export declare function inferElabRaw(session: ElabSession, locals: readonly LocalVarEntry[], surface: ElabTerm): InferredRaw;
export type InlineByRunner = (session: ElabSession, locals: readonly LocalVarEntry[], expectedTy: VGrpd, tactic: unknown, expectedTyTerm?: Term) => {
    readonly term: Term;
    readonly val: Value;
};
export declare function registerInlineByRunner(runner: InlineByRunner): void;
export declare function checkElab(session: ElabSession, locals: readonly LocalVarEntry[], surface: ElabTerm, rawExpectedTy: VGrpd, expectedTyTerm?: Term, compactPairs?: boolean): {
    readonly term: Term;
    readonly val: Value;
};
export declare function isOptionUnit(session: ElabSession, type: VGrpd): boolean;
export interface DecomposedHom {
    readonly catTerm: CatTerm;
    readonly catVal: VCat;
    readonly objTy: VGrpd;
    readonly srcTerm: Term;
    readonly srcVal: Value;
    readonly dstTerm: Term;
    readonly dstVal: Value;
}
export declare function decomposeHomGrpd(session: ElabSession, locals: readonly LocalVarEntry[], rawHomTy: VGrpd): DecomposedHom;
export declare function tryExtractHomEndpointTerms(session: ElabSession, locals: readonly LocalVarEntry[], cellTerm: Term): {
    readonly catTerm: CatTerm;
    readonly srcTerm: Term;
    readonly dstTerm: Term;
} | null;
export { checkCat };
