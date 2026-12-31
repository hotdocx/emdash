/**
 * Contextual NbE Pattern Unification, Readback & Zonking for `endash`.
 *
 * Implements higher-order Miller pattern unification over `endash`'s NbE semantic
 * value domain (`Value`, `VGrpd`, `VCat`) completely outside the trusted kernel:
 *   - Contextual metavariables `?m` carry negative `VarSym.id = -metaId` during
 *     elaboration and evaluate via `etaWrapNeutral` when unsolved or to their
 *     semantic `solutionVal` when solved.
 *   - `forceVal` / `forceGrpd` / `forceCat` dereference solved metavariables at
 *     neutral spine heads and replay stuck eliminators on demand.
 *   - `quoteVal` / `quoteGrpd` / `quoteCat` perform typed NbE readback, enforcing
 *     occurs checks (`META_OCCURS_CHECK`), bound-variable pattern checks
 *     (`META_NOT_PATTERN`), and lexical scope checks (`META_SCOPE_ESCAPE`).
 *   - `zonkTerm` / `zonkCatTerm` eliminate every metavariable before handing the
 *     resulting explicit `Term` to the trusted kernel `checkTerm`.
 */
import { CatTerm, Term, VarSym } from '../ast';
import { BunchedContext } from '../context';
import { Env, VCat, VCellSpine, VFun, VGluedHead, VGrpd, VGrpdWhnf, VNeutral, VPathSpine, VStructCatCore, VStructHomSpine, Value } from '../value';
import { Plicity } from './elab_ast';
import { ElabEnv } from './env';
export declare function registerGluedCatVal(rawV: Value, session?: ElabSession): VCat;
export interface LocalVarEntry {
    readonly sym: VarSym;
    readonly plicity: Plicity;
    readonly tyTerm: Term;
    readonly tyVal: VGrpd;
    readonly value: Value;
    readonly isLet: boolean;
    readonly letTerm?: Term;
    /** Source of a directed binder, used to select the total projection. */
    readonly directedDomain?: CatTerm;
    /** Leading binder plicities when this local variable has a `Pi` type. */
    readonly innerPlicities?: readonly Plicity[];
}
export interface MetaParamSpec {
    readonly origVarId: number;
    readonly paramSym: VarSym;
    readonly origTyTerm: Term;
    readonly domVal: VGrpd;
}
export interface MetaEntry {
    readonly id: number;
    readonly name: string;
    readonly metaSym: VarSym;
    readonly params: readonly MetaParamSpec[];
    readonly creationLocals: readonly LocalVarEntry[];
    readonly targetTy: VGrpd;
    readonly teleTy: VGrpd;
    readonly unsolvedVal: Value;
    readonly readOnly?: boolean;
    solutionBody?: Term;
    solutionTerm?: Term;
    solutionVal?: Value;
}
export interface PendingInstanceGoal {
    readonly metaId: number;
    readonly locals: readonly LocalVarEntry[];
    readonly goalTy: VGrpd;
}
export interface PendingSorryGoal {
    readonly placeholder: 'sorry' | 'goal';
    readonly metaId: number;
    readonly locals: readonly LocalVarEntry[];
    readonly label?: string;
}
export declare class ElabSession {
    readonly env: ElabEnv;
    readonly metas: Map<number, MetaEntry>;
    readonly namedHoles: Map<string, number>;
    readonly pendingInstances: PendingInstanceGoal[];
    readonly pendingSorries: PendingSorryGoal[];
    solvedMetaCount: number;
    forcedCache: WeakMap<object, object>;
    zonkedBodyCache: Map<number, Term>;
    /** Checked higher Hom boundaries retained through inferred Π abstraction. */
    readonly higherTypes: WeakMap<Term, Term>;
    zonkedTermCache: Map<number, Term>;
    readonly unfoldedIrreducibles: Set<string>;
    readonly knownStructCores: {
        readonly core: VStructCatCore;
        readonly gh: VGluedHead;
    }[];
    readonly wrappedGrpdFn: WeakMap<(arg: Value) => VGrpd, (arg: Value) => VGrpd>;
    readonly wrappedValFn: WeakMap<(arg: Value) => Value, (arg: Value) => Value>;
    private _reversedDefGlobals;
    private _unaryStructCatGlobals;
    private _nextMetaId;
    private _nextProbeLvl;
    recordKnownStructCore(core: VStructCatCore, gh: VGluedHead): void;
    allowUnfoldIrreducible(fullName: string): void;
    isIrreducibleUnfolded(fullName: string): boolean;
    isLockedIrreducible(fullName: string): boolean;
    wrapCod(fn: (arg: Value) => VGrpd): (arg: Value) => VGrpd;
    wrapValFn(fn: (arg: Value) => Value): (arg: Value) => Value;
    constructor(env: ElabEnv, parentSession?: ElabSession);
    freshProbeLevel(): number;
    getReversedDefGlobals(): readonly import('../context').GlobalDeclEntry[];
    getUnaryStructCatGlobals(): readonly {
        readonly entry: import('../context').GlobalDeclEntry;
        readonly domTy: VGrpd;
        readonly level: number;
    }[];
    saveSnapshot(): {
        readonly metaIds: ReadonlySet<number>;
        readonly solvedIds: ReadonlySet<number>;
        readonly namedHolesEntries: readonly (readonly [string, number])[];
        readonly pendingInstancesLen: number;
        readonly pendingSorriesLen: number;
        readonly solvedMetaCount: number;
        readonly nextMetaId: number;
    };
    restoreSnapshot(snap: ReturnType<ElabSession['saveSnapshot']>): void;
    /** Build an evaluation `Env` combining globals (`O(1)` shared), metas, and `locals`. */
    buildEvalEnv(locals: readonly LocalVarEntry[]): Env;
    buildBunchedContext(locals: readonly LocalVarEntry[], includeUnsolvedMetas?: boolean): BunchedContext;
    /**
     * Allocate a fresh contextual metavariable `?m[x_1, ..., x_r] : expectedTy`
     * over all non-`let` variables in `locals`.
     */
    freshMeta(locals: readonly LocalVarEntry[], expectedTy: VGrpd, hintName?: string, expectedTyTerm?: Term): {
        readonly metaId: number;
        readonly term: Term;
        readonly val: Value;
    };
    registerSolution(meta: MetaEntry, extraParams: readonly {
        readonly sym: VarSym;
        readonly domTerm: Term;
    }[], bodyTerm: Term): void;
    solveMetaInCreationScope(metaId: number, termInLocals: Term): void;
}
export declare function forceCat(session: ElabSession, cat: VCat): VCat;
export declare function asGrpdVal(v: Value): VGrpd;
export declare function forceGrpd(session: ElabSession, rawG: VGrpd): VGrpdWhnf;
export declare function forcePathSpine(session: ElabSession, spine: VPathSpine): VPathSpine;
export declare function forceCellSpine(session: ElabSession, spine: VCellSpine): VCellSpine;
export declare function forceStructHomSpine(session: ElabSession, spine: VStructHomSpine): VStructHomSpine;
export declare function forceVal(session: ElabSession, v: Value): Value;
export interface DeltaFilter {
    /** Explicit allow-list (`only [f, g]`); when defined, ONLY listed defs unfold. */
    readonly allow?: ReadonlySet<string>;
    /** Explicit block-list (`-[f, g]`); listed defs NEVER unfold. */
    readonly block?: ReadonlySet<string>;
    /** Constructor-guarded `@[simpl_nomatch]` refolding (`true` for `#probe` and `cbn`). */
    readonly nomatch: boolean;
    /** Unfold a single head layer only (`true` for `unfold f`). */
    readonly singleStepOnly?: boolean;
}
export interface QuoteOptions {
    /** When solving `?m`, reject any occurrence of `-solvingMetaId` (`META_OCCURS_CHECK`). */
    readonly solvingMetaId?: number;
    /**
     * When solving `?m[x_1, ..., x_k] = rhs`, maps allowed local `varId -> formalParamSym`.
     * Any positive local `varId` NOT in `allowedPatternVars` (and not a bound binder
     * introduced inside `quote*`) triggers `META_SCOPE_ESCAPE` / `META_NOT_PATTERN`.
     */
    readonly allowedPatternVars?: ReadonlyMap<number, VarSym>;
    /** Duplicate variables in `?m[x, x]` — valid iff `rhs` does not mention `x`. */
    readonly forbiddenDupVars?: ReadonlySet<number>;
    /** General readback mode: maps in-scope local `varId -> VarSym`. */
    readonly localSymMap?: ReadonlyMap<number, VarSym>;
    /** When true, unfold `v-glued` / `g.glued` definitions during readback (used as tactic WHNF fallback). */
    readonly unfoldGlued?: boolean;
    /** Selective delta-reduction & `@[simpl_nomatch]` filter for `#probe`, `cbn`, `dsimp`, and `unfold`. */
    readonly deltaFilter?: DeltaFilter;
    /** Single-step guard preventing cyclic `flip-gray-fun` re-quoting on genuinely ill-staged terms. */
    readonly insideFlipQuote?: boolean;
    /** Functorial binders introduced by Cartesian readback. */
    readonly funBinders?: readonly number[];
    /** Active comma decompositions along this readback branch only. */
    readonly commaParents?: ReadonlySet<VFun>;
    /** Bound object variables introduced under `quoteGrpd`/`quoteVal` Pi/Sigma binders for `StructCat` head recovery. */
    readonly boundObjVars?: readonly {
        readonly val: Value;
        readonly ty: VGrpd;
    }[];
}
export declare function quoteCat(session: ElabSession, locals: readonly LocalVarEntry[], rawCat: VCat, opts: QuoteOptions): CatTerm;
export declare const composedFunctorHintMap: WeakMap<VFun, {
    readonly dom: VCat;
    readonly mid: VCat;
    readonly cod: VCat;
    readonly gVal: Value;
    readonly fVal: Value;
}>;
export declare function registerComposedFunctorHint(compRes: Value, gRaw: Value, fRaw: Value): Value;
export declare function quoteGrpd(session: ElabSession, locals: readonly LocalVarEntry[], rawGrpd: VGrpd, opts: QuoteOptions): Term;
export declare function quoteVal(session: ElabSession, locals: readonly LocalVarEntry[], rawTy: VGrpd, rawVal: Value, opts: QuoteOptions): Term;
export declare function observationTypeTerm(term: Term): Term | undefined;
export declare function quoteNeutral(session: ElabSession, locals: readonly LocalVarEntry[], ne: VNeutral, opts: QuoteOptions): Term;
/** Public convenience readback in `locals` scope (used by `match.ts` & `tactics.ts`). */
export declare function readbackGrpd(session: ElabSession, locals: readonly LocalVarEntry[], g: VGrpd): Term;
export declare function readbackGrpdUnfolded(session: ElabSession, locals: readonly LocalVarEntry[], g: VGrpd): Term;
export declare function readbackGrpdOuterUnfolded(session: ElabSession, locals: readonly LocalVarEntry[], rawG: VGrpd): Term;
export declare function readbackVal(session: ElabSession, locals: readonly LocalVarEntry[], ty: VGrpd, v: Value): Term;
export declare function readbackValUnfolded(session: ElabSession, locals: readonly LocalVarEntry[], ty: VGrpd, v: Value): Term;
export declare function readbackGrpdWithDeltaFilter(session: ElabSession, locals: readonly LocalVarEntry[], g: VGrpd, deltaFilter: DeltaFilter): Term;
export declare function quoteGluedWithFilter(session: ElabSession, locals: readonly LocalVarEntry[], ty: VGrpd, v: Value, deltaFilter: DeltaFilter): Term;
export declare function readbackCat(session: ElabSession, locals: readonly LocalVarEntry[], cat: VCat): CatTerm;
export declare function unifyCat(session: ElabSession, locals: readonly LocalVarEntry[], rawC1: VCat, rawC2: VCat): void;
export declare function unifyGrpd(session: ElabSession, locals: readonly LocalVarEntry[], rawG1: VGrpd, rawG2: VGrpd, allowUniverseSubtyping?: boolean, onStrictSubtyping?: () => void): void;
export declare function unifyVal(session: ElabSession, locals: readonly LocalVarEntry[], rawTy: VGrpd, rawV1: Value, rawV2: Value): void;
type PrefixPair = (t: Extract<Term, {
    tag: 'pair-grpd';
}>) => Term | undefined;
export declare function substDirectedVars<T extends Term | CatTerm>(node: T, map: ReadonlyMap<number, Term>, prefix: PrefixPair): T;
export declare function substCatVars(cat: CatTerm, map: ReadonlyMap<number, Term>): CatTerm;
export declare function substTermVars(term: Term, map: ReadonlyMap<number, Term>): Term;
export declare function zonkCatTerm(session: ElabSession, cat: CatTerm, allowUnsolved?: boolean): CatTerm;
export declare function zonkTerm(session: ElabSession, term: Term, allowUnsolved?: boolean): Term;
export declare function trySynthesizeStructCodBaseHomIsSetTerm(session: ElabSession, locals: readonly LocalVarEntry[], codCore: VStructCatCore, opts?: QuoteOptions, depth?: number): Term | undefined;
export declare function trySynthesizeStrictCatHomIsSetTerm(session: ElabSession, locals: readonly LocalVarEntry[], codVal: VCat): Term | undefined;
export {};
