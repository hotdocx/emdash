/**
 * Untrusted Surface AST & Structured Error Types for `endash` Elaboration.
 *
 * Strict Trust Boundary:
 *   All constructs in `endash/src/elab/*` are UNTRUSTED usability conveniences
 *   (implicit arguments, metavariables, namespaces, structures, typeclasses,
 *   pattern matching, and tactics). Every elaborated declaration must zonk to a
 *   100% metavariable-free kernel `Term` / `CatTerm` and pass the trusted kernel
 *   typechecker (`checkTerm` / `declareDef` / `declareTheorem`).
 */
import { CatTerm, CommaMode, SigmaPolarity, Term, VarSym } from '../ast';
import type { SourceSpan } from '../parser/span';
import { Duality, NonCartTransfMode, TransfMode } from '../duality';
export type EndashElabErrorCode = 'UNKNOWN_IDENT' | 'AMBIGUOUS_IDENT' | 'DUPLICATE_DECL' | 'UNIFICATION_MISMATCH' | 'META_OCCURS_CHECK' | 'META_SCOPE_ESCAPE' | 'META_NOT_PATTERN' | 'UNSOLVED_META' | 'PLICITY_MISMATCH' | 'EXPECTED_GRPD' | 'EXPECTED_FUNCTION' | 'EXPECTED_PAIR_OR_STRUCT' | 'EXPECTED_CAT' | 'EXPECTED_FUNCTOR' | 'EXPECTED_TRANSF' | 'EXPECTED_HOM_CELL' | 'LAX_DIAGONAL_FORBIDDEN' | 'TYPECLASS_MISSING' | 'TYPECLASS_AMBIGUOUS' | 'TYPECLASS_CYCLE' | 'TYPECLASS_FUEL_EXHAUSTED' | 'NON_EXHAUSTIVE_MATCH' | 'INVALID_MATCH_PATTERN' | 'SUBTYPE_EXT_REQUIRES_ISPROP' | 'TACTIC_FAILURE' | 'AXIOM_TAINTED' | 'DUPLICATE_TAG' | 'UNKNOWN_TAG';
export declare class EndashElabError extends Error {
    readonly code: EndashElabErrorCode;
    constructor(code: EndashElabErrorCode, message: string);
}
/** Retain a narrower source location when the command wraps an elaboration error. */
export declare function atSource<T>(span: SourceSpan | undefined, check: () => T): T;
export type Plicity = 'explicit' | 'implicit' | 'instance';
export interface ElabBinder {
    readonly name: string;
    readonly plicity: Plicity;
    /** Optional on lambdas and Pi binders; omitted types allocate a fresh `Grpd` hole. */
    readonly ty?: ElabTerm;
}
export interface ElabArg {
    readonly plicity?: Plicity;
    /** Named override `(x := val)` matching a parameter binder by name. */
    readonly name?: string;
    readonly value: ElabTerm;
}
export type ElabCatTerm = {
    readonly tag: 'ec-core';
    readonly cat: CatTerm;
} | {
    readonly tag: 'ec-term';
    readonly term: ElabTerm;
} | {
    readonly tag: 'ec-dual';
    readonly dual: Duality;
    readonly inner: ElabCatTerm;
} | {
    readonly tag: 'ec-path';
    readonly grpd: ElabTerm;
} | {
    readonly tag: 'ec-product';
    readonly fst: ElabCatTerm;
    readonly snd: ElabCatTerm;
} | {
    readonly tag: 'ec-functor';
    readonly mode: TransfMode;
    readonly dom: ElabCatTerm;
    readonly cod: ElabCatTerm;
} | {
    readonly tag: 'ec-hom';
    readonly cat?: ElabCatTerm;
    readonly src: ElabTerm;
    readonly dst: ElabTerm;
} | {
    readonly tag: 'ec-pathout';
    readonly cat: ElabCatTerm;
    readonly src: ElabTerm;
} | {
    readonly tag: 'ec-sigma';
    readonly pol: SigmaPolarity;
    readonly base: ElabCatTerm;
    /** Without a binder, fam is the whole functor. With one, it is the fibre body. */
    readonly binder?: string;
    readonly fam: ElabTerm;
} | {
    readonly tag: 'ec-disp-sigma';
    readonly pol: SigmaPolarity;
    readonly base: ElabCatTerm;
    readonly fam: ElabTerm;
} | {
    readonly tag: 'ec-comma';
    readonly mode: CommaMode;
    readonly leftFun: ElabTerm;
    readonly rightFun: ElabTerm;
} | {
    readonly tag: 'ec-struct';
    readonly base: ElabCatTerm;
    readonly dObj: ElabTerm;
    readonly dHom: ElabTerm;
    readonly dHomIsProp: ElabTerm;
    readonly dId: ElabTerm;
    readonly dComp: ElabTerm;
} | {
    readonly tag: 'ec-homd';
    readonly pol: SigmaPolarity;
    readonly laxFam: boolean;
    readonly base: ElabCatTerm;
    readonly srcFam: ElabTerm;
    readonly dstFam: ElabTerm;
    readonly dispMap: ElabTerm;
    readonly xObj: ElabTerm;
    readonly srcFib: ElabTerm;
    readonly yObj: ElabTerm;
    readonly dstFib: ElabTerm;
    readonly baseArrow: ElabTerm;
};
export type ElabTerm = {
    /** Local variable or namespace-resolved global symbol (`@name` sets `explicitAll: true`). */
    readonly tag: 'e-ident';
    readonly name: string;
    readonly explicitAll?: boolean;
} | {
    /** Direct hygienic bound variable reference for macro/tactic expansion. */
    readonly tag: 'e-sym';
    readonly sym: VarSym;
} | {
    /** Metavariable hole `_` or named hole `?h`. */
    readonly tag: 'e-hole';
    readonly name?: string;
} | {
    readonly tag: 'e-grpd-u';
    readonly level: number;
} | {
    readonly tag: 'e-strict-cat-u';
    readonly level: number;
} | {
    readonly tag: 'e-gray-cat-u';
    readonly level: number;
} | {
    readonly tag: 'e-empty';
} | {
    readonly tag: 'e-unit';
} | {
    readonly tag: 'e-tt';
} | {
    readonly tag: 'e-bool';
} | {
    readonly tag: 'e-bool-lit';
    readonly value: boolean;
} | {
    readonly tag: 'e-nat';
} | {
    readonly tag: 'e-nat-lit';
    readonly value: number;
} | {
    readonly tag: 'e-circle';
} | {
    readonly tag: 'e-sorry';
    readonly label?: string;
} | {
    readonly tag: 'e-sum';
    readonly left: ElabTerm;
    readonly right: ElabTerm;
} | {
    readonly tag: 'e-list';
    readonly elem: ElabTerm;
} | {
    readonly tag: 'e-list-lit';
    readonly elems: readonly ElabTerm[];
    readonly elemTy?: ElabTerm;
} | {
    readonly tag: 'e-pi';
    readonly binders: readonly ElabBinder[];
    readonly body: ElabTerm;
} | {
    readonly tag: 'e-sigma';
    readonly name: string;
    readonly fst: ElabTerm;
    readonly snd: ElabTerm;
} | {
    readonly tag: 'e-lam';
    readonly weak?: true;
    readonly binders: readonly ElabBinder[];
    readonly body: ElabTerm;
} | {
    readonly tag: 'e-app';
    readonly fn: ElabTerm;
    readonly args: readonly ElabArg[];
} | {
    readonly tag: 'e-let';
    readonly name: string;
    readonly ty?: ElabTerm;
    readonly val: ElabTerm;
    readonly body: ElabTerm;
} | {
    readonly tag: 'e-ann';
    readonly term: ElabTerm;
    readonly ty: ElabTerm;
} | {
    readonly tag: 'e-path-view';
    readonly index: ElabTerm;
    readonly family: ElabTerm;
} | {
    readonly tag: 'e-equiv-type';
    readonly raw: boolean;
    readonly left: ElabTerm;
    readonly right: ElabTerm;
    readonly map?: ElabTerm;
} | {
    /** Identity type `lhs = rhs` with optional/inferred carrier type `ty`. */
    readonly tag: 'e-eq';
    readonly ty?: ElabTerm;
    readonly lhs: ElabTerm;
    readonly rhs: ElabTerm;
} | {
    /** Reflexivity `rfl` with inferred carrier type and endpoint. */
    readonly tag: 'e-refl';
    readonly ty?: ElabTerm;
    readonly val?: ElabTerm;
} | {
    /** Anonymous constructor `⟨fst, snd⟩` for `Sigma` / `Prod` / `Subtype` / `Fin` / structures. */
    readonly tag: 'e-pair';
    readonly fst: ElabTerm;
    readonly snd: ElabTerm;
} | {
    /** Field / pair projection `target.fst`, `target.snd`, or `target.fieldName`. */
    readonly tag: 'e-proj';
    readonly target: ElabTerm;
    readonly field: string;
} | {
    /** Boolean `if cond then thenBr else elseBr`. */
    readonly tag: 'e-if';
    readonly cond: ElabTerm;
    readonly thenBr: ElabTerm;
    readonly elseBr: ElabTerm;
} | {
    readonly tag: 'e-cat-as-term';
    readonly cat: ElabCatTerm;
} | {
    readonly tag: 'e-cat-obj';
    readonly cat: ElabCatTerm;
} | {
    /** Morphism carrier `Obj(Hom_C(src, dst))` with optional inferred `cat`. */
    readonly tag: 'e-cat-hom';
    readonly cat?: ElabCatTerm;
    readonly src: ElabTerm;
    readonly dst: ElabTerm;
} | {
    /** Identity 1-cell `id_C(x)` with optional inferred `cat` and `obj`. */
    readonly tag: 'e-cat-id';
    readonly cat?: ElabCatTerm;
    readonly obj?: ElabTerm;
} | {
    /** Diagrammatic/categorical composition `comp(g, f) = g o f` with optional explicit endpoints. */
    readonly tag: 'e-cat-comp';
    readonly cat?: ElabCatTerm;
    readonly src?: ElabTerm;
    readonly mid?: ElabTerm;
    readonly dst?: ElabTerm;
    readonly g: ElabTerm;
    readonly f: ElabTerm;
} | {
    /** Object action `F.map0(x)` of a functor `F : Functor(A, B)`. */
    readonly tag: 'e-cat-fapp0';
    readonly fun: ElabTerm;
    readonly obj: ElabTerm;
} | {
    /** Morphism action `F.map1(p)` of a functor `F : Functor(A, B)` with inferred endpoints. */
    readonly tag: 'e-cat-fapp1';
    readonly fun: ElabTerm;
    readonly src?: ElabTerm;
    readonly dst?: ElabTerm;
    readonly cell: ElabTerm;
} | {
    readonly tag: 'e-based-cone';
    readonly pol: SigmaPolarity;
    readonly ambient: ElabCatTerm;
    readonly anchor: ElabTerm;
} | {
    readonly tag: 'e-boundary-family';
    readonly schema: ElabTerm;
    readonly left: ElabTerm;
    readonly right: ElabTerm;
} | {
    readonly tag: 'e-boundary-intro';
    readonly type: ElabTerm;
    readonly body: ElabTerm;
} | {
    readonly tag: 'e-boundary-read';
    readonly type: ElabTerm;
    readonly field: ElabTerm;
    readonly index: ElabTerm;
} | {
    readonly tag: 'e-m-type';
    readonly level: number;
    readonly base: ElabTerm;
    readonly shapes: ElabTerm;
    readonly positions: ElabTerm;
    readonly next: ElabTerm;
    readonly index: ElabTerm;
} | {
    readonly tag: 'e-m-corec';
    readonly level: number;
    readonly type: ElabTerm;
    readonly states: ElabTerm;
    readonly step: ElabTerm;
    readonly seed: ElabTerm;
} | {
    readonly tag: 'e-m-out';
    readonly type: ElabTerm;
    readonly tree: ElabTerm;
} | {
    readonly tag: 'e-m-in';
    readonly type: ElabTerm;
    readonly entry: ElabTerm;
} | {
    readonly tag: 'e-hom-action';
    readonly fun: ElabTerm;
    readonly anchor: ElabTerm;
} | {
    readonly tag: 'e-forget-strict';
    readonly targetMode: 'lax' | 'oplax';
    readonly transf: ElabTerm;
} | {
    /** Component `alpha.at(x)` of a transformation `alpha : Transf(mode, A, B, F, G)`. */
    readonly tag: 'e-cat-tapp0';
    readonly transf: ElabTerm;
    readonly obj: ElabTerm;
} | {
    /**
     * Off-diagonal laxity `alpha.onCell(p)` for `mode = 'lax' | 'oplax'`.
     * Fails closed with `LAX_DIAGONAL_FORBIDDEN` if misused as a bogus diagonal (`NC-1`).
     */
    readonly tag: 'e-cat-tapp1';
    readonly mode?: TransfMode;
    readonly transf: ElabTerm;
    readonly src?: ElabTerm;
    readonly dst?: ElabTerm;
    readonly cell: ElabTerm;
} | {
    /** Constant transformation `constTransf(mode, dom, cod, srcObj, dstObj, arrow)`. */
    readonly tag: 'e-const-transf';
    readonly mode: TransfMode;
    readonly dom: ElabCatTerm;
    readonly cod: ElabCatTerm;
    readonly srcObj: ElabTerm;
    readonly dstObj: ElabTerm;
    readonly arrow: ElabTerm;
} | {
    /** Whole curried Gray postcomposition `[B, D]_lax -> Functor_lax([A, B]_cart, [A, D]_lax)`. */
    readonly tag: 'e-comp-gray-cart';
    readonly a: ElabCatTerm;
    readonly b: ElabCatTerm;
    readonly d: ElabCatTerm;
} | {
    /** Whole Crans–Gray biclosed enriched composition `[B, D]_m -> Functor_m([A, B]_m, [A, D]_m)`. */
    readonly tag: 'e-comp-gray';
    readonly mode: NonCartTransfMode;
    readonly a: ElabCatTerm;
    readonly b: ElabCatTerm;
    readonly d: ElabCatTerm;
} | {
    /** Crans–Gray biclosed factor-swap transpose `flipGray` / `unflipGray`. */
    readonly tag: 'e-flip-gray';
    readonly dir: 'to-right' | 'to-left';
    readonly x: ElabCatTerm;
    readonly y: ElabCatTerm;
    readonly z: ElabCatTerm;
    readonly fun: ElabTerm;
} | {
    /** A directed total. Explicit Sigma signs constrain each extension. */
    readonly tag: 'e-directed-context';
    readonly pol?: SigmaPolarity;
    readonly stages: readonly {
        readonly name: string;
        readonly dom: ElabCatTerm;
    }[];
} | {
    readonly tag: 'e-movement';
    readonly stages: readonly {
        readonly name: string;
        readonly dom: ElabCatTerm;
        readonly span?: SourceSpan;
    }[];
    readonly cartesian: boolean;
    readonly cod: ElabCatTerm;
    readonly body: ElabTerm;
    readonly codSpan: SourceSpan;
    readonly span: SourceSpan;
} | {
    readonly tag: 'e-lam-gray-fun';
    readonly mode: NonCartTransfMode;
    readonly stages: readonly {
        readonly name: string;
        readonly dom: ElabCatTerm;
    }[];
    readonly cod: ElabCatTerm;
    readonly body: ElabTerm;
} | {
    /** Single-binder functorial abstraction `fun^f (x : A) : B => body` supporting open local environments. */
    readonly tag: 'e-lam-fun';
    readonly name: string;
    readonly dom: ElabCatTerm;
    readonly cod: ElabCatTerm;
    readonly body: ElabTerm;
} | {
    /** Whole Hom-functor `homFun F x y : Functor(Hom_A(x, y), Hom_B(F x, F y))` (`fapp1`). */
    readonly tag: 'e-cat-fapp1-fun';
    readonly fun: ElabTerm;
    readonly src: ElabTerm;
    readonly dst: ElabTerm;
} | {
    /** Project the compatibility of an already checked higher cell. */
    readonly tag: 'e-modif-cylinder';
    readonly modification: ElabTerm;
    readonly srcObj: ElabTerm;
    readonly dstObj: ElabTerm;
} | {
    /** Emergent laxity transformation `tlaxity α x y` on `Hom_A(x, y) -> Hom_B(F0 x, F1 y)`. */
    readonly tag: 'e-cat-tlaxity';
    readonly transf: ElabTerm;
    readonly srcObj: ElabTerm;
    readonly dstObj: ElabTerm;
} | {
    /** Strict naturality equality `strictNatEq α x y p : F1(p) ∘ α(x) = α(y) ∘ F0(p)`. */
    readonly tag: 'e-cat-strict-nat-eq';
    readonly strictTransf: ElabTerm;
    readonly srcObj: ElabTerm;
    readonly dstObj: ElabTerm;
    readonly arrow: ElabTerm;
} | {
    /** Directed interval diagram constructor `walkingArrowRec C a b f : Functor(WalkingArrow, C)`. */
    readonly tag: 'e-walking-arrow-rec';
    readonly cod: ElabCatTerm;
    readonly zeroObj: ElabTerm;
    readonly oneObj: ElabTerm;
    readonly segCell: ElabTerm;
} | {
    /** Directed interval lax/oplax transformation constructor `walkingArrowIndTransf`. */
    readonly tag: 'e-walking-arrow-ind-transf';
    readonly mode: NonCartTransfMode;
    readonly cod: ElabCatTerm;
    readonly srcFun: ElabTerm;
    readonly dstFun: ElabTerm;
    readonly zeroCell: ElabTerm;
    readonly oneCell: ElabTerm;
    readonly segCell: ElabTerm;
} | {
    readonly tag: 'e-sigma-reindex';
    readonly pol: SigmaPolarity;
    readonly dom: ElabCatTerm;
    readonly base: ElabCatTerm;
    readonly sub: ElabTerm;
    readonly fam: ElabTerm;
} | {
    readonly tag: 'e-disp-fst' | 'e-sigma-fst';
    readonly pol: SigmaPolarity;
    readonly base: ElabCatTerm;
    readonly fam: ElabTerm;
} | {
    readonly tag: 'e-disp-intro' | 'e-sigma-intro';
    readonly pol: SigmaPolarity;
    readonly base: ElabCatTerm;
    readonly fam: ElabTerm;
    readonly baseObj: ElabTerm;
} | {
    readonly tag: 'e-disp-transport' | 'e-sigma-transport';
    readonly pol: SigmaPolarity;
    readonly base: ElabCatTerm;
    readonly fam: ElabTerm;
    readonly srcBase: ElabTerm;
    readonly dstBase: ElabTerm;
    readonly baseArrow: ElabTerm;
    readonly fibreObj: ElabTerm;
} | {
    readonly tag: 'e-disp-map' | 'e-sigma-map';
    readonly pol: SigmaPolarity;
    readonly base: ElabCatTerm;
    readonly srcFam: ElabTerm;
    readonly dstFam: ElabTerm;
    readonly funcd: ElabTerm;
} | {
    readonly tag: 'e-comma-fst';
    readonly mode: CommaMode;
    readonly leftFun: ElabTerm;
    readonly rightFun: ElabTerm;
} | {
    readonly tag: 'e-comma-snd';
    readonly mode: CommaMode;
    readonly leftFun: ElabTerm;
    readonly rightFun: ElabTerm;
} | {
    readonly tag: 'e-comma-arrow';
    readonly mode: CommaMode;
    readonly leftFun: ElabTerm;
    readonly rightFun: ElabTerm;
} | {
    readonly tag: 'e-comma-lift';
    readonly mode: CommaMode;
    readonly leftFun: ElabTerm;
    readonly rightFun: ElabTerm;
    readonly fstFun: ElabTerm;
    readonly sndFun: ElabTerm;
    readonly squareTransf: ElabTerm;
} | {
    readonly tag: 'e-struct-forget';
    readonly structCat: ElabCatTerm;
} | {
    readonly tag: 'e-struct-hom-mk';
    readonly structCat: ElabCatTerm;
    readonly src: ElabTerm;
    readonly dst: ElabTerm;
    readonly baseArrow: ElabTerm;
    readonly lawProof: ElabTerm;
} | {
    readonly tag: 'e-struct-hom-law';
    readonly structCat: ElabCatTerm;
    readonly src: ElabTerm;
    readonly dst: ElabTerm;
    readonly morph: ElabTerm;
} | {
    readonly tag: 'e-struct-hom-ext';
    readonly structCat: ElabCatTerm;
    readonly src: ElabTerm;
    readonly dst: ElabTerm;
    readonly lhs: ElabTerm;
    readonly rhs: ElabTerm;
    readonly baseEq: ElabTerm;
} | {
    readonly tag: 'e-struct-map';
    readonly dom: ElabCatTerm;
    readonly cod: ElabCatTerm;
    readonly mapObj: ElabTerm;
    readonly mapStep: ElabTerm;
    readonly mapId: ElabTerm;
    readonly mapComp: ElabTerm;
} | {
    readonly tag: 'e-struct-transf';
    readonly dom: ElabCatTerm;
    readonly cod: ElabCatTerm;
    readonly srcFun: ElabTerm;
    readonly dstFun: ElabTerm;
    readonly atObj: ElabTerm;
    readonly natEq: ElabTerm;
    readonly codBaseHomIsSet?: ElabTerm;
} | {
    /** Polymorphic directed operation. */
    readonly tag: 'e-directed-op';
    readonly span?: SourceSpan;
    readonly op: string;
    readonly cats: readonly ElabCatTerm[];
    readonly args: readonly ElabTerm[];
} | {
    /** Embedded raw kernel `Term`. */
    readonly tag: 'e-core';
    readonly term: Term;
} | {
    /** Bidirectional inline `by <tactics>` proof node elaborated with full local context & expected type. */
    readonly tag: 'e-by';
    readonly tactic: unknown;
};
export declare const E: {
    ident: (name: string) => ElabTerm;
    /** `@name` — suppresses automatic implicit/instance insertion (Lean `@f`). */
    explicitRef: (name: string) => ElabTerm;
    sym: (sym: VarSym) => ElabTerm;
    hole: (name?: string) => ElabTerm;
    grpd: (level?: number) => ElabTerm;
    strictCat: (level?: number) => ElabTerm;
    grayCat: (level?: number) => ElabTerm;
    empty: () => ElabTerm;
    unit: () => ElabTerm;
    tt: () => ElabTerm;
    bool: () => ElabTerm;
    boolLit: (value: boolean) => ElabTerm;
    nat: () => ElabTerm;
    natLit: (value: number) => ElabTerm;
    circle: () => ElabTerm;
    sorry: (label?: string) => ElabTerm;
    sum: (left: ElabTerm, right: ElabTerm) => ElabTerm;
    list: (elem: ElabTerm) => ElabTerm;
    listLit: (elems: readonly ElabTerm[], elemTy?: ElabTerm) => ElabTerm;
    exp: (name: string, ty?: ElabTerm) => ElabBinder;
    imp: (name: string, ty?: ElabTerm) => ElabBinder;
    inst: (name: string, ty: ElabTerm) => ElabBinder;
    pi: (binders: readonly ElabBinder[], body: ElabTerm) => ElabTerm;
    arrow: (...types: readonly ElabTerm[]) => ElabTerm;
    sigma: (name: string, fst: ElabTerm, snd: ElabTerm) => ElabTerm;
    prod: (fst: ElabTerm, snd: ElabTerm) => ElabTerm;
    lam: (binders: readonly ElabBinder[], body: ElabTerm) => ElabTerm;
    fn: (names: readonly string[], body: ElabTerm) => ElabTerm;
    app: (fn: ElabTerm | string, ...args: readonly (ElabTerm | ElabArg)[]) => ElabTerm;
    namedArg: (name: string, value: ElabTerm) => ElabArg;
    impArg: (value: ElabTerm) => ElabArg;
    instArg: (value: ElabTerm) => ElabArg;
    letIn: (name: string, val: ElabTerm, body: ElabTerm, ty?: ElabTerm) => ElabTerm;
    ann: (term: ElabTerm, ty: ElabTerm) => ElabTerm;
    eq: (lhs: ElabTerm, rhs: ElabTerm, ty?: ElabTerm) => ElabTerm;
    rfl: (val?: ElabTerm, ty?: ElabTerm) => ElabTerm;
    pair: (fst: ElabTerm, snd: ElabTerm) => ElabTerm;
    tuple: (...items: readonly ElabTerm[]) => ElabTerm;
    proj: (target: ElabTerm, field: string) => ElabTerm;
    ifBool: (cond: ElabTerm, thenBr: ElabTerm, elseBr: ElabTerm) => ElabTerm;
    catCore: (cat: CatTerm) => ElabCatTerm;
    catTerm: (term: ElabTerm) => ElabCatTerm;
    catPath: (grpd: ElabTerm) => ElabCatTerm;
    catPathOut: (cat: ElabCatTerm, src: ElabTerm) => ElabCatTerm;
    catSigma: (pol: SigmaPolarity, base: ElabCatTerm, fam: ElabTerm, binder?: string) => ElabCatTerm;
    catDispSigma: (pol: SigmaPolarity, base: ElabCatTerm, fam: ElabTerm) => ElabCatTerm;
    sigmaFst: (pol: SigmaPolarity, base: ElabCatTerm, fam: ElabTerm) => ElabTerm;
    sigmaIntro: (pol: SigmaPolarity, base: ElabCatTerm, fam: ElabTerm, baseObj: ElabTerm) => ElabTerm;
    sigmaTransport: (base: ElabCatTerm, fam: ElabTerm, srcBase: ElabTerm, dstBase: ElabTerm, baseArrow: ElabTerm, fibreObj: ElabTerm) => ElabTerm;
    sigmaMap: (pol: SigmaPolarity, base: ElabCatTerm, srcFam: ElabTerm, dstFam: ElabTerm, funcd: ElabTerm) => ElabTerm;
    dispFst: (pol: SigmaPolarity, base: ElabCatTerm, fam: ElabTerm) => ElabTerm;
    dispIntro: (pol: SigmaPolarity, base: ElabCatTerm, fam: ElabTerm, baseObj: ElabTerm) => ElabTerm;
    dispTransport: (pol: SigmaPolarity, base: ElabCatTerm, fam: ElabTerm, srcBase: ElabTerm, dstBase: ElabTerm, baseArrow: ElabTerm, fibreObj: ElabTerm) => ElabTerm;
    dispMap: (pol: SigmaPolarity, base: ElabCatTerm, srcFam: ElabTerm, dstFam: ElabTerm, funcd: ElabTerm) => ElabTerm;
    catComma: (mode: CommaMode, leftFun: ElabTerm, rightFun: ElabTerm) => ElabCatTerm;
    catStruct: (base: ElabCatTerm, dObj: ElabTerm, dHom: ElabTerm, dHomIsProp: ElabTerm, dId: ElabTerm, dComp: ElabTerm) => ElabCatTerm;
    commaFst: (mode: CommaMode, leftFun: ElabTerm, rightFun: ElabTerm) => ElabTerm;
    commaSnd: (mode: CommaMode, leftFun: ElabTerm, rightFun: ElabTerm) => ElabTerm;
    commaArrow: (mode: CommaMode, leftFun: ElabTerm, rightFun: ElabTerm) => ElabTerm;
    commaLift: (mode: CommaMode, leftFun: ElabTerm, rightFun: ElabTerm, fstFun: ElabTerm, sndFun: ElabTerm, squareTransf: ElabTerm) => ElabTerm;
    structForget: (structCat: ElabCatTerm) => ElabTerm;
    structHomMk: (structCat: ElabCatTerm, src: ElabTerm, dst: ElabTerm, baseArrow: ElabTerm, lawProof: ElabTerm) => ElabTerm;
    structHomLaw: (structCat: ElabCatTerm, src: ElabTerm, dst: ElabTerm, morph: ElabTerm) => ElabTerm;
    structHomExt: (structCat: ElabCatTerm, src: ElabTerm, dst: ElabTerm, lhs: ElabTerm, rhs: ElabTerm, baseEq: ElabTerm) => ElabTerm;
    structMap: (dom: ElabCatTerm, cod: ElabCatTerm, mapObj: ElabTerm, mapStep: ElabTerm, mapId: ElabTerm, mapComp: ElabTerm) => ElabTerm;
    structTransf: (dom: ElabCatTerm, cod: ElabCatTerm, srcFun: ElabTerm, dstFun: ElabTerm, atObj: ElabTerm, natEq: ElabTerm, codBaseHomIsSet?: ElabTerm) => ElabTerm;
    catAsTerm: (cat: ElabCatTerm) => ElabTerm;
    catObj: (cat: ElabCatTerm) => ElabTerm;
    hom: (src: ElabTerm, dst: ElabTerm, cat?: ElabCatTerm) => ElabTerm;
    idCell: (obj?: ElabTerm, cat?: ElabCatTerm) => ElabTerm;
    comp: (g: ElabTerm, f: ElabTerm, cat?: ElabCatTerm, src?: ElabTerm, mid?: ElabTerm, dst?: ElabTerm) => ElabTerm;
    map0: (fun: ElabTerm, obj: ElabTerm) => ElabTerm;
    map1: (fun: ElabTerm, cell: ElabTerm, src?: ElabTerm, dst?: ElabTerm) => ElabTerm;
    tapp0: (transf: ElabTerm, obj: ElabTerm) => ElabTerm;
    tapp1: (transf: ElabTerm, cell: ElabTerm, mode?: TransfMode) => ElabTerm;
    constTransf: (mode: TransfMode, dom: ElabCatTerm, cod: ElabCatTerm, srcObj: ElabTerm, dstObj: ElabTerm, arrow: ElabTerm) => ElabTerm;
    compGrayCart: (a: ElabCatTerm, b: ElabCatTerm, d: ElabCatTerm) => ElabTerm;
    compGray: (mode: NonCartTransfMode, a: ElabCatTerm, b: ElabCatTerm, d: ElabCatTerm) => ElabTerm;
    flipGray: (dir: "to-right" | "to-left", x: ElabCatTerm, y: ElabCatTerm, z: ElabCatTerm, fun: ElabTerm) => ElabTerm;
    lamGrayStages: (mode: NonCartTransfMode, stages: readonly {
        readonly name: string;
        readonly dom: ElabCatTerm;
    }[], cod: ElabCatTerm, body: ElabTerm) => ElabTerm;
    lamGrayFun: (mode: NonCartTransfMode, outerName: string, outerDom: ElabCatTerm, innerName: string, innerDom: ElabCatTerm, cod: ElabCatTerm, body: ElabTerm) => ElabTerm;
    lamFun: (name: string, dom: ElabCatTerm, cod: ElabCatTerm, body: ElabTerm) => ElabTerm;
    homFun: (fun: ElabTerm, src: ElabTerm, dst: ElabTerm) => ElabTerm;
    tlaxity: (transf: ElabTerm, srcObj: ElabTerm, dstObj: ElabTerm) => ElabTerm;
    strictNatEq: (strictTransf: ElabTerm, srcObj: ElabTerm, dstObj: ElabTerm, arrow: ElabTerm) => ElabTerm;
    walkingArrowRec: (cod: ElabCatTerm, zeroObj: ElabTerm, oneObj: ElabTerm, segCell: ElabTerm) => ElabTerm;
    walkingArrowIndTransf: (mode: NonCartTransfMode, cod: ElabCatTerm, srcFun: ElabTerm, dstFun: ElabTerm, zeroCell: ElabTerm, oneCell: ElabTerm, segCell: ElabTerm) => ElabTerm;
    core: (term: Term) => ElabTerm;
    directedOp: (op: string, cats: readonly ElabCatTerm[], args: readonly ElabTerm[]) => ElabTerm;
    by: (tactic: unknown) => ElabTerm;
};
