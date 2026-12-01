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
import { CatTerm, Term, VarSym } from '../ast';
import { Duality, TransfMode } from '../duality';
export type EndashElabErrorCode = 'UNKNOWN_IDENT' | 'AMBIGUOUS_IDENT' | 'DUPLICATE_DECL' | 'UNIFICATION_MISMATCH' | 'META_OCCURS_CHECK' | 'META_SCOPE_ESCAPE' | 'META_NOT_PATTERN' | 'UNSOLVED_META' | 'PLICITY_MISMATCH' | 'EXPECTED_GRPD' | 'EXPECTED_FUNCTION' | 'EXPECTED_PAIR_OR_STRUCT' | 'EXPECTED_CAT' | 'EXPECTED_FUNCTOR' | 'EXPECTED_TRANSF' | 'EXPECTED_HOM_CELL' | 'LAX_DIAGONAL_FORBIDDEN' | 'TYPECLASS_MISSING' | 'TYPECLASS_AMBIGUOUS' | 'TYPECLASS_CYCLE' | 'TYPECLASS_FUEL_EXHAUSTED' | 'NON_EXHAUSTIVE_MATCH' | 'INVALID_MATCH_PATTERN' | 'SUBTYPE_EXT_REQUIRES_ISPROP' | 'TACTIC_FAILURE' | 'AXIOM_TAINTED' | 'DUPLICATE_TAG' | 'UNKNOWN_TAG';
export declare class EndashElabError extends Error {
    readonly code: EndashElabErrorCode;
    constructor(code: EndashElabErrorCode, message: string);
}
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
    /** Diagrammatic/categorical composition `comp(g, f) = g o f` with inferred endpoints. */
    readonly tag: 'e-cat-comp';
    readonly cat?: ElabCatTerm;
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
    /** Embedded raw kernel `Term`. */
    readonly tag: 'e-core';
    readonly term: Term;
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
    catObj: (cat: ElabCatTerm) => ElabTerm;
    hom: (src: ElabTerm, dst: ElabTerm, cat?: ElabCatTerm) => ElabTerm;
    idCell: (obj?: ElabTerm, cat?: ElabCatTerm) => ElabTerm;
    comp: (g: ElabTerm, f: ElabTerm, cat?: ElabCatTerm) => ElabTerm;
    map0: (fun: ElabTerm, obj: ElabTerm) => ElabTerm;
    map1: (fun: ElabTerm, cell: ElabTerm, src?: ElabTerm, dst?: ElabTerm) => ElabTerm;
    tapp0: (transf: ElabTerm, obj: ElabTerm) => ElabTerm;
    tapp1: (transf: ElabTerm, cell: ElabTerm, mode?: TransfMode) => ElabTerm;
    core: (term: Term) => ElabTerm;
};
