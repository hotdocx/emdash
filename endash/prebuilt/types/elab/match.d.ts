/**
 * Exhaustive 1- & 2-Scrutinee Structural Pattern-Match & Recursion Compiler.
 *
 * Compiles Lean-like pattern-matching and structural-recursion clauses over
 * `Bool`, `Nat`, `Option` (`Sum Unit α`), `Sum`, `Prod`/`Sigma`, and `List`
 * into explicit `boolElim`, `natElim`, `sumElim`, `listElim`, and pair
 * projections — with full constructor-matrix exhaustiveness checking
 * (`NON_EXHAUSTIVE_MATCH` / `INVALID_MATCH_PATTERN`) and curried `Pi` motives
 * for simultaneous 2-argument recursion (`Nat.beq`, `List.zipWith`, `take`, etc.).
 */
import { ElabTerm } from './elab_ast';
export type MatchTypeSpec = {
    readonly kind: 'bool';
} | {
    readonly kind: 'nat';
} | {
    readonly kind: 'option';
    readonly elemTy: ElabTerm;
} | {
    readonly kind: 'sum';
    readonly leftTy: ElabTerm;
    readonly rightTy: ElabTerm;
} | {
    readonly kind: 'prod';
    readonly fstTy: ElabTerm;
    readonly sndTy: ElabTerm;
} | {
    readonly kind: 'list';
    readonly elemTy: ElabTerm;
};
export declare const MType: {
    bool: () => MatchTypeSpec;
    nat: () => MatchTypeSpec;
    option: (elemTy: ElabTerm) => MatchTypeSpec;
    sum: (leftTy: ElabTerm, rightTy: ElabTerm) => MatchTypeSpec;
    prod: (fstTy: ElabTerm, sndTy: ElabTerm) => MatchTypeSpec;
    list: (elemTy: ElabTerm) => MatchTypeSpec;
};
export declare function matchTypeToElab(spec: MatchTypeSpec): ElabTerm;
export type Pat = {
    readonly tag: 'p-wild';
    readonly bind?: string;
} | {
    readonly tag: 'p-bool';
    readonly value: boolean;
} | {
    readonly tag: 'p-zero';
} | {
    readonly tag: 'p-succ';
    readonly predBind: string;
} | {
    readonly tag: 'p-none';
} | {
    readonly tag: 'p-some';
    readonly valBind: string;
} | {
    readonly tag: 'p-inl';
    readonly valBind: string;
} | {
    readonly tag: 'p-inr';
    readonly valBind: string;
} | {
    readonly tag: 'p-pair';
    readonly fstBind: string;
    readonly sndBind: string;
} | {
    readonly tag: 'p-nil';
} | {
    readonly tag: 'p-cons';
    readonly headBind: string;
    readonly tailBind: string;
};
export declare const P: {
    wild: (bind?: string) => Pat;
    bool: (value: boolean) => Pat;
    zero: () => Pat;
    succ: (predBind: string) => Pat;
    none: () => Pat;
    some: (valBind: string) => Pat;
    inl: (valBind: string) => Pat;
    inr: (valBind: string) => Pat;
    pair: (fstBind: string, sndBind: string) => Pat;
    nil: () => Pat;
    cons: (headBind: string, tailBind: string) => Pat;
};
export interface Match1Clause {
    readonly pat: Pat;
    readonly body: ElabTerm;
}
export interface CompileMatch1Options {
    readonly scrutinee: ElabTerm;
    readonly scrutineeType: MatchTypeSpec;
    /** Motive `(x : ScrutTy) => ReturnTy` or constant `ReturnTy`. */
    readonly returnTy: ElabTerm | ((scrutVar: ElabTerm) => ElabTerm);
    readonly clauses: readonly Match1Clause[];
    /** Optional name bound to the inductive hypothesis in `succ` / `cons` branches. */
    readonly ihName?: string;
}
export declare function compileMatch1(opts: CompileMatch1Options): ElabTerm;
export interface Match2Clause {
    readonly pat1: Pat;
    readonly pat2: Pat;
    readonly body: ElabTerm;
}
export interface CompileMatch2Options {
    readonly scrutinee1: ElabTerm;
    readonly type1: MatchTypeSpec;
    readonly scrutinee2: ElabTerm;
    readonly type2: MatchTypeSpec;
    /** Return type `(s1, s2) => RetTy` or constant `RetTy`. */
    readonly returnTy: ElabTerm | ((s1: ElabTerm, s2: ElabTerm) => ElabTerm);
    readonly clauses: readonly Match2Clause[];
    /**
     * Optional name bound to the outer inductive hypothesis in `s1`'s step case
     * (`succ` / `cons`), with curried type `(s2 : T2) -> RetTy(s1_pred, s2)`.
     */
    readonly ih1Name?: string;
}
export declare function compileMatch2(opts: CompileMatch2Options): ElabTerm;
export declare function buildNatSuccSurface(pred: ElabTerm): ElabTerm;
export declare function buildInlSurface(leftTy: ElabTerm, rightTy: ElabTerm, val: ElabTerm): ElabTerm;
export declare function buildInrSurface(leftTy: ElabTerm, rightTy: ElabTerm, val: ElabTerm): ElabTerm;
export declare function buildConsSurface(elemTy: ElabTerm, head: ElabTerm, tail: ElabTerm): ElabTerm;
