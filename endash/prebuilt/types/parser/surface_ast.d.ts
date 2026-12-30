/**
 * Located Surface AST for `.en` Modules, Lean 4-Style Expressions/Tactics,
 * Functorial Extensions, and `en\`...\`` TypeScript Quasiquotes (`endash/src/parser/surface_ast.ts`).
 */
import { Plicity } from '../elab/elab_ast';
import { SourceSpan } from './span';
export interface SurfaceBinder {
    readonly name: string;
    readonly plicity: Plicity;
    readonly ty?: SurfaceExpr;
    readonly span: SourceSpan;
}
export interface SurfaceArg {
    readonly plicity?: Plicity;
    readonly name?: string;
    readonly value: SurfaceExpr;
    readonly span: SourceSpan;
}
export type SurfacePattern = {
    readonly tag: 'sp-wild';
    readonly span: SourceSpan;
} | {
    readonly tag: 'sp-var';
    readonly name: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sp-nat';
    readonly value: number;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sp-bool';
    readonly value: boolean;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sp-nil';
    readonly span: SourceSpan;
} | {
    readonly tag: 'sp-cons';
    readonly head: SurfacePattern;
    readonly tail: SurfacePattern;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sp-tuple';
    readonly items: readonly SurfacePattern[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'sp-ctor';
    readonly ctor: string;
    readonly args: readonly SurfacePattern[];
    readonly span: SourceSpan;
};
export interface SurfaceMatchArm {
    readonly patterns: readonly SurfacePattern[];
    readonly rhs: SurfaceExpr;
    readonly span: SourceSpan;
}
export interface SurfaceTacticArm {
    readonly ctor: string;
    readonly binders: readonly string[];
    readonly tactics: readonly SurfaceTactic[];
    readonly span: SourceSpan;
}
export type SurfaceLevelExpr = {
    readonly tag: 'sl-nat';
    readonly value: number;
} | {
    readonly tag: 'sl-var';
    readonly name: string;
} | {
    readonly tag: 'sl-add';
    readonly base: SurfaceLevelExpr;
    readonly offset: number;
} | {
    readonly tag: 'sl-max';
    readonly lhs: SurfaceLevelExpr;
    readonly rhs: SurfaceLevelExpr;
};
export interface SurfaceCalcStep {
    readonly rel: '=' | '≃' | '≃ᵢ';
    readonly rhs: SurfaceExpr;
    readonly proof: SurfaceExpr;
    readonly span: SourceSpan;
}
export type SurfaceTactic = {
    readonly tag: 'st-focus';
    readonly tactics: readonly SurfaceTactic[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-intro';
    readonly names: readonly string[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-ext';
    readonly names: readonly string[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-congr';
    readonly depth?: number;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-obtain';
    readonly names: readonly string[];
    readonly ty?: SurfaceExpr;
    readonly expr: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-calc';
    readonly start: SurfaceExpr;
    readonly steps: readonly SurfaceCalcStep[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-assumption';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-rfl';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-symm';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-split';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-left';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-right';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-exfalso';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-contradiction';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-decide';
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-sorry';
    readonly label?: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-exact';
    readonly expr: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-refine';
    readonly expr: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-apply';
    readonly expr: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-trans';
    readonly mid: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-congrArg';
    readonly fn: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-funext';
    readonly names: readonly string[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-injection';
    readonly hyp: string;
    readonly names?: readonly [string, string];
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-have';
    readonly name: string;
    readonly ty: SurfaceExpr;
    readonly proof: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-rw';
    readonly rules: readonly {
        readonly reverse: boolean;
        readonly lemma: SurfaceExpr;
    }[];
    readonly atHyp?: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-simp';
    readonly only: boolean;
    readonly extraLemmas: readonly SurfaceExpr[];
    readonly atHyp?: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-cbn';
    readonly mode: 'default' | 'block' | 'only';
    readonly filterNames: readonly string[];
    readonly atHyp?: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-dsimp';
    readonly only: boolean;
    readonly filterNames: readonly string[];
    readonly atHyp?: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-unfold';
    readonly names: readonly string[];
    readonly atHyp?: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-cases';
    readonly scrutinee: SurfaceExpr;
    readonly eqName?: string;
    readonly arms: readonly SurfaceTacticArm[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-induction';
    readonly target: string;
    readonly generalizing: readonly string[];
    readonly arms: readonly SurfaceTacticArm[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'st-custom';
    readonly name: string;
    readonly args: readonly SurfaceExpr[];
    readonly span: SourceSpan;
};
export type SurfaceExpr = {
    readonly tag: 's-ident';
    readonly name: string;
    readonly explicitAll?: boolean;
    readonly univArgs?: readonly SurfaceLevelExpr[];
    readonly span: SourceSpan;
} | {
    /** Quasiquote interpolation slot (`en\`... ${term} ...\``). */
    readonly tag: 's-splice';
    readonly index: number;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-hole';
    readonly name?: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-sorry';
    readonly label?: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-nat-lit';
    readonly value: number;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-bool-lit';
    readonly value: boolean;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-unit-lit';
    readonly span: SourceSpan;
} | {
    readonly tag: 's-list-lit';
    readonly elems: readonly SurfaceExpr[];
    readonly span: SourceSpan;
} | {
    readonly tag: 's-universe';
    readonly kind: 'Type' | 'Grpd' | 'StrictCat' | 'GrayCat';
    readonly level: number;
    readonly levelExpr?: SurfaceLevelExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-pi';
    readonly binders: readonly SurfaceBinder[];
    readonly body: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-arrow';
    readonly lhs: SurfaceExpr;
    readonly rhs: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-lam';
    readonly binders: readonly SurfaceBinder[];
    readonly body: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-directed-context';
    readonly pol?: '+' | '-';
    readonly binders: readonly SurfaceBinder[];
    readonly span: SourceSpan;
} | {
    /**
     * Bunched functorial abstraction `fun^f (x : A, y : B; z : C) => body`
     * (`,` = Cartesian `Cart` bunch; `;` = ordered Gray/dependent stage).
     */
    readonly tag: 's-fun-lam';
    readonly weak?: true;
    readonly movement?: true;
    readonly stages: readonly (readonly SurfaceBinder[])[];
    readonly codCat?: SurfaceExpr;
    readonly body: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-sigma';
    readonly pol?: '+' | '-';
    readonly binders: readonly SurfaceBinder[];
    readonly body: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-app';
    readonly fn: SurfaceExpr;
    readonly args: readonly SurfaceArg[];
    readonly span: SourceSpan;
} | {
    readonly tag: 's-infix';
    readonly op: string;
    readonly lhs: SurfaceExpr;
    readonly rhs: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-prefix';
    readonly op: string;
    readonly arg: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-proj';
    readonly target: SurfaceExpr;
    readonly field: string;
    readonly span: SourceSpan;
} | {
    /** Anonymous constructor `⟨a, b, ...⟩` or tuple `(a, b, ...)`. */
    readonly tag: 's-tuple';
    readonly kind: 'angle' | 'paren';
    readonly items: readonly SurfaceExpr[];
    readonly span: SourceSpan;
} | {
    readonly tag: 's-let';
    readonly name: string;
    readonly ty?: SurfaceExpr;
    readonly val: SurfaceExpr;
    readonly body: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-let-pat';
    readonly names: readonly string[];
    readonly ty?: SurfaceExpr;
    readonly val: SurfaceExpr;
    readonly body: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-calc';
    readonly start: SurfaceExpr;
    readonly steps: readonly SurfaceCalcStep[];
    readonly span: SourceSpan;
} | {
    readonly tag: 's-if';
    readonly cond: SurfaceExpr;
    readonly thenBr: SurfaceExpr;
    readonly elseBr: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-ann';
    readonly expr: SurfaceExpr;
    readonly ty: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 's-match';
    readonly scrutinees: readonly SurfaceExpr[];
    readonly returnTy?: SurfaceExpr;
    readonly arms: readonly SurfaceMatchArm[];
    readonly span: SourceSpan;
} | {
    readonly tag: 's-by';
    readonly tactics: readonly SurfaceTactic[];
    readonly span: SourceSpan;
} | {
    /** Categorical Hom `a ->[C] b` or `a ~> b`. */
    readonly tag: 's-hom';
    readonly cat?: SurfaceExpr;
    readonly src: SurfaceExpr;
    readonly dst: SurfaceExpr;
    readonly span: SourceSpan;
};
export type SurfaceAttr = {
    readonly kind: 'simp';
    readonly priority?: number;
    readonly span: SourceSpan;
} | {
    readonly kind: 'instance';
    readonly priority?: number;
    readonly span: SourceSpan;
} | {
    readonly kind: 'transparency';
    readonly mode: 'reducible' | 'semireducible' | 'simpl_nomatch' | 'irreducible';
    readonly span: SourceSpan;
} | {
    readonly kind: 'xref';
    readonly namespace: 'tag' | 'book' | 'ha' | 'ega' | 'sga' | 'weil' | 'rh' | 'kerodon' | 'stacks' | 'cisinski' | 'mathlib' | 'symmetry' | 'hct' | 'eff' | 'vol0' | 'vol1' | 'vol2' | 'vol3';
    readonly code: string;
    readonly title?: string;
    readonly span: SourceSpan;
};
export type SurfaceFixity = 'infixl' | 'infixr' | 'infix' | 'prefix';
export interface OperatorSpec {
    readonly symbol: string;
    readonly fixity: SurfaceFixity;
    readonly precedence: number;
    readonly targetName: string;
}
export type SurfaceCommand = {
    readonly tag: 'sc-universe';
    readonly names: readonly string[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-import';
    readonly modules: readonly string[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-namespace';
    readonly name: string;
    readonly commands: readonly SurfaceCommand[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-section';
    readonly name?: string;
    readonly commands: readonly SurfaceCommand[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-open';
    readonly namespaces: readonly string[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-def';
    readonly attrs: readonly SurfaceAttr[];
    readonly isAbbrev: boolean;
    readonly name: string;
    readonly univParams?: readonly string[];
    readonly binders: readonly SurfaceBinder[];
    readonly ty?: SurfaceExpr;
    readonly body: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-theorem';
    readonly attrs: readonly SurfaceAttr[];
    readonly name: string;
    readonly univParams?: readonly string[];
    readonly binders: readonly SurfaceBinder[];
    readonly ty: SurfaceExpr;
    readonly proof: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-axiom';
    readonly name: string;
    readonly binders: readonly SurfaceBinder[];
    readonly ty: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-structure';
    readonly attrs?: readonly SurfaceAttr[];
    readonly isClass: boolean;
    readonly name: string;
    readonly params: readonly SurfaceBinder[];
    readonly parents: readonly SurfaceExpr[];
    readonly fields: readonly {
        readonly name: string;
        readonly ty: SurfaceExpr;
        readonly span: SourceSpan;
    }[];
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-instance';
    readonly attrs?: readonly SurfaceAttr[];
    readonly name?: string;
    readonly priority?: number;
    readonly binders: readonly SurfaceBinder[];
    readonly targetTy: SurfaceExpr;
    readonly fields?: readonly {
        readonly name: string;
        readonly val: SurfaceExpr;
        readonly span: SourceSpan;
    }[];
    readonly directBody?: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-notation';
    readonly spec: OperatorSpec;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-check';
    readonly movement?: true;
    readonly expr: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-eval';
    readonly expr: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-probe';
    readonly mode: 'default' | 'block' | 'only';
    readonly filterNames: readonly string[];
    readonly expr: SurfaceExpr;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-print-axioms';
    readonly name: string;
    readonly span: SourceSpan;
} | {
    readonly tag: 'sc-tags';
    readonly filter?: string;
    readonly strictCode?: string;
    readonly span: SourceSpan;
};
export interface SurfaceModule {
    readonly file: string;
    readonly commands: readonly SurfaceCommand[];
    readonly span: SourceSpan;
}
