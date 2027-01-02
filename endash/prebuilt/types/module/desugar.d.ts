/**
 * `.en` Surface AST Desugarer & Command Execution Engine (`endash/src/module/desugar.ts`).
 *
 * Lowers parsed `.en` expressions, patterns, tactics, functorial `fun^f` abstractions,
 * structures, classes, instances, notations, and `#check`/`#eval`/`#print axioms`
 * commands into `ElabEnv` — completely outside the trusted kernel.
 */
import { CatTerm, Term } from '../ast';
import { ElabBinder, ElabCatTerm, ElabTerm } from '../elab/elab_ast';
import { ElabEnv } from '../elab/env';
import { ProofState, Tactic } from '../elab/tactics';
import { OperatorTable } from '../parser/pratt';
import { SourceSpan } from '../parser/span';
import { SurfaceBinder, SurfaceExpr, SurfaceModule, SurfaceTactic } from '../parser/surface_ast';
export interface FormattedGoalView {
    readonly hypotheses: readonly {
        readonly name: string;
        readonly type: string;
    }[];
    readonly target: string;
    readonly formatted: string;
}
export interface TacticStepTrace {
    readonly theoremName: string;
    readonly tacticTag: string;
    readonly tacticSummary: string;
    readonly span: SourceSpan;
    readonly theoremSpan: SourceSpan;
    readonly goalsBefore: readonly FormattedGoalView[];
    readonly goalsAfter: readonly FormattedGoalView[];
    readonly error?: string;
}
export interface CommandOutput {
    readonly kind: 'check' | 'eval' | 'probe' | 'print-axioms' | 'tags';
    readonly subject: string;
    readonly output: string;
    readonly axioms?: readonly string[];
    readonly span: SourceSpan;
}
export interface ModuleRunOptions {
    readonly universeBindings?: ReadonlyMap<string, number>;
    readonly file?: string;
    readonly operators?: OperatorTable;
    readonly splices?: readonly ElabTerm[];
    readonly onImport?: (moduleId: string, targetEnv: ElabEnv, ops: OperatorTable, span: SourceSpan) => void;
    readonly onTacticStep?: (trace: TacticStepTrace) => void;
    readonly allowIncompleteProofs?: boolean;
}
export interface ModuleRunResult {
    readonly env: ElabEnv;
    readonly operators: OperatorTable;
    readonly outputs: readonly CommandOutput[];
    readonly declaredNames: readonly string[];
}
interface RecursiveDefContext {
    readonly selfShortName: string;
    readonly selfFullName: string;
    readonly recParamName: string;
    readonly recParamIndex: number;
    readonly fixedPrefixNames: readonly string[];
}
export interface DesugarScope {
    readonly env?: ElabEnv;
    readonly operators: OperatorTable;
    readonly splices: readonly ElabTerm[];
    readonly localTypes: ReadonlyMap<string, SurfaceExpr | undefined>;
    readonly funVars: ReadonlyMap<string, Term>;
    readonly funVarCats?: ReadonlyMap<string, CatTerm>;
    readonly universeBindings?: ReadonlyMap<string, number>;
    readonly onDeclaredName?: (fullName: string) => void;
    readonly recCtx?: RecursiveDefContext;
    readonly activeRecPredVar?: {
        readonly predVar: string;
        readonly ihIdent: string;
    };
}
export declare function desugarBinder(b: SurfaceBinder, scope: DesugarScope): ElabBinder;
export declare function desugarBinders(binders: readonly SurfaceBinder[], scope: DesugarScope): {
    readonly elabBinders: readonly ElabBinder[];
    readonly innerScope: DesugarScope;
};
export declare function desugarCatSurface(expr: SurfaceExpr, scope: DesugarScope): ElabCatTerm;
export declare function desugarExpr(expr: SurfaceExpr, scope: DesugarScope): ElabTerm;
interface TacticTraceContext {
    readonly theoremName: string;
    readonly theoremSpan: SourceSpan;
    readonly onTacticStep?: (trace: TacticStepTrace) => void;
    readonly allowIncompleteProofs?: boolean;
}
export declare function snapshotProofGoals(state: ProofState): readonly FormattedGoalView[];
export declare function desugarTacticsToCombinator(tactics: readonly SurfaceTactic[], scope: DesugarScope, traceCtx?: TacticTraceContext): Tactic;
export interface ChallengeGoal {
    readonly fullName: string;
    readonly typeTerm: Term;
    readonly kind: 'target';
    readonly dependencies: readonly string[];
}
export declare function readChallenge(env: ElabEnv, mod: SurfaceModule, opts?: ModuleRunOptions): {
    checked: ModuleRunResult;
    goals: ChallengeGoal[];
};
export declare function executeSurfaceModule(env: ElabEnv, mod: SurfaceModule, opts?: ModuleRunOptions): ModuleRunResult;
/**
 * Convenience helper: parse and execute `.en` source code directly on `env`.
 */
export declare function enRun(env: ElabEnv, source: string, opts?: ModuleRunOptions, goals?: ChallengeGoal[]): ModuleRunResult;
export {};
