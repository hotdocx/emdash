/**
 * Browser-Safe Cursor `line:col` Tactic Goal-State Inspector & Live Tactic Probe
 * (`endash/src/module/goal_inspector.ts`).
 *
 * 100% browser-safe (zero `node:*` imports) and 100% outside the trusted kernel (`0 LOC` TCB delta):
 * shared across the `endash` CLI (`endash goals`), the `endash-mcp` server (`endash_goals_at`,
 * `endash_run_tactic_probe`), and the zero-backend Browser Playground (`playground/index.html`).
 */
import { ElabEnv } from '../elab/env';
import { ModuleAssumptions } from './assumptions';
import { SourceSpan } from '../parser/span';
import { CommandOutput, FormattedGoalView, TacticStepTrace } from './desugar';
import { ModuleLoader, ModuleSourceProvider } from './loader';
export type { FormattedGoalView, TacticStepTrace };
export interface InspectorDiagnostic {
    readonly severity: 'error' | 'warning';
    readonly code: string;
    readonly message: string;
    readonly line?: number;
    readonly column?: number;
}
export interface ModuleInspectionReport {
    readonly status: 'editing' | 'incomplete' | 'assumptions' | 'rejected' | 'verified';
    readonly assumptions: ModuleAssumptions;
    readonly ok: boolean;
    readonly file: string;
    readonly declaredNames: readonly string[];
    readonly axiomTaintedDecls: readonly {
        readonly name: string;
        readonly axioms: readonly string[];
    }[];
    readonly outputs: readonly CommandOutput[];
    readonly traces: readonly TacticStepTrace[];
    readonly diagnostics: readonly InspectorDiagnostic[];
    readonly env: ElabEnv;
}
export interface InspectGoalsOptions {
    readonly file?: string;
    readonly providers?: readonly ModuleSourceProvider[];
    readonly loader?: ModuleLoader;
}
export interface CursorGoalQueryResult {
    readonly found: boolean;
    readonly file: string;
    readonly line: number;
    readonly column: number;
    readonly theoremName?: string;
    readonly tacticTag?: string;
    readonly tacticSummary?: string;
    readonly positionRole?: 'before' | 'after' | 'by-entry';
    readonly span?: SourceSpan;
    readonly goalsBefore: readonly FormattedGoalView[];
    readonly goalsAfter: readonly FormattedGoalView[];
    readonly activeGoals: readonly FormattedGoalView[];
    readonly stepError?: string;
    readonly diagnostics: readonly InspectorDiagnostic[];
}
/**
 * Elaborate an `.en` source module in fault-tolerant inspector mode, capturing
 * every tactic step's `(span, goalsBefore, goalsAfter)` trace, command outputs,
 * axiom footprints, and structured diagnostics.
 */
export declare function inspectModuleSource(source: string, opts?: InspectGoalsOptions): ModuleInspectionReport;
/** Strict verification never fills a remaining tactic goal. */
export declare function verifyModuleSource(source: string, opts?: InspectGoalsOptions): ModuleInspectionReport;
/**
 * Inspect the live tactic proof state at 1-based `(line, column)` in `source`.
 *
 * Selection semantics (Lean 4 InfoView style):
 *   1. If `(line, column)` lies inside one or more tactic step spans, selects the
 *      tightest (smallest character-span) non-entry tactic step (or the `by` entry
 *      trace if on the `by` keyword itself):
 *        - If cursor is strictly at/past `span.end` (or at the last character of a
 *          single-line tactic when `column >= span.end.column`), `activeGoals = goalsAfter`;
 *        - Otherwise (cursor inside the tactic text), `activeGoals = goalsBefore`
 *          (while returning BOTH `goalsBefore` and `goalsAfter` for rich UI display!).
 *   2. If `(line, column)` is in trailing whitespace on the same line after a tactic,
 *      selects the last tactic ending on that line and sets `activeGoals = goalsAfter`.
 *   3. Otherwise, if `(line, column)` lies inside a `theorem ... := by ...` block,
 *      selects the most recent preceding tactic in that theorem (`goalsAfter`).
 */
export declare function inspectGoalsAt(source: string, line: number, column: number, opts?: InspectGoalsOptions): CursorGoalQueryResult;
export interface TacticProbeOptions {
    readonly imports?: readonly string[];
    readonly preamble?: string;
    readonly theoremSignature: string;
    readonly tactics: readonly string[] | string;
    readonly providers?: readonly ModuleSourceProvider[];
    readonly loader?: ModuleLoader;
}
export interface TacticProbeResult {
    readonly solved: boolean;
    readonly axiomFree: boolean;
    readonly axiomsUsed: readonly string[];
    readonly remainingGoals: readonly FormattedGoalView[];
    readonly steps: readonly {
        readonly tacticSummary: string;
        readonly goalsBefore: readonly FormattedGoalView[];
        readonly goalsAfter: readonly FormattedGoalView[];
        readonly error?: string;
    }[];
    readonly diagnostics: readonly InspectorDiagnostic[];
}
/**
 * Run an interactive tactic probe against `theoremSignature` (`(n : Nat) : n + 0 = n` or
 * full `theorem foo ... : ...`), returning step-by-step goal states and kernel verification!
 */
export declare function runTacticProbe(opts: TacticProbeOptions): TacticProbeResult;
export declare function formatCursorGoalReport(res: CursorGoalQueryResult): string;
