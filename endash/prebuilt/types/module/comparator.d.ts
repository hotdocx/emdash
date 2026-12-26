/**
 * Browser-Safe Challenge Comparator, Anti-Goodhart Unused-Binder Gate, & Semantic Ablation
 * Harness (`endash/src/module/comparator.ts`).
 *
 * Inspired by `formal-ag/weil-conjectures` (`Comparator`), Lean `lean4checker` / `SafeVerify`,
 * and `deeptheory-labs/GRH` anti-vacuity & semantic ablation gates:
 *   1. Elaborates `challengeSource` (recording frozen `def`/`structure`/`class` declarations
 *      and target `theorem`/`axiom` statements) and the solution in separate
 *      sessions over the frozen imports of the specification.
 *   2. Verifies every frozen definition/structure/class in `challengeSource` is preserved
 *      in `solutionSource` without tampering (`DEFINITION_TAMPERED`, checked via NbE `convGrpd`/`convVal`).
 *   3. Verifies every target theorem from `challengeSource` exists in `solutionSource`
 *      (`MISSING_TARGET_DECL`), is 100% axiom- and `sorry`-free (`AXIOM_TAINTED`), and has an
 *      NbE-convertible type statement (`STATEMENT_MISMATCH` via trusted kernel `convGrpd`).
 *   4. Audits theorem binder domains for vacuous hypotheses (`VACUOUS_HYPOTHESIS`), transitive
 *      dependency bypasses (`MISSING_REQUIRED_DEPENDENCY`), and discarded proof binders
 *      (`DISCARDED_PROOF_ARGUMENT`, `NC-24c`).
 *   5. `runSemanticAblationCheck`: verifies `baseSource` checks with `0` axioms while mutating
 *      exponents or dropping hypotheses in `ablatedSource` causes genuine kernel failure!
 *
 * 100% browser-safe (zero `node:*` imports), `0` `any` casts, and 100% outside the TCB (`0 LOC` TCB delta).
 */
import { SourceSpan } from '../parser/span';
import { ElabEnv } from '../elab/env';
import { ModuleLoader, ModuleSourceProvider } from './loader';
export type ChallengeViolationCode = 'PARSE_OR_ELAB_ERROR' | 'MISSING_TARGET_DECL' | 'AXIOM_TAINTED' | 'DEFINITION_TAMPERED' | 'STATEMENT_MISMATCH' | 'VACUOUS_HYPOTHESIS' | 'MISSING_REQUIRED_DEPENDENCY' | 'DISCARDED_PROOF_ARGUMENT' | 'THEOREM_DATA_PROJECTION';
export interface ChallengeViolation {
    readonly code: ChallengeViolationCode;
    readonly declName?: string;
    readonly message: string;
}
export interface CompareChallengeOptions {
    readonly challengeModuleName?: string;
    readonly solutionModuleName?: string;
    readonly extraProviders?: readonly ModuleSourceProvider[];
    /** Disable vacuous-hypothesis audit only when intentionally testing false/contradictory premises. */
    readonly auditVacuity?: boolean;
    /**
     * Optional per-target required load-bearing dependencies (`NC-23c`):
     * maps a target declaration's full name (or unqualified short name) to declaration names
     * that MUST appear inside its transitive Core `global-ref` closure.
     */
    readonly requiredDependencies?: Readonly<Record<string, readonly string[]>>;
    /**
     * When true (`NC-24c`), rejects any target theorem or helper declaration in `solutionSource`
     * whose elaborated body discards a relational/proof argument without referencing it.
     */
    readonly rejectDiscardedProofArgs?: boolean;
    /**
     * When enabled (`default: true`, `NC-25a` Part 2), rejects any computational `def` in
     * `solutionSource` that projects computational data (`.fst`/`.snd`) out of a `theorem`.
     */
    readonly rejectTheoremDataProjections?: boolean;
}
export interface RequiredDependencyClosureReport {
    readonly ok: boolean;
    readonly targetDecl: string;
    readonly closureSize: number;
    readonly missing: readonly string[];
}
export declare function auditRequiredDependencyClosure(env: ElabEnv, targetDecl: string, requiredDeps: readonly string[]): RequiredDependencyClosureReport;
export interface CompareChallengeReport {
    readonly ok: boolean;
    readonly frozenDefsChecked: readonly string[];
    readonly targetTheoremsVerified: readonly string[];
    readonly violations: readonly ChallengeViolation[];
}
export interface SemanticAblationOptions {
    /** A batch may share checked imports. Every root is still prepared anew. */
    readonly imports?: ModuleLoader;
    readonly baseModuleName?: string;
    readonly ablatedModuleName?: string;
    readonly extraProviders?: readonly ModuleSourceProvider[];
    readonly expected?: {
        readonly target: string;
        readonly before: string;
        readonly after: string;
        readonly code: 'UNIFICATION_MISMATCH' | 'TYPE_MISMATCH' | 'UNIVERSE_LEVEL_MISMATCH';
    };
}
export interface SemanticAblationResult {
    readonly ok: boolean;
    readonly baseVerified: boolean;
    readonly ablatedRejected: boolean;
    readonly ablatedError?: string;
    readonly reason: string;
    readonly outcome: 'confirmed' | 'still-checks' | 'inconclusive';
    readonly target?: string;
    readonly location?: SourceSpan;
}
export declare function runSemanticAblationCheck(baseSource: string, ablatedSource: string, opts?: SemanticAblationOptions): SemanticAblationResult;
export declare function compareChallengeAndSolution(challengeSource: string, solutionSource: string, opts?: CompareChallengeOptions): CompareChallengeReport;
