/**
 * Zero-Backend Browser Entrypoint (`endash/src/browser.ts` -> `dist/endash-browser.js`).
 *
 * 100% pure TypeScript / ES2022 with ZERO Node.js built-ins (`node:*`, `fs`, `path`, `process`,
 * `Buffer`, `child_process`), bundling:
 *   - Direct Functorial Type Theory NbE Kernel (`Grpd` + `StrictCat` + `GrayCat` + `Sheafify` +
 *     `Groupoidify` + `JoinCat` + `Pushout` + `Trunc0`)
 *   - Untrusted Elaborator, Pattern-Matcher, Tactics, `.en` Surface Parser, & VFS `ModuleLoader`
 *   - Live `line:col` Tactic Goal-State Inspector (`inspectGoalsAt`, `runTacticProbe`)
 *   - Zero-Dependency `BigInt` Typed CAS & LCF-Certified `P^1` Čech Cohomology / SNF Engine
 *   - All standalone `.en` showcases (`BUILTIN_SHOWCASES`) spanning Ch. 1–32 & Higher Algebra B1–B3!
 */
import { VerifiedEnEnsnapBundleCache, VerifiedStdlibBundleCache } from './cache/core_snapshot';
import { mkMatrix } from './cas/matrix';
import { F2FieldReifySpec, IntReifySpec, RatFieldReifySpec, certifySnfInKernel, verifyBasisChange, verifySmithWitness } from './cas/reify_proofs';
import { computeAndCertifyP1TwistingCohomologyF2, computeAndCertifyP1TwistingCohomologyQ } from './cas/localization_cech';
import { mkRat } from './cas/rings';
import { CursorGoalQueryResult, ModuleInspectionReport, TacticProbeOptions, TacticProbeResult, formatCursorGoalReport, inspectGoalsAt, inspectModuleSource, verifyModuleSource, runTacticProbe } from './module/goal_inspector';
import { ALL_BUILTIN_STDLIB_MODULES, MemoryModuleProvider, ModuleLoader } from './module/loader';
import { BUILTIN_SHOWCASES, ShowcaseEntry } from './showcase_sources';
/**
 * Explicitly register a serialized `endash-stdlib-bundle-v3` JSON snapshot in browser environments.
 */
export declare function loadBrowserStdlibSnapshot(rawJson: string): VerifiedStdlibBundleCache;
export declare function loadBrowserEnEnsnapBundle(rawJson: string): VerifiedEnEnsnapBundleCache;
export { loadVerifiedElabSnapshot, serializeElabSnapshot } from './cache/core_snapshot';
export { basedFamily, basedElimination } from './stdlib/structured_induction';
export type { BasedFamily, BasedElimination, BasedSection } from './stdlib/structured_induction';
export { ALL_BUILTIN_STDLIB_MODULES, BUILTIN_SHOWCASES, CursorGoalQueryResult, F2FieldReifySpec, IntReifySpec, MemoryModuleProvider, ModuleInspectionReport, ModuleLoader, RatFieldReifySpec, ShowcaseEntry, TacticProbeOptions, TacticProbeResult, certifySnfInKernel, verifyBasisChange, verifySmithWitness, computeAndCertifyP1TwistingCohomologyF2, computeAndCertifyP1TwistingCohomologyQ, formatCursorGoalReport, inspectGoalsAt, inspectModuleSource, verifyModuleSource, mkMatrix, mkRat, runTacticProbe, };
/**
 * Shared in-memory `ModuleLoader` pre-populated with the standalone `.en` showcases so repeated
 * browser checks and live cursor goal queries reuse verified stdlib modules in milliseconds!
 */
export declare function getSharedBrowserLoader(): ModuleLoader;
export interface BrowserCheckResult extends ModuleInspectionReport {
    readonly axiomFree: boolean;
}
/**
 * Elaborate and kernel-verify `.en` source in the browser, returning diagnostics,
 * `#check`/`#eval`/`#print axioms` outputs, tactic traces, and `0`-axiom status.
 */
export declare function checkShowcaseOrSource(source: string, file?: string): BrowserCheckResult;
/**
 * Query live tactic hypotheses, `goalsBefore`, and `goalsAfter` at 1-based `(line, column)`
 * in the browser playground.
 */
export declare function queryCursorGoals(source: string, line: number, column: number, file?: string): CursorGoalQueryResult;
export { certifyMatrixInput, parseCasJson } from './cas/matrix_input';
