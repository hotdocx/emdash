/**
 * AI-Native TypeScript Quasiquotes (`en\`...\``) & Metaprogramming Helpers
 * (`endash/src/module/quasiquote.ts`).
 *
 * Bridges Lean-compatible `.en` surface syntax directly with TypeScript metaprograms:
 *   - `en\`∀ {α : Type} (xs : List α), (${prefix} ++ xs).length = ...\``
 *     splices `ElabTerm`, kernel `Term`, `number`, `boolean`, or identifier strings
 *     hygienically into parsed `.en` expressions!
 *   - `enExpr(env, src)` parses an expression using `env`'s active operator table.
 *   - `enProve(env, goalTy, tacticSrc)` runs a `.en` tactic script and returns the
 *     verified kernel `Term`.
 *   - `assertAxiomFree(env, declName)` mechanically certifies in O(1) that zero
 *     `axiom` or `sorry` assumptions entered a theorem's dependency cone (`NC-9`).
 */
import { Term } from '../ast';
import { ElabTerm } from '../elab/elab_ast';
import { ElabEnv } from '../elab/env';
export type EnSpliceValue = ElabTerm | Term | number | boolean;
/**
 * Tagged template literal parsing `.en` expression syntax with hygienic `${...}`
 * splices of `ElabTerm`, kernel `Term`, `number`, or `boolean` values.
 */
export declare function en(strings: TemplateStringsArray, ...values: readonly EnSpliceValue[]): ElabTerm;
/**
 * Parse a `.en` expression string in the context of `env` (respecting `env`'s
 * custom infix/prefix operators and global namespace resolution).
 */
export declare function enExpr(env: ElabEnv, source: string, file?: string): ElabTerm;
/**
 * Prove `goalSurface` (either a `.en` string or `ElabTerm`) using `.en` tactic syntax
 * and return the verified, metavariable-free kernel `Term`.
 */
export declare function enProve(env: ElabEnv, goal: string | ElabTerm, tacticSource: string): Term;
/**
 * Mechanically assert in O(1) that `declName` has an empty `axiomsUsed` footprint (`NC-9`).
 */
export declare function assertAxiomFree(env: ElabEnv, declName: string): void;
