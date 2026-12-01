/**
 * Bounded, Tabled Typeclass Synthesis for `endash`.
 *
 * Implements deterministic backward-chaining typeclass resolution outside the
 * trusted kernel:
 *   - Extracts the nominal target class in `O(1)` via `extractNominalClassName`;
 *   - Prioritizes innermost local `[inst : C ...]` hypotheses over global `@[instance]`s;
 *   - Searches global `@[instance]` providers tier-by-tier in descending priority;
 *   - Detects non-convertible equal-priority conflicts (`TYPECLASS_AMBIGUOUS`);
 *   - Enforces strict recursion depth (`maxDepth = 32`), search fuel (`maxFuel = 2048`,
 *     `TYPECLASS_FUEL_EXHAUSTED`), and ancestor cycle pruning (`TYPECLASS_CYCLE`);
 *   - Memoizes closed/ground synthesized instances per search.
 */
import { Term } from '../ast';
import { BunchedContext } from '../context';
import { VGrpd } from '../value';
import { ElabEnv } from './env';
import { ElabSession, LocalVarEntry } from './unify';
export declare const DEFAULT_MAX_CLASS_DEPTH = 32;
export declare const DEFAULT_MAX_CLASS_FUEL = 2048;
export interface LocalInstanceCandidate {
    readonly symId: number;
    readonly name: string;
    readonly ty: VGrpd;
}
export declare function synthesizeInstance(env: ElabEnv, ctx: BunchedContext, localInstances: readonly LocalInstanceCandidate[], goalTy: VGrpd, opts?: {
    readonly maxDepth?: number;
    readonly maxFuel?: number;
    readonly parentSession?: ElabSession;
    readonly seedLocals?: readonly LocalVarEntry[];
}): Term;
