/**
 * Core Replication of Lean 4's `Init.Data.List` (`endash/src/stdlib/list.ts`).
 *
 * Implements ~40 canonical operations, proof-carrying accessors (`head`, `get`),
 * structural relations (`Mem`, `Sublist`, `Pairwise`), and typeclass instances
 * (`Inhabited`, `Append`, `BEq`, `Functor`, `Monad`) inside `endash`'s `Grpd(0)`
 * universe using `elabDef`, `compileMatch1`, and `compileMatch2`.
 */
import { ElabEnv } from '../elab/env';
export declare function installList(env: ElabEnv): ElabEnv;
