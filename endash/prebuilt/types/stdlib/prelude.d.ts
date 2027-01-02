/**
 * Lean 4-Style Prelude for `endash` (`endash/src/stdlib/prelude.ts`).
 *
 * Establishes the core classical/functional programming baseline inside
 * `endash`'s `Grpd(0)` / `Grpd(1)` universe:
 *   - Logic & h-propositions: `Not`, `Ne`, `Iff`, `IsProp`, `IsSetGrpd`,
 *     `Empty.isProp`, `Unit.isProp`, `Not.isProp`
 *   - Algebraic & dependent data types: `Prod`, `Subtype` (+ `Subtype.ext`
 *     requiring explicit `IsProp`), `Option := Sum Unit α`, `Bool` ops,
 *     `Nat` arithmetic & recursive `Nat.leProp` / `Nat.ltProp`, `Fin n`,
 *     `Int := Sum Nat Nat`, and `Decidable P := Sum (Not P) P` (`ite`)
 *   - Core typeclasses: `Inhabited`, `BEq`, `ReflBEq`, `LawfulBEq`,
 *     `DecidableEq`, `LE`, `LT`, `Append`, `Functor`, `Monad`
 *   - Standard instances for `Unit`, `Bool`, `Nat`, `Int`, `Option`, `Prod`,
 *     `Sum`, `Subtype`, and `Fin`.
 */
import { Term } from '../ast';
import { ElabTerm } from '../elab/elab_ast';
import { ElabEnv } from '../elab/env';
import '../elab/typeclass';
export declare function installPrelude(env: ElabEnv): ElabEnv;
export declare function installHigherData(env: ElabEnv, isTruncCoreBody?: Term): ElabEnv;
export type { ElabTerm };
