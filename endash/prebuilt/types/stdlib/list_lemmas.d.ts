/**
 * Lean 4 `Init.Data.List` Canonical Verification Suite (`endash/src/stdlib/list_lemmas.ts`).
 *
 * Proves ~55 canonical `List` theorems and remaining typeclass instances
 * (`ReflBEq (List α)`, `LawfulBEq (List α)`, `DecidableEq (List α)`, plus
 * constructive `IsSetGrpd (List α)` in `Grpd(0)`) via `endash`'s proof-mode
 * tactic refiner (`T.*`), with every theorem re-checked from scratch by the
 * trusted kernel (`declareTheorem`).
 */
import { ElabEnv } from '../elab/env';
export declare function installListLemmas(env: ElabEnv): ElabEnv;
