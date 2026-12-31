/**
 * Core `Bool`, `Nat`, `Option`, `Sum`, `Prod`, `Int` & `Fin` Lemmas (`nat_lemmas.ts`).
 *
 * Proves the foundational `@[simp]` rewrite base, order properties, and
 * `[ReflBEq]` / `[LawfulBEq]` / `[DecidableEq]` instances via `elabTacticTheorem`
 * (`T.*`), every single one re-verified by the trusted kernel (`declareTheorem`).
 */
import { ElabEnv } from '../elab/env';
export declare function installNatLemmas(env: ElabEnv): ElabEnv;
