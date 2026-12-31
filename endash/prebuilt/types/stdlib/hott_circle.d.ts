/**
 * Phase C2: HoTT Circle (`(circle_base = circle_base) ≃ Int`), Negative Non-Set
 * Theorems (`NC-8b`), and the Three-Pillar `WalkingEnd -> Path(Circle)` Bridge
 * (`endash/src/stdlib/hott_circle.ts`).
 *
 * Adapted from `emdash2/emdash3_2_circle_hit.lp`, `emdash3_2_integer_localization.lp`,
 * `emdash3_2_walking_circle_completion.lp`, and `emdash3_2_walking_circle_monodromy.lp`,
 * leveraging `endash`'s:
 *   1. Canonical signed integers `Int := Sum Nat Nat` (`inl n = +n`, `inr n = -(n+1)`),
 *   2. Bidirectional `p-ua` spine coercion (`coe(ua e, a) ≡ e.to a` &
 *      `coe(eqSym(ua e), b) ≡ e.from b`), and
 *   3. Judgmentally associative `VPathSpine` + transparent constant-family `PathOver`.
 */
import { CatTerm, Term } from '../ast';
import { ElabEnv } from '../elab/env';
export declare const pathCircleCat: CatTerm;
export declare const circleLoopSpaceG: Term;
/** Path left-inverse cancellation `sym(r) · r = refl(u)` for `r : u =_A v` (1-step `eqJ`). */
export declare function pathLeftInvCancel(A: Term, u: Term, v: Term, r: Term): Term;
export declare function installIntegerShift(env: ElabEnv): void;
/**
 * Install the HoTT Circle (`S^1`), `Int.succEquiv`, `Int.isSet`,
 * `Circle.loopSpaceEquivInt`, `NC-8b` negative controls (`loop_ne_refl`, `not_isSet`),
 * and the `WalkingEnd -> Path(Circle)` group-completion & monodromy bridge into `env`.
 */
export declare function installHottCircle(env: ElabEnv): ElabEnv;
