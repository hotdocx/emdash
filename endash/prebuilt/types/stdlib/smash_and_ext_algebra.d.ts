/**
 * Phase B5 Standard Library (`Smash.*` in `HoTT.Spectra` & `ExtAlg.*` in `Cat.SpectralSeq`):
 *   1. Pointed 0-Sphere `S^0_* := (Bool, false)` & Pointed Circle `S^1_* := (Circle, base)`,
 *   2. Pointed Wedge Sum `X_* ∨ Y_* := Pushout(X <- 1 -> Y)` + Coproduct Universal Property
 *      `PointedMap(X_* ∨ Y_*, Z_*) ≃ PointedMap(X_*, Z_*) × PointedMap(Y_*, Z_*)` + Symmetry,
 *   3. Pointed Smash Product `X_* ∧ Y_* := Cofiber(X_* ∨ Y_* -> X × Y)` + Symmetry
 *      `X_* ∧ Y_* ≃_* Y_* ∧ X_*` + Unit `S^0_* ∧ X_* ≃_* X_*`,
 *   4. Dependent Pushout Universal Property & **Pointed Smash–Mapping Adjunction**
 *      `PointedMap(X_* ∧ Y_*, Z_*) ≃ PointedMap(X_*, PointedMapSpace(Y_*, Z_*))`
 *      (Lurie *Higher Algebra* §4.8.2 / Prop. 4.8.2.11),
 *   5. **Suspension–Smash Theorem** (`0` axioms, via Pointed Yoneda + naturality):
 *      `PointedMap(S^1_* ∧ X_*, Z_*) ≃ PointedMap(Σ_* X_*, Z_*)` and
 *      `Σ_* X_* ≃_* S^1_* ∧ X_*` for ALL pointed groupoids `X_* : PointedGrpd 0`!
 *   6. Mandatory Soundness Control **`NC-14b` Part 1**:
 *      `(Prod Bool Bool ≃ Smash S^0_* S^0_*) -> Empty` (unpointed product `S^0 × S^0` has 4 points
 *      whereas `S^0 ∧ S^0 ≃ S^0` has 2 points; 3-into-2 pigeonhole refutes basepoint collapse!),
 *   7. LCF-Certified Multiplicative Graded `Ext` Yoneda-Product Algebra (`ExtAlg.*`, `0` axioms):
 *      - Polynomial `v ⌣ v != 0` in `Ext^2_{F_2[x]/(x^2)}(F_2, F_2)`,
 *      - Exterior Koszul `e_1 ⌣ e_1 = 0`, `e_2 ⌣ e_2 = 0`, `e_1 ⌣ e_2 != 0` in `Ext^2_{F_2[x,y]}(F_2, F_2)`.
 *
 * All propositional homotopy/round-trip sublemmas are registered as `0`-axiom opaque `thmCore`
 * lemmas while all forward/backward equivalence maps (`toFn`/`fromFn`) are transparent `defCore`s,
 * keeping every declaration check in `< 150 ms`!
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */
import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
import { pointedCircleTerm } from './join_cones_spectra';
export { pointedCircleTerm };
export declare function apEquivTerm(A: Term, B: Term, eqv: Term, a1: Term, a2: Term): Term;
export declare const s0PointedTerm: Term;
export declare function wedgeG(Xpt: Term, Ypt: Term): Term;
export declare function wedgeInl(Xpt: Term, Ypt: Term, x: Term): Term;
export declare function wedgeInr(Xpt: Term, Ypt: Term, y: Term): Term;
export declare function wedgeGlue(Xpt: Term, Ypt: Term): Term;
export declare function wedgePointedG(Xpt: Term, Ypt: Term): Term;
export declare function wedgeInclFnTerm(Xpt: Term, Ypt: Term): Term;
export declare function smashG(Xpt: Term, Ypt: Term): Term;
export declare function smashPointedG(Xpt: Term, Ypt: Term): Term;
export declare function pointedMapSpaceG(Ypt: Term, Zpt: Term): Term;
export declare const wedgeUniversalEquivTy: Term;
export declare const wedgeCommEquivTy: Term;
export declare const smashCommEquivTy: Term;
export declare const s0SmashUnitEquivTy: Term;
export declare const s0ProdNotEquivS0SmashTy: Term;
export declare const smashMapAdjEquivTy: Term;
export declare const s1SmashMapEquivSuspMapTy: Term;
export declare const suspEquivCircleSmashTy: Term;
export declare function installSmashProduct(env: ElabEnv): ElabEnv;
export declare function installExtAlgebraBridge(env: ElabEnv): ElabEnv;
