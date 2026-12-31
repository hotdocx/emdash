/**
 * Phase S4 Exploratory Standalone Module (`Cat.DirectedSpectra` — `NC-13b` Part 3):
 *   1. **2026-09-20 Corrected Marked-Arrow Cone–Coslice Adjunction (`L_1 ⊣ R_1`, `0` axioms!)**:
 *      - `PointedFunctor1((C, c_*), (D, d_*))` in `Cat_+`,
 *      - `MarkedConeMap1((C, c_*), (E, e_0, e_1, p_*))` representing morphisms in `Cat⟨→⟩` out of
 *        `L_1(C, c_*) := (1 ⋆ C, north, inr c_*, χ_{c_*})` into `(E, e_0, e_1, p_*)`,
 *      - `markedConeCosliceAdjEquivProof`:
 *          `MarkedConeMap1((C, c_*), (E, e_0, e_1, p_*)) ≃ PointedFunctor1((C, c_*), ((e_0 ↓ E), (e_1, p_*)))`!
 *   2. **Bare-Cone Collapse vs. Relative Cone-Pair Cofiber Recovery (`0` axioms!)**:
 *      - `bareConeGroupoidifyEquivUnitProof`: for EVERY `A : StrictCat 0`, `Groupoidify(1 ⋆ A) ≃ Unit`,
 *        hence bare cone cohomology collapses (`Trunc0(Groupoidify(1 ⋆ Path Bool) -> Circle) ≃ Unit`),
 *      - `relativeConeCofiberEquivSuspProof`: for EVERY `A : StrictCat 0`, the homotopy cofiber of the
 *        base inclusion `ι_A : Groupoidify(A) -> Groupoidify(1 ⋆ A)` satisfies
 *          `Cofiber(ι_A) ≃ Susp(Groupoidify A)`!
 *      - `relativeConeBoolCofiberEquivCircleProof` & `relativeConeBoolH1EquivIntProof`:
 *          `Cofiber(ι_{Path Bool}) ≃ Circle` and **`H^1(Cone(Bool), Bool; Z) ≃ Int`**!
 *   3. **Diagonal Projection Bridge to Loop / Endomorphism Towers (`0` axioms!)**:
 *      - `diagonalCosliceFiberEquivLoopProof`: on `Path(G)` at `g_0 : G`, the fiber of `fst : Obj(g_0 ↓ Path G) -> G`
 *        over `g_0` is equivalent to the based loop space `Ω_*(G, g_0) = (g_0 =_G g_0)`!
 *   4. **Mandatory Soundness & Negative Controls (`NC-13b` Part 3, `0` axioms!)**:
 *      - `naiveUnmarkedConeNotInitialProof`: `(WalkingArrow, 0)` has two distinct pointed endofunctors
 *        (`const_0` vs `id`), refuting `TypeEquiv(PointedEndo(WalkingArrow, 0), Unit) -> Empty`
 *        (whereas `(1, tt)` is initial in `Cat_+`! So naive `(A, a_*) ↦ (1 ⋆ A, north)` CANNOT be a left adjoint!),
 *      - `markedWalkingArrowSegNotIsoProof`: the marked arrow `seg : 0 -> 1` in `WalkingArrow` is non-invertible,
 *      - `bareVsRelativeConeBoolH1NeqProof`: `H^1(Cone(Bool), Bool; Z) ≄ H^1(Cone(Bool); Z)` (`Int ≄ Unit`)!
 *
 * Cleanly isolated from mainline `HoTT.Spectra` / `Cat.StableExt` / `Cat.SpectralSeq` (`Q4` decision);
 * **`0 LOC` TCB delta**; **`0` axioms** (`axiomsUsed.size === 0`).
 */
import { CatTerm, Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/** Pointed `Cat1` morphism `Σ (F : Functor1(C, D)), F_0(c_*) = d_*` in `Cat_+`. */
export declare function pointedFunctor1G(C: Term, cStar: Term, D: Term, dStar: Term): Term;
/**
 * Pointed Join Cone on `C` in `E` with apex `e_0` (`JoinSpectra`'s `pointedJoinCone1G`):
 *   `Σ (G : Functor1(C, E)) (leg : Π c : Obj C, Hom_E(e_0, G_0 c)),`
 *     `Π (c1 c2 : Obj C) (f : Hom_C(c1, c2)), G_1(f) ∘ leg(c1) = leg(c2)`.
 */
export declare function pointedJoinConeLocal1G(C: Term, E: Term, e0: Term): Term;
/**
 * Morphism in `Cat⟨→⟩` from `L_1(C, c_*) = (1 ⋆ C, north, inr c_*, χ_{c_*})` to `(E, e_0, e_1, p_*)`:
 * A cone `(G, leg, nat)` sending `north ↦ e_0`, paired with preservation of the marked arrow
 * `(G_0(c_*), leg(c_*)) =_{Obj(e_0 ↓ E)} (e_1, p_*)`!
 */
export declare function markedConeMap1G(C: Term, cStar: Term, E: Term, hSetE: Term, e0: Term, e1: Term, pStar: Term): Term;
export declare const coneToCosLawsTy: Term;
export declare const coneToCosLawsProof: Term;
export declare const coneToCosMapTy: Term;
export declare const coneToCosMapDef: Term;
export declare const cosToConeLawsTy: Term;
export declare const cosToConeLawsProof: Term;
export declare const cosToConeMapTy: Term;
export declare const cosToConeMapDef: Term;
/**
 * **Theorem `markedConeCosliceAdjEquivProof` (`0` axioms!)**:
 * Proves the 2026-09-20 Corrected Marked-Arrow Cone–Coslice Adjunction:
 *   `MarkedConeMap1((C, c_*), (E, e_0, e_1, p_*)) ≃ PointedFunctor1((C, c_*), ((e_0 ↓ E), (e_1, p_*)))`!
 */
export declare const markedConeCosliceAdjEquivTy: Term;
export declare const markedConeCosliceAdjEquivProof: Term;
export declare const markedAdjCoreProof: Term;
export declare function coneCat(A: CatTerm): CatTerm;
/**
 * **Theorem `bareConeGroupoidifyEquivUnitProof` (`0` axioms!)**:
 * For EVERY `A : StrictCat 0`, `Groupoidify(1 ⋆ A) ≃ Unit`!
 */
export declare const bareConeGroupoidifyEquivUnitTy: Term;
export declare const bareConeGroupoidifyEquivUnitProof: Term;
/**
 * **Relative Cone-Pair Cofiber Theorem (`relativeConeCofiberEquivSuspProof`, `0` axioms!)**:
 * For EVERY `A : StrictCat 0`, let `ι_A : Groupoidify(A) -> Groupoidify(1 ⋆ A)` be the
 * induced map of the base inclusion `joinInrFun(1, A) : A -> 1 ⋆ A`.
 * Because `Groupoidify(1 ⋆ A) ≃ Unit` (`bareConeGroupoidifyEquivUnitProof`) and `Unit` has
 * judgmental η, `Cofiber(ι_A) ≃ Susp(Groupoidify A)`!
 */
export declare function coneBaseInclMapTerm(A: CatTerm): Term;
export declare const relativeConeCofiberEquivSuspTy: Term;
export declare const relativeConeCofiberEquivSuspProof: Term;
export declare const bareConeBoolH1EquivUnitTy: Term;
export declare const bareConeBoolH1EquivUnitProof: Term;
export declare const relativeConeBoolCofiberEquivCircleTy: Term;
export declare const relativeConeBoolCofiberEquivCircleProof: Term;
export declare const relBoolCofToCircleProof: Term;
export declare const relativeConeBoolH1EquivIntTy: Term;
export declare const relativeConeBoolH1EquivIntProof: Term;
/**
 * **Theorem `diagonalCosliceFiberEquivLoopProof` (`0` axioms!)**:
 * For any `(G, g0)` in `PointedGrpd 0`, the homotopy fiber of the target projection
 * `fst : (Σ y : G, g0 =_G y) -> G` (the object space of the coslice `g0 ↓ Path(G)`)
 * over the basepoint `g0` is equivalent to the based loop space `Ω_*(G, g0) = (g0 =_G g0)`!
 */
export declare const diagonalCosliceFiberEquivLoopTy: Term;
export declare const diagonalCosliceFiberEquivLoopProof: Term;
/**
 * **`NC-13b.3a` (`naiveUnmarkedConeNotInitialProof`, `0` axioms!)**:
 * In pointed strict categories `(C, c_*)`, `(TerminalCat, tt)` has contractible pointed maps out
 * (`≃ Unit`), whereas the unmarked cone `(1 ⋆ 1, north) ≃ (WalkingArrow, 0)` has TWO distinct
 * pointed endofunctors (`const_0` vs `id_WalkingArrow`), refuting contractibility into `Empty`!
 * Hence `(A, a_*) ↦ (1 ⋆ A, north)` does NOT preserve the initial pointed category `(1, tt)`
 * and CANNOT be a left adjoint on `Cat_+`!
 */
export declare const pointedArrowEndoG: Term;
export declare const naiveUnmarkedConeNotInitialTy: Term;
export declare const naiveUnmarkedConeNotInitialProof: Term;
/** `NC-13b.3b`: Marked arrow `seg : 0 -> 1` in `WalkingArrow` is non-invertible (`0` axioms). */
export declare const markedWalkingArrowSegNotIsoTy: Term;
export declare const markedWalkingArrowSegNotIsoProof: Term;
/**
 * **`NC-13b.3c` (`bareVsRelativeConeBoolH1NeqProof`, `0` axioms!)**:
 * `H^1(Cone(Bool), Bool; Z) ≃ Int` is provably NOT equivalent to `H^1(Cone(Bool); Z) ≃ Unit`!
 */
export declare const bareVsRelativeConeBoolH1NeqTy: Term;
export declare const bareVsRelativeConeBoolH1NeqProof: Term;
export declare function installDirectedConeSpectra(env: ElabEnv): ElabEnv;
export declare function ensureDirectedSpectraGlobals(): GlobalEnv;
