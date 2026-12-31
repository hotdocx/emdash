/**
 * Phase P3 Standard Library — Book Chapter 27: Free Inversion, Groupoidification HIT,
 * Universal Theorem 27.1, Circle & Interval Recoveries, Non-Set Soundness (`NC-12a`),
 * Source functoriality, free completion, explicit 1-truncation and `Groupoidify ⊣ Path`
 * (`endash/src/stdlib/groupoidification.ts`).
 *
 * Upstream mathematical authorities:
 *   - `emdash2/book/chapters/27-free-inversion-and-groupoidification.md`
 *   - `emdash2/emdash3_2_groupoidification_hit.lp`
 *   - `emdash2/emdash3_2_groupoidification_universality.lp`
 *   - `emdash2/emdash3_2_groupoidification_interval_recovery.lp`
 *
 * Every theorem in this module is kernel-verified with **0 axioms** (`axiomsUsed.size === 0`).
 */
import { CatTerm, Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/** HoTT 1-groupoid predicate `IsGroupoidGrpd(G) := Π (x y : G), IsSetGrpd(x =_G y)`. */
export declare function isGroupoidGrpdG(G: Term): Term;
/** Strict functor carrier `Obj(FunctorCat('cart', dom, cod))`. */
export declare function strictFunTypeG(dom: CatTerm, cod: CatTerm): Term;
/** Edge action `η_C(f) : pt(C, x) =_{Groupoidify C} pt(C, y)` of the localization unit. */
export declare function groupoidifyUnitEdge(C: CatTerm, x: Term, y: Term, f: Term): Term;
/** Restriction `(Groupoidify C -> G) -> Functor(C, Path G)` via `Path_map(g) ∘ η_C`. */
export declare function groupoidifyRestrict(C: CatTerm, G: Term, g: Term): Term;
/** Kan extension `Functor(C, Path G) -> (Groupoidify C -> G)` via `groupoidifyRec`. */
export declare function groupoidifyExtend(C: CatTerm, G: Term, F: Term): Term;
/**
 * Reusable naturality-to-homotopy combinator:
 * Any lax transformation `α : Transf('lax', C, Path G, restrict(m1), restrict(m2))`
 * into `Path G` (where `G` is a 1-groupoid `hG : IsGroupoidGrpd G`) canonically induces
 * the pointwise homotopy `Π (u : Groupoidify C), m1 u =_G m2 u`!
 */
export declare function homotopyFromLaxPathTransf(C: CatTerm, G: Term, hG: Term, m1: Term, m2: Term, alpha: Term): Term;
export declare const groupoidifyUniversalEquivTy: Term;
export declare const groupoidifyUniversalEquivDefFn: Term;
export declare const groupoidifyUniversalEquivProof: Term;
/** Every arrow `f : Hom_C(x, y)` maps under `η_C` to an invertible cell in `Path(Groupoidify C)`. */
export declare const groupoidifyUnitEdgeIsIsoTy: Term;
export declare const groupoidifyUnitEdgeIsIsoProof: Term;
export declare const groupoidifyWalkingEndToCircleFn: Term;
export declare const groupoidifyWalkingEndFromCircleFn: Term;
/**
 * **`NC-12a` Soundness Control**:
 * `Groupoidify(WalkingEnd)` is a genuine non-discrete 1-groupoid (`IsSetGrpd(Groupoidify WalkingEnd) -> Empty`)!
 */
export declare const groupoidifyWalkingEndNotSetTy: Term;
export declare const groupoidifyWalkingEndNotSetProof: Term;
export declare const groupoidifyWalkingEndEquivCircleTy: Term;
export declare const groupoidifyWalkingEndEquivCircleProof: Term;
export declare const groupoidifyWalkingArrowEquivUnitTy: Term;
export declare const groupoidifyWalkingArrowEquivUnitProof: Term;
/**
 * Interval Path-Classification Theorem (`emdash3_2_groupoidification_interval_recovery.lp`):
 *   `Π (G : Grpd 0), IsGroupoidGrpd G -> TypeEquiv (Groupoidify WalkingArrow -> G) (Σ (a0 a1 : G), a0 =_G a1)`
 */
export declare function pathTripleG(G: Term): Term;
export declare const groupoidifyWalkingArrowMapEquivTy: Term;
export declare const groupoidifyWalkingArrowMapEquivProof: Term;
export declare function groupoidifyMapTerm(C: CatTerm, D: CatTerm, K: Term): Term;
export declare const groupoidifyMapTy: Term;
export declare const groupoidifyMapDefFn: Term;
export declare const groupoidifyMapIdTy: Term;
export declare const groupoidifyMapIdProof: Term;
export declare const groupoidifyMapCompTy: Term;
export declare const groupoidifyMapCompProof: Term;
export declare const groupoidifyPathReflectionEquivTy: Term;
export declare const groupoidifyPathReflectionEquivProof: Term;
export declare const groupoidifyAdjunctionNaturalityTy: Term;
export declare const groupoidifyAdjunctionNaturalityProof: Term;
export declare const groupoidifyRightTriangleTy: Term;
export declare const groupoidifyRightTriangleProof: Term;
export declare const groupoidifyLeftTriangleTy: Term;
export declare const groupoidifyLeftTriangleProof: Term;
export declare function installGroupoidification(env: ElabEnv): ElabEnv;
export declare function ensureGroupoidifyGlobals(): GlobalEnv;
