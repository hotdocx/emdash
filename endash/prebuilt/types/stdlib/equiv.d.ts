/**
 * Phase 3 Standard Library: Equivalences, Truncation Levels (`IsSet`, `IsDiscreteCat`,
 * `IsNCat`), `homToPath`, `IsIsoCell`, and Equivalence Transfer of `IsSet`.
 *
 * All definitions are pure `Grpd` (`SigmaGrpd`, `PiGrpd`, `EqGrpd`) terms matching
 * `src/stdlib_types.ts` judgmentally!
 */
import { CatTerm, Term } from '../ast';
/**
 * `QuasiInverse(A, B, f)` :=
 *   `Sigma (g : B -> A), (Pi (x : A), g(f(x)) =_A x) x (Pi (y : B), f(g(y)) =_B y)`
 */
export declare function quasiInverseG(A: Term, B: Term, f: Term): Term;
/** `InverseData(A, B)` := `Sigma (f : A -> B), QuasiInverse(A, B, f)` */
export declare function inverseDataG(A: Term, B: Term): Term;
/** Construct an inhabitant of `InverseData(A, B)` from `(to, from, leftInv, rightInv)`. */
export declare function mkInverseData(A: Term, B: Term, to: Term, from: Term, leftInv: Term, rightInv: Term): Term;
export declare function reverseInverseData(A: Term, B: Term, data: Term): Term;
export declare function composeInverseData(A: Term, B: Term, C: Term, e1: Term, e2: Term): Term;
/** `IsSetGrpd(A)` := `Pi (x y : A) (p q : x =_A y), p =_{x = y} q` */
export declare function isSetGrpdG(A: Term): Term;
/**
 * `IsGroupoidalCat1(C)` :=
 *   `Pi (x y : Obj C), QuasiInverse(x =_{Obj C} y, Obj(Hom_C(x, y)), p |-> Core_incl(C)[p])`
 */
export declare function isGroupoidalCat1G(C: CatTerm): Term;
/** `IsDiscreteCat(C)` := `IsSetGrpd(Obj C) x IsGroupoidalCat1(C)` */
export declare function isDiscreteCatG(C: CatTerm): Term;
/** Recursive categorical truncation level `IsNCat(n, C)`. */
export declare function isNCatG(n: number, C: CatTerm): Term;
/**
 * Extract `homToPath(C, disc, x, y, alpha) : x =_{Obj C} y` from
 * `disc : IsDiscreteCat(C)` and `alpha : Obj(Hom_C(x, y))`.
 */
export declare function homToPath(_C: CatTerm, disc: Term, x: Term, y: Term, alpha: Term): Term;
/**
 * Categorical isomorphism predicate `IsIsoCell(C, x, y, f)` :=
 *   `Sigma (g : Hom_C(y, x)), (g o f = id_x) x (f o g = id_y)`
 */
export declare function isIsoCellG(C: CatTerm, x: Term, y: Term, f: Term): Term;
/**
 * Path groupoid lemma `pathRightInvCancel : r o sym(r) = refl(v)` for `r : u =_A v`,
 * proved in 1 step by `eqJ`!
 */
export declare function pathRightInvCancel(A: Term, u: Term, v: Term, r: Term): Term;
/**
 * Transfer `IsSet(B)` along any equivalence `equivAB : InverseData(A, B)` to obtain
 * `IsSet(A)` (`Pi (x y : A) (p q : x = y), p = q`)!
 */
export declare function isSetFromInverseData(A: Term, B: Term, equivAB: Term, isSetB: Term): Term;
