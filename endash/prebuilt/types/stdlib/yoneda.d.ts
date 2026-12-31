/**
 * Phase 2 Standard Library: Directed `PathOut` Coslice & Covariant Yoneda /
 * Arrow Induction (`src/stdlib/yoneda.ts`).
 *
 * Demonstrates that covariant directed arrow induction is 100% derivable in the
 * `endash` standard library from:
 *   1. `Sigma+` (`sigma-cat`),
 *   2. `Rep(Z, x) = Hom_Z(x, -)` (`hom-rep-fun`),
 *   3. Cocartesian lift `(p, id_{E[p](u)})` (`sigma-transport-cell`), and
 *   4. Family functorial transport `E[rho](u0)` (`fapp1` / `fapp0`)
 * with ZERO extra kernel axioms—and satisfies BOTH the reflexivity beta law AND
 * the functorial step law JUDGMENTALLY (proved by `refl`)!
 */
import { CatTerm, Term } from '../ast';
/**
 * Outgoing directed path / coslice category `PathOut(Z, x) := Sigma+(Z, Hom_Z(x, -))`.
 */
export declare function pathOutCat(level: number, Z: CatTerm, x: Term): CatTerm;
/**
 * Object `(y, p) : Obj(PathOut(Z, x))` for `y : Obj(Z)` and `p : Hom_Z(x, y)`.
 */
export declare function pathOutObj(_level: number, Z: CatTerm, x: Term, y: Term, p: Term): Term;
/**
 * Initial / reflexive object `reflOut(Z, x) := (x, id_x) : Obj(PathOut(Z, x))`.
 */
export declare function reflOutObj(level: number, Z: CatTerm, x: Term): Term;
/**
 * Canonical Yoneda contraction arrow in `PathOut(Z, x)`:
 *   `rho(y, p) := (p, id_p) : Hom(PathOut(Z, x), (x, id_x), (y, p))`
 * Note that `Rep(Z, x)[p](id_x) = p o id_x === p` judgmentally in `endash`!
 */
export declare function pathOutContractionCell(level: number, Z: CatTerm, x: Term, y: Term, p: Term): Term;
/**
 * Strict extension arrow in `PathOut(Z, x)` induced by `f : Hom_Z(y, y2)`:
 *   `ext(f) := (f, id_{f o p}) : Hom(PathOut(Z, x), (y, p), (y2, f o p))`
 */
export declare function pathOutExtCell(level: number, Z: CatTerm, x: Term, y: Term, y2: Term, p: Term, f: Term): Term;
/**
 * Covariant directed arrow / Yoneda induction on objects:
 * Given `E : Functor(PathOut(Z, x), CatCart(level))` and `u0 : Obj(E[(x, id_x)])`,
 * produces `E[rho(y, p)](u0) : Obj(E[(y, p)])` for any `y : Obj(Z)` and `p : Hom_Z(x, y)`.
 */
export declare function pathOutIndObj(level: number, Z: CatTerm, x: Term, E: Term, u0: Term, y: Term, p: Term): Term;
/**
 * Judgmental reflexivity beta theorem (proved by `refl`!):
 *   `Π (Z : StrictCat 0) (x : Obj Z) (E : Catd(PathOut(Z, x))) (u0 : Obj(E[reflOut])),
 *      pathOutIndObj(Z, x, E, u0, x, id_x) = u0`
 */
export declare const pathOutIndBetaReflTy: Term;
export declare const pathOutIndBetaReflProof: Term;
/**
 * Judgmental functorial step theorem (proved by `refl`!):
 *   `E[ext(f)](pathOutIndObj(Z, x, E, u0, y, p)) = pathOutIndObj(Z, x, E, u0, y2, f o p)`
 * EVEN FOR AN OPEN VARIABLE FAMILY `E`!
 */
export declare const pathOutIndBetaStepTy: Term;
export declare const pathOutIndBetaStepProof: Term;
