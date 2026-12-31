/**
 * Phase L6: Two-Act Functorial Bridge (`endash/src/stdlib/list_functorial_bridge.ts`).
 *
 * Connects Act I's Lean-style `Init.Data.List` (`Grpd(0)`) directly to Act II's
 * directed/functorial ω-category layer (`StrictCat(0)`), with ZERO new kernel
 * `CatTerm` or `Term` constructors:
 *
 *   1. Bridge 1 (`WalkingEnd` <-> `Nat` <-> `List Unit`):
 *      - `List.unitEquivNat : TypeEquiv (List Unit) Nat`
 *      - `WalkingEnd.homEquivListUnit : TypeEquiv (Obj (Hom WalkingEnd base base)) (List Unit)`
 *      - `WalkingEnd.toListUnit_comp : ∀ p q, toListUnit (q ∘ p) = toListUnit q ++ toListUnit p`
 *        (sending `id_base ↦ []`, `walkingLoop ↦ [()]`, and `q ∘ p ↦ toListUnit q ++ toListUnit p`!)
 *
 *   2. Bridge 2 (`List α ≃ Σ (n : Nat), Tuple α n` & Directed `ListCat(C)`):
 *      - `List.sigmaTupleEquiv : ∀ (α : Type 0), TypeEquiv (List α) (Σ (n : Nat), Tuple α n)`
 *      - `listCat(C) := SigmaCat('+', Path(Nat), TupleCatFam(C)) : StrictCat(0)`
 *      - `listCatCoreFun : Functor(Path(StrictCat 0), CatCart 0)`
 *      - `tupleMapFun`, `reverseTupleFun`, `reverseListCatFixedLenFun`, `singletonListCatFun`
 *      - Strict natural transformations (`reverseTupleInvolutiveTransf`,
 *        `reverseTupleMapListCatTransf`, and non-identity `prependArrowListCatTransf`)
 *        whose `strictNatEq` squares reduce judgmentally to `refl`!
 */
import { CatTerm, Term } from '../ast';
import { ElabEnv } from '../elab/env';
/** Concrete length-`n` right-nested product category `C × (C × ... × 1)`. */
export declare function tupleCatFixed(C: CatTerm, n: number): CatTerm;
/**
 * Dependent category object `tupleCatObj(C, n) : StrictCatU(0)` for arbitrary
 * open `n : Nat`, defined by `nat-elim`:
 *   `tupleCatObj(C, 0) ≡ 1`
 *   `tupleCatObj(C, succ k) ≡ C × tupleCatObj(C, k)`
 */
export declare function tupleCatObj(C: CatTerm, n: Term): Term;
/**
 * Strict covariant family `tupleCatFam(C) : Functor(Path(Nat), CatCart(0))` :=
 *   `Core_incl(CatCart(0)) ∘ Path_map(n ↦ tupleCatObj(C, n))`.
 */
export declare function tupleCatFam(C: CatTerm): Term;
/**
 * Directed category of lists over `C : StrictCat(0)`:
 *   `ListCat(C) := Sigma+('+', Path(Nat), tupleCatFam(C))`
 * requiring ZERO new kernel `CatTerm`s!
 *
 * - Objects: `(n : Nat, (x_1, (..., (x_n, tt))))`
 * - 1-cells `(m, xs) -> (n, ys)`: `(p : m =_Nat n, (f_1, (..., (f_n, tt))))`
 *   where each `f_i` is a directed 1-cell in `C`, composed componentwise!
 */
export declare function listCat(C: CatTerm): CatTerm;
/**
 * Core functor `listCatCoreFun : Functor(Path(StrictCat(0)), CatCart(0))`
 * sending each strict ω-category `C : StrictCat(0)` to `ListCat(C) : StrictCat(0)`.
 */
export declare const listCatCoreFun: Term;
/**
 * Functorial action `tupleMapFun(C, D, F, n) : Functor(TupleCat(C, n), TupleCat(D, n))`
 * applying a strict ω-functor `F : Functor(C, D)` elementwise to objects and arrows.
 */
export declare function tupleMapFun(C: CatTerm, D: CatTerm, F: Term, n: number): Term;
/**
 * Categorical `snoc` functor `snocTupleFun(C, n) : Functor(C × TupleCat(C, n), TupleCat(C, n + 1))`
 * appending the leading `C` element & arrow onto the right end of an `n`-tuple!
 */
export declare function snocTupleFun(C: CatTerm, n: number): Term;
/**
 * Purely categorical tuple reversal functor:
 *   `reverseTupleFun(C, n) : Functor(TupleCat(C, n), TupleCat(C, n))`
 * reversing `(x_1, ..., x_n) ↦ (x_n, ..., x_1)` on objects AND `(f_1, ..., f_n) ↦ (f_n, ..., f_1)`
 * on directed 1-cells (and higher cells!) of `C`!
 */
export declare function reverseTupleFun(C: CatTerm, n: number): Term;
/**
 * Canonical length-`n` reversal functor into `ListCat(C)`:
 *   `reverseListCatFixedLenFun(C, n) : Functor(TupleCat(C, n), ListCat(C))`
 */
export declare function reverseListCatFixedLenFun(C: CatTerm, n: number): Term;
/**
 * Canonical singleton functor `singletonListCatFun(C) : Functor(C, ListCat(C))`
 * sending `x ↦ ⟨1, (x, tt)⟩` and `f : x -> y ↦ ⟨refl_1, (f, tt)⟩`.
 */
export declare function singletonListCatFun(C: CatTerm): Term;
/**
 * Strict natural transformation (`mode = 'cart'`) witnessing involutivity of
 * `reverseTupleFun(C, n)` (`reverse ∘ reverse => id`), whose `strictNatEq`
 * reduces judgmentally to `refl` on open directed 1-cell tuples!
 */
export declare function reverseTupleInvolutiveTransf(C: CatTerm, n: number): Term;
/**
 * Strict natural transformation (`mode = 'cart'`) into `ListCat(D)` witnessing
 * naturality of `reverse` across functorial `map F` (`intro_n ∘ reverse_D ∘ map_F => intro_n ∘ map_F ∘ reverse_C`),
 * whose `strictNatEq` reduces judgmentally to `refl` on open directed 1-cells!
 */
export declare function reverseTupleMapListCatTransf(C: CatTerm, D: CatTerm, F: Term, n: number): Term;
/**
 * Non-identity strict natural transformation (`lamTransf('cart', ...)`) into `ListCat(C)`:
 * Given any directed 1-cell `u : Hom_C(x, y)` (such as `walkingLoop` in `WalkingEnd`),
 * constructs:
 *   - `consXFun : Functor(C, ListCat(C))` sending `z ↦ ⟨2, (x, (z, tt))⟩`
 *   - `consYFun : Functor(C, ListCat(C))` sending `z ↦ ⟨2, (y, (z, tt))⟩`
 *   - `transf : Transf('cart', C, ListCat(C), consXFun, consYFun)` with component
 *     `⟨refl_2, (u, (id_z, tt))⟩`, whose `strictNatEq` along ANY open directed arrow
 *     `g : Hom_C(z1, z2)` reduces **judgmentally to `refl`**!
 */
export declare function prependArrowListCatTransf(C: CatTerm, x: Term, y: Term, u: Term): {
    readonly consXFun: Term;
    readonly consYFun: Term;
    readonly transf: Term;
};
export declare function installListFunctorialBridge(env: ElabEnv): ElabEnv;
