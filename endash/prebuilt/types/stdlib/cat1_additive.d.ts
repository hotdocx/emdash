/**
 * Phase H4 Standard Library (Part 1): Two-Tier `StrictCat -> Cat1` Bridge,
 * `Adjunction1`, `AbGroup` / `AbHom` Algebra, `PreadditiveCat`, `Biproduct`, &
 * `AdditiveCat` (`endash/src/stdlib/cat1_additive.ts`).
 *
 * Architectural Role:
 *   - Bridges native strict ω-categories (`C : StrictCat 0`) canonically to algebraic
 *     1-categories (`Cat1`, with `id_left := refl`, `id_right := refl`, `assoc := refl`),
 *     preserving Subject Reduction on open functors out of `WalkingArrow` / `WalkingEnd`.
 *   - Provides full kernel-verified equational infrastructure (`0` axioms) for
 *     Abelian groups, enriched Preadditive categories, and Additive biproducts.
 */
import { CatTerm, Term } from '../ast';
import { ElabEnv } from '../elab/env';
/** Let-sharing combinator `appG(lamG(name, ty, body), val)`: checks & evaluates `val` ONCE! */
export declare function letG(name: string, ty: Term, val: Term, body: (x: Term) => Term): Term;
/** Zero-indexed field projection from a right-nested `total`-field Sigma/Prod tuple. */
export declare function projAt(tuple: Term, idx: number, total: number): Term;
export interface EqStep {
    readonly lhs: Term;
    readonly rhs: Term;
    readonly proof: Term;
}
/** Compose `[x0 = x1, x1 = x2, ..., x_{k-1} = x_k]` into a single path `x0 = x_k`. */
export declare function eqChain(ty: Term, steps: readonly EqStep[]): Term;
/** Binary congruence: from `pA : a1 = a2` and `pB : b1 = b2`, prove `fn(a1, b1) = fn(a2, b2)`. */
export declare function eqCongr2(tyA: Term, tyB: Term, tyC: Term, fn2: (a: Term, b: Term) => Term, a1: Term, a2: Term, pA: Term, b1: Term, b2: Term, pB: Term): Term;
export declare function cat1LawsTy(Obj: Term, Hom: Term, id: Term, comp: Term): Term;
/** Algebraic 1-Category `Cat1 : Grpd 1`. */
export declare const cat1G: Term;
export declare const cat1Obj: (C: Term) => Term;
export declare const cat1Hom: (C: Term, x: Term, y: Term) => Term;
export declare const cat1Id: (C: Term, x: Term) => Term;
export declare const cat1Comp: (C: Term, x: Term, y: Term, z: Term, g: Term, f: Term) => Term;
export declare const cat1IdLeft: (C: Term, x: Term, y: Term, f: Term) => Term;
export declare const cat1IdRight: (C: Term, x: Term, y: Term, f: Term) => Term;
export declare const cat1Assoc: (C: Term, w: Term, x: Term, y: Term, z: Term, h: Term, g: Term, f: Term) => Term;
export declare function mkCat1(Obj: Term, Hom: Term, id: Term, comp: Term, idLeft: Term, idRight: Term, assoc: Term): Term;
/**
 * **Two-Tier Bridge (`strictCatToCat1`)**:
 * Every native `C : StrictCat 0` canonically projects to an algebraic `Cat1`,
 * with `id_left`, `id_right`, and `assoc` proved judgmentally by `refl`!
 */
export declare function strictCatToCat1(C: CatTerm): Term;
export declare const strictCatToCat1Fn: Term;
/** Algebraic isomorphism `Iso1(C, A, B)` in `Cat1`. */
export declare function iso1G(C: Term, A: Term, B: Term): Term;
/** Algebraic `Functor1(C, D)` between `Cat1`s. */
export declare function functor1G(C: Term, D: Term): Term;
export declare const functor1Map0: (F: Term, x: Term) => Term;
export declare const functor1Map1: (F: Term, x: Term, y: Term, f: Term) => Term;
export declare const functor1MapId: (F: Term, x: Term) => Term;
/** Project a native strict functor `F : Functor(A, B)` to `Functor1(toCat1(A), toCat1(B))` (`refl` laws!). */
export declare function strictFunctorToFunctor1(A: CatTerm, B: CatTerm, F: Term): Term;
/** Algebraic `Adjunction1(C, D, F, G)` via whole Hom-bijection + inverse laws + naturality. */
export declare function adjunction1G(C: Term, D: Term, F: Term, G: Term): Term;
/** Project a native Došen `Adjunction(A, B, F, G)` to `Adjunction1(toCat1(A), toCat1(B), F1, G1)`. */
export declare const nativeAdjunctionToAdjunction1Ty: Term;
export declare function abGroupLawsTy(Carrier: Term, zeroEl: Term, add: Term, neg: Term): Term;
export declare const abGroupG: Term;
export declare const abCarrier: (G: Term) => Term;
export declare const abZero: (G: Term) => Term;
export declare const abAdd: (G: Term, x: Term, y: Term) => Term;
export declare const abNeg: (G: Term, x: Term) => Term;
export declare const abSub: (G: Term, x: Term, y: Term) => Term;
export declare const abAddZero: (G: Term, x: Term) => Term;
export declare const abZeroAdd: (G: Term, x: Term) => Term;
export declare const abAddAssoc: (G: Term, x: Term, y: Term, z: Term) => Term;
export declare const abAddComm: (G: Term, x: Term, y: Term) => Term;
export declare const abAddLeftNeg: (G: Term, x: Term) => Term;
/** Proved: `x + (-x) = 0` (`add_comm` + `add_left_neg`). */
export declare function proveAbAddRightNeg(G: Term, x: Term): Term;
/** Proved: left cancellation `z + x = z + y -> x = y`. */
export declare function proveAbAddLeftCancel(G: Term, z: Term, x: Term, y: Term, p: Term): Term;
/** Proved: right cancellation `x + z = y + z -> x = y`. */
export declare function proveAbAddRightCancel(G: Term, z: Term, x: Term, y: Term, p: Term): Term;
/** Proved: `-0 = 0`. */
export declare function proveAbNegZero(G: Term): Term;
/** Proved: `x - y = 0 -> x = y`. */
export declare function proveAbSubEqZeroToEq(G: Term, x: Term, y: Term, p: Term): Term;
/** Proved: `x = y -> x - y = 0`. */
export declare function proveAbEqToSubEqZero(G: Term, x: Term, y: Term, p: Term): Term;
/** Abelian group homomorphism `AbHom(A, B)`. */
export declare function abHomG(A: Term, B: Term): Term;
export declare const abHomMap: (f: Term, x: Term) => Term;
export declare const abHomAdd: (f: Term, x: Term, y: Term) => Term;
export declare const abHomZero: (f: Term) => Term;
export declare const abHomNeg: (f: Term, x: Term) => Term;
/**
 * Construct an `AbHom(A, B)` from `(map, mapAdd)` alone — automatically proving
 * `map(0) = 0` and `map(-x) = -map(x)` by left cancellation in `B`!
 */
export declare function mkAbHomFromAdd(A: Term, B: Term, map: Term, mapAdd: Term): Term;
/** Proved: `f(x - y) = f(x) - f(y)`. */
export declare function proveAbHomSub(A: Term, B: Term, f: Term, x: Term, y: Term): Term;
/**
 * `PreadditiveCat : Grpd 1`:
 * A `Cat1` equipped with Abelian-group enrichment `(zero, add, neg)` on each `Hom(X, Y)`
 * and bilinear composition laws (`comp_add_left`, `comp_add_right`, `comp_zero_left`, `comp_zero_right`).
 */
export declare const preadditiveCatG: Term;
export declare const preCat: (P: Term) => Term;
export declare const preZeroMor: (P: Term, X: Term, Y: Term) => Term;
export declare const preAddMor: (P: Term, X: Term, Y: Term, f: Term, g: Term) => Term;
export declare const preNegMor: (P: Term, X: Term, Y: Term, f: Term) => Term;
export declare const preSubMor: (P: Term, X: Term, Y: Term, f: Term, g: Term) => Term;
export declare function preHomAbGroup(P: Term, X: Term, Y: Term): Term;
export declare const preCompAddLeft: (P: Term, X: Term, Y: Term, Z: Term, f: Term, g1: Term, g2: Term) => Term;
export declare const preCompAddRight: (P: Term, X: Term, Y: Term, Z: Term, f1: Term, f2: Term, g: Term) => Term;
export declare const preCompZeroLeft: (P: Term, X: Term, Y: Term, Z: Term, f: Term) => Term;
export declare const preCompZeroRight: (P: Term, X: Term, Y: Term, Z: Term, g: Term) => Term;
/** Binary Biproduct `BiproductData(P, A, B)` in a `PreadditiveCat`. */
export declare function biproductDataG(P: Term, A: Term, B: Term): Term;
/**
 * Proved universal biproduct product uniqueness:
 * Given `B : BiproductData(P, A1, A2)` and `h : Hom(T, S)`,
 * `h = i1 o (p1 o h) + i2 o (p2 o h)`!
 */
export declare const biproductEtaTy: Term;
export declare const biproductEtaProof: Term;
/** `AdditiveCat : Grpd 1`: `PreadditiveCat` + zero object `0` + chosen binary biproducts `A ⊕ B`. */
export declare const additiveCatG: Term;
export declare const nativeAdjunctionToAdjunction1Proof: Term;
export declare function installCat1AndAdditive(env: ElabEnv): ElabEnv;
