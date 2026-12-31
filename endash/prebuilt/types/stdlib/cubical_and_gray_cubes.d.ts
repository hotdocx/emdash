/**
 * Phase G2 Standard Library: Cubical Types via Mixed-Variance Dependent Hom (`homdc`),
 * Intrinsic `CubeFaceCode(p, n)` (`{L, R, *}^n`), `SemiCubeCat1`, Horizontal & Vertical
 * Square Pasting, Iterated Lax/Gray Arrow Cubes, and Groupoidal Kan `hcomp2` Open-Box
 * Filling vs. Directed Open-Box Non-Fillability (`NC-11a`)
 * (`endash/src/stdlib/cubical_and_gray_cubes.ts`).
 *
 * Zero new kernel AST tags (`0 LOC` TCB delta) and zero axioms (`axiomsUsed.size === 0`).
 */
import { CatTerm, Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/**
 * `cubeFaceFamFn : Nat -> Nat -> Grpd 0` (`(n, p) |-> CubeFaceCode(p, n)`):
 * Uses `Bool` (`false = L`, `true = R`) to unify the two endpoint choices cleanly:
 *   - `C(0, 0) = Unit` (`cubeNil`)
 *   - `C(succ p', 0) = Empty`
 *   - `C(0, succ n') = Bool × C(0, n')` (`(side, rest)`)
 *   - `C(succ p', succ n') = Sum (Bool × C(succ p', n')) (C(p', n'))`
 *     (`inl (side, rest)` = fix endpoint `side ∈ {L, R}`, `inr rest` = `*` keep!)
 */
export declare const cubeFaceFamFn: Term;
export declare const cubeFaceCodeG: (p: Term, n: Term) => Term;
export declare const cubeFaceHomFn: Term;
export declare const cubeNil: Term;
/** Fix the new top coordinate to `side : Bool` (`false = L`, `true = R`). */
export declare const cubeFixFn: Term;
export declare const cubeFix: (side: Term, p: Term, n: Term, f: Term) => Term;
export declare const cubeLeft: (p: Term, n: Term, f: Term) => Term;
export declare const cubeRight: (p: Term, n: Term, f: Term) => Term;
/** Keep `*` on the new top coordinate (`CubeFaceCode(p, n) -> CubeFaceCode(succ p, succ n)`). */
export declare const cubeKeepFn: Term;
export declare const cubeKeep: (p: Term, n: Term, f: Term) => Term;
/** All-`*` identity word `cubeId(n) : CubeFaceCode(n, n)`. */
export declare const cubeIdFn: Term;
export declare const cubeId: (n: Term) => Term;
/** Elementary cubical coface `cubeCoface(side, n, i) : CubeFaceCode(n, succ n)`. */
export declare const cubeCofaceFn: Term;
export declare const cubeCoface: (side: Term, n: Term, i: Term) => Term;
/**
 * Structural substitution `cubeCompByNFn : Π (n p q : Nat), C(q, n) -> C(p, q) -> C(p, n)`:
 * Substitutes `f` into the `*` slots of `g` while passing fixed `{L, R}` coordinates through!
 */
export declare const cubeCompByNFn: Term;
export declare const cubeCompCat1Fn: Term;
export declare const cubeComp: (p: Term, q: Term, n: Term, g: Term, f: Term) => Term;
/** Left identity theorem for `CubeFaceCode` (note: `Prod` has judgmental Surjective Pairing η in `endash`!). */
export declare const cubeIdLeftByNProof: Term;
export declare const cubeIdLeftCat1Proof: Term;
/** Right identity theorem for `CubeFaceCode`. */
export declare const cubeIdRightByNProof: Term;
export declare const cubeIdRightCat1Proof: Term;
/** Associativity theorem for `CubeFaceCode`. */
export declare const cubeAssocByNProof: Term;
export declare const cubeAssocCat1Proof: Term;
/** Augmented Semi-Cube Category `SemiCubeCat1 : Cat1` (`Obj = Nat`, `Hom = CubeFaceCode`). */
export declare const semiCubeCat1Body: Term;
export declare const semiCubeCat1: Term;
/**
 * Curried Cartesian Hom bifunctor `homCurriedCartFun(level, C) : Functor(Op(C), Cart(C, CatCart(level)))`
 * sending `x1 |-> (x2 |-> Hom_C(x1, x2))`!
 */
export declare function homCurriedCartFun(level: number, C: CatTerm): Term;
/**
 * General mixed-variance **Cubical Dependent Hom** (`homdcCat`, `emdash3_2_cubical_dependent_hom.lp`):
 * Given `E : Functor(Op(K1), Cart(K2, CatCart(level)))`, `u : Obj(E[x1][x2])`, `v : Obj(E[y1][y2])`,
 * `a : Hom_K1(x1, y1)`, and `b : Hom_K2(x2, y2)`, forms the cross-fibre Hom category:
 *   `homdcCat(E, u, v, a, b) := Hom_{E[x1][y2]}( E[x1][b](u) , (E[a^op]_{y2})(v) )`!
 */
export declare function homdcCat(level: number, K1: CatTerm, K2: CatTerm, E: Term, x1: Term, y1: Term, x2: Term, y2: Term, u: Term, v: Term, a: Term, b: Term): CatTerm;
/**
 * **Judgmental `homdc` Square Specialization Theorem (`homdcRepresentableBetaProof`, by `refl`!)**:
 * Specializing `homdcCat` to `E = homCurriedCartFun(0, C)` evaluates **judgmentally** to
 * `Obj(Hom_{Hom_C(x1, y2)}(b ∘ u, v ∘ a))`!
 */
export declare const homdcRepresentableBetaTy: Term;
export declare const homdcRepresentableBetaProof: Term;
/**
 * **Vertical Pasting of Directed Cubical 2-Cells (`pasteSquaresVert`)**:
 * Given `σ1 : b1 ∘ u => v ∘ a` (top square: `u : x0 -> x1`, `v : y0 -> y1`, `a : x0 -> y0`, `b1 : x1 -> y1`)
 * and `σ2 : b2 ∘ u' => v' ∘ b1` (bottom square: `u' : x1 -> x2`, `v' : y1 -> y2`, `b2 : x2 -> y2`),
 * wait — for vertical pasting of `(u : x0 -> x1, u' : x1 -> x2)` and `(v : y0 -> y1, v' : y1 -> y2)`
 * with horizontal rungs `a0 : x0 -> y0`, `a1 : x1 -> y1`, `a2 : x2 -> y2`:
 *   - `σ_top : a1 ∘ u => v ∘ a0` in `Hom(x0, y1)`
 *   - `σ_bot : a2 ∘ u' => v' ∘ a1` in `Hom(x1, y2)`
 * Pastes `(v' ▷ σ_top) ∘ (σ_bot ◁ u) : a2 ∘ (u' ∘ u) => (v' ∘ v) ∘ a0`!
 */
export declare function pasteSquaresVert(C: CatTerm, x0: Term, x1: Term, x2: Term, y0: Term, y1: Term, y2: Term, u: Term, uPrime: Term, v: Term, vPrime: Term, a0: Term, a1: Term, a2: Term, sigmaTop: Term, sigmaBot: Term): Term;
/** `n`-fold Cartesian cube category `WalkingArrow^n : StrictCat 0`. */
export declare function walkingCubeCartCat(n: number): CatTerm;
/** `n`-fold Lax Arrow Cube category `FunCat('lax', WalkingArrow, ... C) : GrayCat 0`. */
export declare function laxArrowCubeCat(n: number, C: CatTerm): CatTerm;
/**
 * In Cartesian `WalkingArrow × WalkingArrow`, the two corner-to-corner composites
 * `(id_1, seg) ∘ (seg, id_0)` and `(seg, id_1) ∘ (id_0, seg)` are **strictly equal by `refl`**!
 */
export declare const cartesianSquareCommutesTy: Term;
export declare const cartesianSquareCommutesProof: Term;
/**
 * **Groupoidal Kan Open-Square Filler (`grpdOpenSquareHcomp2Proof`, `0` Axioms)**:
 * For ANY `X : Grpd 0` (including non-set HoTT types like `Circle`!), given an open 2-box
 * `(a0 : x00 = x01, u : x00 = x10, v : x01 = x11)`, synthesizes the missing bottom lid
 * `b := (v ∙ a0) ∙ sym(u) : x10 = x11` together with its 2-cell filler `b ∙ u = v ∙ a0`!
 */
export declare const grpdOpenSquareHcomp2Ty: Term;
export declare const grpdOpenSquareHcomp2Proof: Term;
/**
 * **Directed Open-Box Non-Fillability (`directedOpenHornUnfillableProof`, `NC-11a`)**:
 * Contrasts directly with `grpdOpenSquareHcomp2Proof`:
 * In `WalkingArrow : StrictCat 0`, the open 2-box with `x00 = 0, x01 = 0, x10 = 1, x11 = 0`
 * and edges `(a0 = id_0 : 0 -> 0, u = seg : 0 -> 1, v = id_0 : 0 -> 0)` has **NO** bottom
 * lid `b : Hom(1, 0)` closing `b ∘ seg = v ∘ a0` (`Σ b, (b ∘ seg = v ∘ a0) -> Empty`)!
 * Meanwhile, under groupoidification `WalkingArrow -> Path(Circle)` (`0,1 |-> base`, `seg |-> loop`),
 * the exact same open box `(refl, loop, refl)` **DOES** fill via `grpdOpenSquareHcomp2Proof`!
 */
export declare const directedOpenHornUnfillableTy: Term;
export declare const directedOpenHornUnfillableProof: Term;
/** Concrete `Circle` instantiation of `grpdOpenSquareHcomp2Proof` on `(refl, loop, refl)`. */
export declare const circleOpenBoxFillerTerm: Term;
export declare function ensureCubicalGlobals(globals?: GlobalEnv): GlobalEnv;
export declare function installCubicalAndGrayCubes(env: ElabEnv): ElabEnv;
/** Cubical codegeneracies `s_0 = fstFun : I^2 -> I` and `s_1 = sndFun : I^2 -> I`. */
export declare const cubeCodegProj2_0Fun: Term;
export declare const cubeCodegProj2_1Fun: Term;
/** Cubical cofaces `(id_I, const_0) : I -> I^2` and `(const_1, id_I) : I -> I^2`. */
export declare const cubeCoface2_Axis1ZeroFun: Term;
export declare const cubeCoface2_Axis0OneFun: Term;
/**
 * **Cubical Codegeneracy–Coface Triangle Identities (`NF-4C`, `0` axioms, proved by `refl`!)**:
 *   `(fstProj ∘ ⟨id_I, 0⟩ = id_I) × (sndProj ∘ ⟨1, id_I⟩ = id_I)` in `Functor(I, I)`!
 */
export declare const cubeCodegCofaceTrianglesTy: Term;
export declare const cubeCodegCofaceTrianglesProof: Term;
