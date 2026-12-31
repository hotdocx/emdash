/**
 * Phase G1 Standard Library: Simplicial Types via Iterated `PathOut`,
 * Intrinsic `SimplexFaceCode(p, n)` (`skip` / `keep`), Semi-Simplex Category
 * `DeltaInjCat1`, Decalage, Directed Triangles (`α_012 : p_12 ∘ p_01 => p_02`),
 * 4-Face Directed Tetrahedra (`Θ : t_012 -> t_013`), Variable-Dimension `S_n`,
 * and Strict Nerve Functor (`endash/src/stdlib/simplicial_pathout.ts`).
 *
 * Zero new kernel AST tags (`0 LOC` TCB delta) and zero axioms (`axiomsUsed.size === 0`).
 */
import { CatTerm, Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/**
 * `simplexFaceFamFn : Nat -> Nat -> Grpd 0` (`(n, p) |-> SimplexFaceCode(p, n)`):
 *   - `F(0, 0) = Unit` (`faceNil`)
 *   - `F(succ p', 0) = Empty` (impossible: cannot pick >0 vertices from 0!)
 *   - `F(0, succ n') = F(0, n')` (must skip the new vertex)
 *   - `F(succ p', succ n') = Sum (F(succ p', n')) (F(p', n'))`
 *     (`inl` = `skip`, `inr` = `keep`)
 */
export declare const simplexFaceFamFn: Term;
/** `SimplexFaceCode(p, n) : Grpd 0` — injective monotone maps `[p]_+ -> [n]_+` (shared via `GlobalEnv`). */
export declare const simplexFaceCodeG: (p: Term, n: Term) => Term;
export declare const simplexFaceHomFn: Term;
/** Empty face code `faceNil : SimplexFaceCode(0, 0)`. */
export declare const faceNil: Term;
/** `faceSkip(p, n, f) : SimplexFaceCode(p, succ n)` for `f : SimplexFaceCode(p, n)`. */
export declare const faceSkipFn: Term;
export declare const faceSkip: (p: Term, n: Term, f: Term) => Term;
/** `faceKeep(p, n, f) : SimplexFaceCode(succ p, succ n)` for `f : SimplexFaceCode(p, n)`. */
export declare const faceKeepFn: Term;
export declare const faceKeep: (p: Term, n: Term, f: Term) => Term;
/** Identity face code `faceId(n) : SimplexFaceCode(n, n)` (all-`keep` word). */
export declare const faceIdFn: Term;
export declare const faceId: (n: Term) => Term;
/**
 * Elementary coface `cofaceDelta(n, i) : SimplexFaceCode(n, succ n)` (`0 <= i <= n` from top):
 *   - `i = 0`: skips the top vertex `n` (`faceSkip(n, n, faceId(n))`)
 *   - `i = succ i'`: keeps the top vertex `n` and skips `i'` below (`faceKeep(..., cofaceDelta(n', i'))`)
 */
export declare const cofaceDeltaFn: Term;
export declare const cofaceDelta: (n: Term, i: Term) => Term;
/**
 * `faceCompByNFn : Π (n p q : Nat), F(q, n) -> F(p, q) -> F(p, n)`
 * Substitutes `f` into the kept slots of `g` by structural recursion on `n`.
 */
export declare const faceCompByNFn: Term;
/** `Cat1`-ordered face composition `(p, q, n, g, f) |-> g ∘ f`. */
export declare const faceCompCat1Fn: Term;
export declare const faceComp: (p: Term, q: Term, n: Term, g: Term, f: Term) => Term;
/** Left identity theorem: `∀ p n (f : F(p, n)), faceComp(p, n, n, faceId(n), f) = f`. */
export declare const faceIdLeftByNProof: Term;
export declare const faceIdLeftCat1Proof: Term;
/** Right identity theorem: `∀ q n (g : F(q, n)), faceComp(q, q, n, g, faceId(q)) = g`. */
export declare const faceIdRightByNProof: Term;
export declare const faceIdRightCat1Proof: Term;
/** Associativity theorem: `h ∘ (g ∘ f) = (h ∘ g) ∘ f`. */
export declare const faceAssocByNProof: Term;
export declare const faceAssocCat1Proof: Term;
/** Augmented Semi-Simplex Category `DeltaInjCat1 : Cat1` (`Obj = Nat`, `Hom = SimplexFaceCode`). */
export declare const deltaInjCat1Body: Term;
export declare const deltaInjCat1: Term;
/**
 * **Decalage Endofunctor** `decalageFunctor1 : Functor1(DeltaInjCat1, DeltaInjCat1)`:
 * Sends `p |-> succ p` on objects and `f : Face(p, q) |-> faceKeep(p, q, f)` on morphisms;
 * both `map_id` and `map_comp` hold **judgmentally by `refl`**!
 */
export declare const decalageFunctor1: Term;
export declare const faceCodeGtEmptyTy: Term;
export declare const faceCodeGtEmptyProof: Term;
/** `S_1(C, x0) := PathOut(C, x0)` (category of outgoing 1-simplices from `x0`). */
export declare function simplex1Cat(level: number, C: CatTerm, x0: Term): CatTerm;
/** `S_2(C, x0, e01) := PathOut(PathOut(C, x0), e01)` (category of directed 2-simplices on `e01`). */
export declare function simplex2Cat(level: number, C: CatTerm, x0: Term, e01: Term): CatTerm;
/**
 * Construct a native 2-simplex `t012 : Obj(S_2(C, x0, (x1, p01)))` from vertices `(x0, x1, x2)`,
 * edges `(p01, p12, p02)`, and directed 2-cell filler `α012 : Hom_{Hom_C(x0, x2)}(p12 ∘ p01, p02)`!
 */
export declare function mkSimplex2(level: number, C: CatTerm, x0: Term, x1: Term, x2: Term, p01: Term, p12: Term, p02: Term, alpha012: Term): Term;
/** Native 2-simplex projections: `(x2, p02, p12, alpha012)` — all compute judgmentally by `refl`! */
export declare const simplex2Vertex2: (t012: Term) => Term;
export declare const simplex2Edge02: (t012: Term) => Term;
export declare const simplex2Edge12: (t012: Term) => Term;
export declare const simplex2FillerAlpha012: (t012: Term) => Term;
/**
 * Judgmental 2-simplex dependent-Hom unpacking theorem (proved by `refl`!):
 * `simplex2FillerAlpha012(mkSimplex2(...)) ≡ alpha012` for any `C : StrictCat 0`!
 */
export declare const simplex2UnpackBetaTy: Term;
export declare const simplex2UnpackBetaProof: Term;
/**
 * **4-Face Tetrahedron Extraction (`tetrahedronFacesTheorem`, Chapter 29 §29.4)**:
 * Given any 3-simplex `Θ : Obj(Hom_{S_2(C, x0, e01)}(t012, t013))`, extracts BOTH
 * missing triangular faces:
 *   - Face `023` (`t023 : Obj(S_2(C, x0, e02))`) via outer `PathOut` projection `π_1[Θ] = fstG(Θ)`,
 *   - Face `123` (`t123 : Obj(S_2(C, x1, e12))`) via inner `Hom`-of-`Sigma` base projection `fstG(sndG(Θ))`!
 */
export declare function tetrahedronFace023(level: number, C: CatTerm, x0: Term, e01: Term, t012: Term, t013: Term, theta: Term): Term;
export declare function tetrahedronFace123(level: number, C: CatTerm, x1: Term, t012: Term, t013: Term, theta: Term): Term;
export declare const tetrahedronAllFourFacesTy: Term;
export declare const tetrahedronAllFourFacesProof: Term;
/**
 * **Variable-Dimension Recursive Dependent Simplex Tower** `iteratedPathOutPointedFn`:
 * Pointed category `PointedCat := Σ (C : StrictCat 0), Obj C` (`: Grpd 1`).
 * Iterates `(C, x) |-> (PathOut(C, x), reflOut(C, x))` for arbitrary `k : Nat`!
 */
export declare const pointedStrictCatG: Term;
export declare const iteratedPathOutPointedFn: Term;
/**
 * Composable chain `SimplexNerve(C, n) : Grpd 0` of `n` vertices (`x_0 -> ... -> x_{n-1}`) in `C`:
 *   - `n = 0`: `Unit`
 *   - `n = succ m`: `Σ (xLast : Obj C), ChainInto(C, m, xLast)`
 * where `ChainInto(C, 0, x0) = Unit`,
 *       `ChainInto(C, succ m', xLast) = Σ (xPrev : Obj C), ChainInto(C, m', xPrev) × Hom_C(xPrev, xLast)`.
 */
export declare function chainIntoFn(C: CatTerm): Term;
export declare function simplexNerveLevelFn(C: CatTerm): Term;
/**
 * Full structural face restriction on `SimplexNerve(C, n)` along ANY `f : SimplexFaceCode(p, n)`!
 *   - Skipping an interior vertex `x_k` composes `acc ∘ arr : x_{k-1} -> z` in `C`!
 *   - Keeping `x_k` emits `x_k` with `acc` and resets the accumulator to `arr : x_{k-1} -> x_k`!
 */
export declare function nerveRestrictFn(C: CatTerm): Term;
/** Construct a 2-simplex `(x0 -p01-> x1 -p12-> x2) : SimplexNerve(C, 3)`. */
export declare function mkNerveTriangle(C: CatTerm, x0: Term, x1: Term, x2: Term, p01: Term, p12: Term): Term;
/** Construct a 1-simplex `(x0 -p01-> x1) : SimplexNerve(C, 2)`. */
export declare function mkNerveEdge(C: CatTerm, x0: Term, x1: Term, p01: Term): Term;
/**
 * **Judgmental Inner-Face Composition Theorem (`nerveInnerFaceComposesProof`, proved by `refl`!)**:
 * Restricting a 2-simplex `(x0 -p01-> x1 -p12-> x2)` in ANY `C : StrictCat 0` along the
 * inner coface `δ_1 = keep(skip(keep(nil)))` (skipping middle vertex `x1`) evaluates
 * **judgmentally** to the composite edge `(x0 -(p12 ∘ p01)-> x2)`!
 */
export declare const nerveInnerFaceComposesTy: Term;
export declare const nerveInnerFaceComposesProof: Term;
export declare function ensureSimplicialGlobals(globals?: GlobalEnv): GlobalEnv;
export declare function installSimplicialPathOut(env: ElabEnv): ElabEnv;
/** Coface `d_0 : 1 -> WalkingArrow` (omits `0`, hits `1`) & `d_1 : 1 -> WalkingArrow` (omits `1`, hits `0`). */
export declare const intervalCofaceD0Fun: Term;
export declare const intervalCofaceD1Fun: Term;
/** Codegeneracy `s_0 : WalkingArrow -> 1` collapsing `0 -> 1` onto `*`. */
export declare const intervalCodegS0Fun: Term;
/**
 * **Cosimplicial Triangle Identities (`NF-4S`, `0` axioms, proved by judgmental `refl`!)**:
 *   `(s_0 ∘ d_0 = id_1) × (s_0 ∘ d_1 = id_1)` in `Functor(1, 1)`!
 */
export declare const intervalCodegCofaceTrianglesTy: Term;
export declare const intervalCodegCofaceTrianglesProof: Term;
