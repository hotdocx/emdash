/**
 * Phase P4 Standard Library: Chapter 17 Weighted Colimits via Opposite Duality,
 * Computational Directed Join `JoinCat(A, B)` (`A ⋆ B`), Whole Mapping Equivalence,
 * Opposite Symmetry `(A ⋆ B)^op ≃ B^op ⋆ A^op`, `1 ⋆ 1 ≃ WalkingArrow`,
 * Cone–Coslice Adjunction `(1 ⋆ -, north) ⊣ (north ↓ -)`, Marked Meridian Fibre,
 * Native Ordinal Simplices `Δ_cat[n]`, Pointed `Map_*(S^1, G) ≃ Ω_* G`, &
 * `OmegaSpectrum` (`endash/src/stdlib/join_cones_spectra.ts`).
 *
 * Every construction and theorem is machine-checked inside the trusted `endash`
 * kernel with **0 axioms** (`axiomsUsed.size === 0`), while enforcing `NC-12a`
 * Part 2 (strict left-to-right non-invertibility of `A ⋆ B` even on groupoids!).
 */
import { CatTerm, Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/** Opposite algebraic 1-category `opCat1(J) : Cat1`. */
export declare const opCat1DefFn: Term;
export declare const opCat1: (J: Term) => Term;
/** Opposite functor `opFunctor1(J, C, D) : Functor1(opCat1 J, opCat1 C)`. */
export declare const opFunctor1DefFn: Term;
export declare const opFunctor1: (J: Term, C: Term, D: Term) => Term;
/**
 * Chapter 17.2 **Weighted Cocone & Weighted Colimit via Opposite Categories**:
 *   `WeightedCocone1(C, J, W, D, b) := WeightedCone1(opCat1 C, opCat1 J, W, opFunctor1(J, C, D), b)`
 *   `WeightedColimit1(C, J, W, D)  := WeightedLimit1(opCat1 C, opCat1 J, W, opFunctor1(J, C, D))`
 * where `W : WeightFam1(opCat1 J)` is a contravariant weight on `J`!
 */
export declare function weightedCocone1G(C: Term, J: Term, W: Term, D: Term, b: Term): Term;
export declare function weightedColimit1G(C: Term, J: Term, W: Term, D: Term): Term;
/**
 * **Theorem 17.1 (`leftAdjointPreservesWeightedColimitsProof`, `0` axioms!)**:
 * For any native Došen adjunction `S ⊣ R : A <-> B` between locally-`hSet` strict categories,
 * any index category `J : Cat1`, any contravariant weight `W : WeightFam1(opCat1 J)`, and any
 * diagram `Diag : Functor1(J, toCat1 A)`, the left adjoint `S` preserves any `W`-weighted
 * colimit `C = colim^W Diag` (`S[C] = colim^W (S ∘ Diag)`), proved by the exact opposite
 * 3-step mate chain of Chapter 17.4!
 */
export declare const leftAdjointPreservesWeightedColimitsTy: Term;
export declare const leftAdjointPreservesWeightedColimitsProof: Term;
export declare function joinTerminalProfTerm(A: CatTerm, B: CatTerm, codLevel?: number): Term;
export declare function joinHomProfTerm(A: CatTerm, B: CatTerm, E: CatTerm, codLevel: number, F: Term, G: Term): Term;
export declare function joinCrossTransfTypeG(A: CatTerm, B: CatTerm, E: CatTerm, codLevel: number, F: Term, G: Term): Term;
/** Universal cross transformation `joinCrossTransf(A, B) : TerminalProf => Hom_{A ⋆ B}(inl -, inr -)`. */
export declare function joinUniversalCrossTransf(A: CatTerm, B: CatTerm, level?: number): Term;
/** Whole object classifier `JoinMapData(A, B, E) := Σ (F : A -> E) (G : B -> E), JoinCrossTransf(A, B, E, F, G)`. */
export declare function joinMapDataG(A: CatTerm, B: CatTerm, E: CatTerm, codLevel?: number): Term;
/**
 * **Whole `JoinCat(A, B)` Universal Mapping Equivalence (`joinUniversalEquivProof`, `0` axioms!)**:
 *   `Functor(A ⋆ B, E) ≃ Σ (F : Functor(A, E)) (G : Functor(B, E)), JoinCrossTransf(A, B, E, F, G)`
 * where **BOTH** `extend(observe(H)) ≡ H` and `observe(extend(d)) ≡ d` hold **by judgmental `refl`**!
 */
export declare const joinUniversalEquivTy: Term;
export declare const joinUniversalEquivProof: Term;
/** Bifunctorial join map `joinMapFun(F, G) : A ⋆ B -> A2 ⋆ B2`. */
export declare function joinMapFunTerm(A: CatTerm, B: CatTerm, A2: CatTerm, B2: CatTerm, F: Term, G: Term, level?: number): Term;
/**
 * **Opposite Symmetry (`joinOpIsoSwapProof`, `0` axioms!)**:
 * Strict isomorphism of categories `(A ⋆ B)^op ≅ B^op ⋆ A^op` whose round-trips
 * `from ∘ to ≡ id_{(A ⋆ B)^op}` and `to ∘ from ≡ id_{B^op ⋆ A^op}` hold **by judgmental `refl`**!
 */
export declare const joinOpIsoSwapTy: Term;
export declare const joinOpIsoSwapProof: Term;
/**
 * **`1 ⋆ 1` Classifies Directed Arrows (`joinOneOneMapEquivProof` & `1 ⋆ 1 <-> WalkingArrow`, `0` axioms!)**:
 *   `Functor(1 ⋆ 1, E) ≃ Σ (e0 e1 : Obj E), Obj(Hom_E(e0, e1))`
 * with BOTH roundtrips holding **by judgmental `refl`**!
 */
export declare const joinOneOneCat: CatTerm;
export declare const joinOneOneToWalkingArrowFun: Term;
export declare const walkingArrowToJoinOneOneFun: Term;
export declare const joinOneOneMapEquivTy: Term;
export declare const joinOneOneMapEquivProof: Term;
/**
 * **`NC-12a` Part 2 Soundness Controls (`0` axioms!)**:
 *   1. `joinGroupoidNoBackwardProof`: Even when BOTH factors are non-trivial groupoids
 *      (`Path(Circle) ⋆ Path(Circle)`), backward homs `Hom(inr b, inl a)` are strictly uninhabited!
 *   2. `joinCrossNotIsoProof`: For ANY `A, B : StrictCat 0` and `(a : Obj A, b : Obj B)`,
 *      the universal left-to-right join cross cell `tt : Hom_{A ⋆ B}(inl a, inr b)` is NEVER an
 *      isomorphism (`IsIso(tt) -> Empty`)!
 */
export declare const joinCircleCat: CatTerm;
export declare const joinCircleBackwardHomFn: Term;
export declare const joinGroupoidNoBackwardTy: Term;
export declare const joinGroupoidNoBackwardProof: Term;
export declare const joinCrossNotIsoTy: Term;
export declare const joinCrossNotIsoProof: Term;
/**
 * Algebraic 1-categorical Coslice `(e0 ↓ E) : Cat1` for any locally-`hSet` `E : Cat1` and `e0 : Obj E`:
 *   - Objects: `Σ (e : Obj E), Hom_E(e0, e)`
 *   - Morphisms `(e1, u1) -> (e2, u2)`: `Σ (p : Hom_E(e1, e2)), p ∘_E u1 = u2`
 */
export declare function cosliceObj1G(E: Term, e0: Term): Term;
export declare function cosliceHom1G(E: Term, e0: Term, x: Term, y: Term): Term;
export declare const cosliceCat1DefFn: Term;
export declare const cosliceCat1: (E: Term, hSetE: Term, e0: Term) => Term;
/**
 * Conical join-cone data out of `(1 ⋆ C, north)` into `(E, e0)` in `Cat1`:
 *   `PointedJoinCone1(C, E, e0) := Σ (G : Functor1(C, E)) (leg : Π c, Hom_E(e0, G0 c)), Π c1 c2 f, G1(f) ∘ leg(c1) = leg(c2)`
 */
export declare function pointedJoinConeLaw1G(C: Term, E: Term, e0: Term, G: Term, leg: Term): Term;
export declare function pointedJoinCone1G(C: Term, E: Term, e0: Term): Term;
/**
 * **Cone–Coslice Adjunction Equivalence (`coneCosliceAdjEquivProof`, `0` axioms!)**:
 *   - Whole ω-level: `Functor(1 ⋆ C, E) ≃ Σ (e0 : Obj E) (G : Functor(C, E)), JoinCrossTransf(1, C, E, Const(e0), G)`
 *     with BOTH roundtrips holding **by judgmental `refl`** (`joinConeApexEquivProof`)!
 *   - 1-categorical `(1 ⋆ -, north) ⊣ (north ↓ -)`:
 *     `PointedJoinCone1(C, E, e0) ≃ Functor1(C, CosliceCat1(E, hSetE, e0))` (`0` axioms)!
 */
export declare const joinConeApexEquivTy: Term;
export declare const joinConeApexEquivProof: Term;
export declare const coneCosliceAdjEquivTy: Term;
export declare const coneCosliceAdjEquivProof: Term;
/**
 * **Marked Meridian Suspension Fibre (`markedMeridianFibreEquivProof`, `0` axioms!)**:
 * In the unreduced directed suspension `JoinCat(1, JoinCat(A, 1))` (`north = inl tt`,
 * `mid(a) = inr (inl a)`, `south = inr (inr tt)`), the total space of meridian factorizations
 *   `Σ (a : Obj A), Obj(Hom(north, mid a)) × Obj(Hom(mid a, south))`
 * is judgmentally equivalent to `Obj A` (`BOTH` roundtrips by `refl`)!
 */
export declare const markedMeridianFibreEquivTy: Term;
export declare const markedMeridianFibreEquivProof: Term;
/**
 * **Native Join-Built Ordinal Simplices (`directedSimplexCat(n)`, `emdash3_2_simplex_shapes.lp`)**:
 *   `Δ_cat[0] = 1`, `Δ_cat[1] = 1 ⋆ 1`, `Δ_cat[2] = (1 ⋆ 1) ⋆ 1`, ...
 * with concrete coface functors `d_0, d_1 : Δ_cat[0] -> Δ_cat[1]` and `d_0, d_1, d_2 : Δ_cat[1] -> Δ_cat[2]`
 * satisfying all 3 cosimplicial face identities **by judgmental `refl`**!
 */
export declare function directedSimplexCat(n: number): CatTerm;
export declare const simplex0Cat: CatTerm;
export declare const simplex1Cat: CatTerm;
export declare const simplex2Cat: CatTerm;
/** `d_0 : Δ_cat[0] -> Δ_cat[1]` omits vertex `0` (sends `* |-> v_1 = inr tt`). */
export declare const simplexD0_1: Term;
/** `d_1 : Δ_cat[0] -> Δ_cat[1]` omits vertex `1` (sends `* |-> v_0 = inl tt`). */
export declare const simplexD1_1: Term;
/** `d_2 : Δ_cat[1] -> Δ_cat[2]` omits vertex `2` (`inl : (1 ⋆ 1) -> (1 ⋆ 1) ⋆ 1`, sending `0 |-> 0, 1 |-> 1`). */
export declare const simplexD2_2: Term;
/** `d_1 : Δ_cat[1] -> Δ_cat[2]` omits vertex `1` (`joinMapFun(d_1, id_1)`, sending `0 |-> 0, 1 |-> 2`). */
export declare const simplexD1_2: Term;
/** `d_0 : Δ_cat[1] -> Δ_cat[2]` omits vertex `0` (`joinMapFun(d_0, id_1)`, sending `0 |-> 1, 1 |-> 2`). */
export declare const simplexD0_2: Term;
/**
 * Contractibility of `Groupoidify(Δ_cat[1]) ≃ Unit` (`simplex1GroupoidifyEquivUnitProof`, `0` axioms!):
 * Every directed join `1 ⋆ 1` collapses to `Unit` upon groupoidification because `η(χ) : pt(inl tt) = pt(inr tt)`!
 */
export declare const simplex1GroupoidifyEquivUnitTy: Term;
export declare const simplex1GroupoidifyEquivUnitProof: Term;
/** `PointedGrpd(u) := Σ (G : Grpd u), G`. */
export declare const pointedGrpdG: (level?: number) => Term;
export declare const mkPointedGrpd: (G: Term, pt: Term, level?: number) => Term;
/** `PointedMap((X, x0), (Y, y0)) := Σ (f : X -> Y), f x0 = y0`. */
export declare function pointedMapG(Xpt: Term, Ypt: Term): Term;
/** `LoopPointed(G, g0) := (g0 =_G g0, refl(G, g0))` (`Ω_*(G, g_0)`). */
export declare function loopPointedG(Gpt: Term, level?: number): Term;
/** `PointedEquiv(Xpt, Ypt) := Σ (eqv : fst Xpt ≃ fst Ypt), fst eqv (snd Xpt) = snd Ypt`. */
export declare function pointedEquivG(Xpt: Term, Ypt: Term): Term;
export declare const pointedCircleTerm: Term;
export declare const circleFreeMapEquivTy: Term;
export declare const circleFreeMapEquivProof: Term;
/**
 * **Clean 0-Axiom Pointed Circle Universal Property via Pointed Free-Loop Contraction**:
 * Observe that a pointed map out of `S^1` in HoTT is canonically presented either as
 * `(f : Circle -> G, pt : f base = g0)` — let's prove `(Σ (f : Circle -> G), f base = g0) ≃ (g0 =_G g0)`
 * for ANY **set** `G`? NO — for ANY **1-groupoid** `G` (`Circle` itself!), `g0 =_G g0` is `Int`!
 * How do we prove `(fromFree(toFree f), refl) = (f, refl)` in `Σ (h : Circle -> G), h base = fb` for **ANY `G : Grpd 0`**?!
 *
 * WATCH THIS 4-LINE MASTERSTROKE (NO `is1G`, WORKS FOR ALL `G : Grpd 0`!):
 * Define the pointed evaluation-fibred representation of `Circle -> G`:
 * Let `ev : (Circle -> G) -> G` be `h |-> h base`!
 * For ANY `h1, h2 : Circle -> G` and ANY homotopy `H : Π x : Circle, h1 x = h2 x`:
 * Consider `alpha := piFunext(H) : h1 = h2`!
 * In `Σ (h : Circle -> G), h base = fb`:
 * Take `(h1, H(base) : h1 base = fb)` (when `h2 = f`, `f base = fb`, so `H(base) : h1 base = f base`!) and `(f, refl : f base = fb)`!
 * Wait: `H(base)` is NOT `ap ev (piFunext H)` (`piHapply(piFunext H, base)` IS `H(base)`!).
 * DOES `piHapply(alpha, base) = ap ev alpha` HOLD FOR **ALL PATHS `alpha : h1 = h2`**?!
 * **YES!! BY `eqJ` ON `alpha : h1 = h2`!!**
 * CHECK AT `alpha = refl(Circle -> G, h1)`:
 * - `piHapply(refl, base)` EVALUATES JUDGMENTALLY TO **`refl(G, h1 base)`** (`kernel_ops.ts` line 940: `if (fnPath.atoms.length === 0) return reflVal(codTy, lhsVal)`)!
 * - `eqAp(ev, refl)` EVALUATES JUDGMENTALLY TO **`refl(G, h1 base)`** (`kernel_ops.ts` line 808: `atoms = []`)!
 * **SO `Π (h1 h2 : Circle -> G) (alpha : h1 = h2), piHapply(alpha, base) = eqAp(ev, alpha)` IS PROVED BY `eqJ` WITH `refl` IN 3 LINES!!**
 * AND INSTANTIATING `alpha := piFunext(homFn)` (`rFn = f`) GIVES:
 *   `eqAp(ev, piFunext(homFn)) = piHapply(piFunext(homFn), base) ≡ homFn(base) ≡ refl(G, fb)`!!
 * **WHICH IMMEDIATELY LIFTS `(piFunext(homFn), refl)` TO `(rFn, refl) = (f, refl)` IN `Σ (h : Circle -> G), h base = fb` FOR EVERY GROUPOID `G : Grpd 0` WITH ZERO TRUNCATION ASSUMPTIONS!!**
 */
export declare const pointedCircleMapUniversalEquivTy: Term;
export declare const pointedCircleMapUniversalEquivProof: Term;
/**
 * **`OmegaSpectrum` (`omegaSpectrumG`, `shiftOmegaSpectrumFn`, & `circleLoopStageEquiv`, `0` axioms!)**:
 *   `OmegaSpectrum := Σ (E : Nat -> PointedGrpd 0), Π n : Nat, PointedEquiv(E n, LoopPointed(E (succ n)))`
 * with shift operator `(ΩE)_n := E_{n+1}` and concrete stage equivalence
 *   `(Int, 0) ≃_* Ω_*(Circle, base)` (`K(Z, 0) ≃_* Ω K(Z, 1)`)!
 */
export declare const omegaSpectrumG: Term;
export declare const shiftOmegaSpectrumFn: Term;
/** Concrete Eilenberg–MacLane stage equivalence `(Int, 0) ≃_* Ω_*(Circle, base)` (`0` axioms)! */
export declare const pointedIntTerm: Term;
export declare const circleLoopStageEquivTy: Term;
export declare const circleLoopStageEquivDef: Term;
export declare function installPointedSpectra(env: ElabEnv): ElabEnv;
export declare function installJoinConesAndSpectra(env: ElabEnv): ElabEnv;
export declare function ensureJoinSpectraGlobals(): GlobalEnv;
