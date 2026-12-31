/**
 * Phase G3 Standard Library: Constructive Ends & Cowedges, Weighted Cones &
 * Limits (`WeightedCone1 ≃ ∫_j (W j -> Hom_C(b, D j))`), Cotensors / Powers,
 * Sieve Matching Objects (`Match_P(U, R)`), and Right Adjoints Preserve All
 * Weighted Limits (RAPL) (`endash/src/stdlib/weighted_limits.ts`).
 *
 * Replaces upstream `emdash2`'s opaque `Prof_imply_cov` / `Prof_tensor` primitives
 * (`emdash2/examples/profunctor_weighted_limits.lp`) with 100% transparent,
 * kernel-checked constructions (`0 LOC` TCB delta, `0` axioms).
 */
import { CatTerm, Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/** `IsPropGrpd(P)` := `Π (p q : P), p =_P q`. */
export declare function isPropGrpdG(P: Term): Term;
/** In any `hSet` `A`, every identity type `x =_A y` is `IsPropGrpd`. */
export declare function eqInSetIsProp(A: Term, hSetA: Term, x: Term, y: Term): Term;
/** Dependent products of `IsPropGrpd` families are `IsPropGrpd` (via `piFunext`). */
export declare function piOfPropIsProp(name: string, dom: Term, cod: (x: Term) => Term, hPropCod: (x: Term) => Term): Term;
/**
 * Lift first-projection equality `eqFst : fst(s1) =_A fst(s2)` to total Sigma equality
 * `s1 =_{Σ x:A, P(x)} s2` whenever `P(x)` is `IsPropGrpd` (relies on judgmental Sigma η!).
 */
export declare function sigmaSubtypeEq(name: string, A: Term, P: (x: Term) => Term, hPropP: (x: Term) => Term, s1: Term, s2: Term, eqFst: Term): Term;
/** `IsSetCat1(C)` := `Π (x y : Obj C), IsSetGrpd(Hom_C(x, y))`. */
export declare function isSetCat1G(C: Term): Term;
export declare const compTypeEquivDefFn: Term;
export declare function compTypeEquiv(A: Term, B: Term, C: Term, e1: Term, e2: Term): Term;
/**
 * `DinaturalBifam1(J)` over `J : Cat1`:
 *   - `H0 : Obj_J -> Obj_J -> Grpd 0` (contravariant in 1st arg, covariant in 2nd arg)
 *   - `mapCov : Π (x y1 y2 : Obj_J), Hom_J(y1, y2) -> H0 x y1 -> H0 x y2`
 *   - `mapCon : Π (x1 x2 y : Obj_J), Hom_J(x1, x2) -> H0 x2 y -> H0 x1 y`
 */
export declare function dinaturalBifam1G(J: Term): Term;
export declare const bifamH0: (H: Term, x: Term, y: Term) => Term;
export declare const bifamCov: (H: Term, x: Term, y1: Term, y2: Term, u: Term, z: Term) => Term;
export declare const bifamCon: (H: Term, x1: Term, x2: Term, y: Term, u: Term, z: Term) => Term;
/**
 * **Constructive End** `end1G(J, H)` := `∫_{j : J} H(j, j)`:
 *   `Σ (w : Π j, H0(j, j)), Π j j' (u : Hom_J(j, j')), mapCov(j, j, j', u, w j) = mapCon(j, j', j', u, w j')`
 */
export declare function endDinatLawG(J: Term, H: Term, w: Term): Term;
export declare function end1G(J: Term, H: Term): Term;
export declare const endWedgeAt: (e: Term, j: Term) => Term;
/**
 * **Dual Coend Cowedge Classifier** `cowedgeInto1G(J, H, T)` := `Cowedge_J(H, T)`:
 * Classifies maps out of the coend `∫^{j : J} H(j, j) -> T`!
 */
export declare function cowedgeLawG(J: Term, H: Term, T: Term, kappa: Term): Term;
export declare function cowedgeInto1G(J: Term, H: Term, T: Term): Term;
/** Hom-residual bifamily `(x, y) |-> (H0(y, x) -> T)` turning a cowedge into an end! */
export declare function homResidualBifam1(J: Term, H: Term, T: Term): Term;
/**
 * **Theorem (`cowedgeAsHomEndEquivProof`, `0` axioms!)**:
 * For any `J : Cat1`, `H : DinaturalBifam1(J)`, and `hSet` `T : Grpd 0`,
 *   `Cowedge_J(H, T) ≃ ∫_{j : J} (H(j, j) -> T)`!
 */
export declare const cowedgeAsHomEndEquivTy: Term;
export declare const cowedgeAsHomEndEquivProof: Term;
/** Covariant weight family `WeightFam1(J)` := `(W0 : Obj_J -> Grpd 0, W1 : Π j j', Hom_J(j, j') -> W0 j -> W0 j')`. */
export declare function weightFam1G(J: Term): Term;
export declare const weight0: (W: Term, j: Term) => Term;
export declare const weight1: (W: Term, j: Term, jp: Term, u: Term, w: Term) => Term;
/** Conical weight `terminalWeight1(J)` (`W0(j) = Unit`, recovering ordinary conical cones/limits!). */
export declare function terminalWeight1(J: Term): Term;
/** Fix `terminalWeight1` binder type cleanly for arbitrary `ObjJ`! */
export declare function conicalWeight1(J: Term): Term;
export declare function weightedConeLawInlineG(C: Term, J: Term, W: Term, D: Term, b: Term, alpha: Term): Term;
export declare const weightedConeLawDefFn: Term;
export declare function weightedConeLawG(C: Term, J: Term, W: Term, D: Term, b: Term, alpha: Term): Term;
/**
 * **$W$-Weighted Cone** `weightedCone1G(C, J, W, D, b)` := `Nat_J(W, Hom_C(b, D-))`!
 */
export declare const weightedCone1DefFn: Term;
export declare function weightedCone1G(C: Term, J: Term, W: Term, D: Term, b: Term): Term;
/** Proof that `weightedConeLawG(C, J, W, D, b, alpha)` is `IsPropGrpd` whenever `C` is `IsSetCat1`. */
export declare const weightedConeLawIsPropDefFn: Term;
export declare function weightedConeLawIsProp(C: Term, hSetC: Term, J: Term, W: Term, D: Term, b: Term, alpha: Term): Term;
/**
 * **$W$-Weighted Limit** `weightedLimit1G(C, J, W, D)`:
 *   `Σ (L : Obj_C), Π (b : Obj_C), TypeEquiv(Hom_C(b, L), WeightedCone1(C, J, W, D, b))`
 */
export declare const weightedLimit1DefFn: Term;
export declare function weightedLimit1G(C: Term, J: Term, W: Term, D: Term): Term;
/** Dual **$W$-Weighted Cocone** (`weightedCocone1G`) & **$W$-Weighted Colimit** (`weightedColimit1G`). */
export declare function weightedCoconeLawG(C: Term, J: Term, W: Term, D: Term, c: Term, beta: Term): Term;
/**
 * **Cotensor / Power Universal Equivalence in `Grpd 0` (`grpdCotensorUnivEquivProof`, `0` axioms!)**:
 * For all `X, B, Y : Grpd 0`, `Hom(B, X ⋔ Y) = (B -> (X -> Y)) ≃ (X -> (B -> Y))`
 * with judgmental `refl` round-trips!
 */
export declare const grpdCotensorUnivEquivTy: Term;
export declare const grpdCotensorUnivEquivProof: Term;
/**
 * **Sieve Matching Object** `sieveMatchingObjG(K, P0, Prestr, U, R0, Rclosed)` (Ch. 18 & 20):
 * Coherent families of sections `(m_{V, f}(r) : P0(V))_{f : V -> U, r : R0(V, f)}` natural under
 * restriction along `g : W -> V` — i.e. the weighted cone `Nat_{Op(K)}(R, P)`!
 */
export declare function sieveMatchingObjG(K: CatTerm, P0: Term, Prestr: Term, U: Term, R0: Term, Rclosed: Term): Term;
/** Postcompose an algebraic diagram `Diag : Functor1(J, toCat1(B))` with a native strict functor `G : Functor(B, A)`. */
export declare const postcompDiagramStrictDefFn: Term;
export declare function postcompDiagramStrict(A: CatTerm, B: CatTerm, G: Term, J: Term, Diag: Term): Term;
/**
 * **RAPL Theorem (`rightAdjointPreservesWeightedLimitsProof`, `0` axioms!)**:
 * For any native Došen adjunction `F ⊣ G : A <-> B` between locally-`hSet` strict categories,
 * any index category `J : Cat1`, any weight `W : WeightFam1(J)`, and any diagram
 * `Diag : Functor1(J, toCat1(B))`, `G` maps any `W`-weighted limit `L = lim^W Diag` to a
 * canonical `W`-weighted limit `G[L] = lim^W (G ∘ Diag)`!
 */
export declare const rightAdjointPreservesWeightedLimitsTy: Term;
export declare const rightAdjointPreservesWeightedLimitsProof: Term;
/** Empty index category `emptyCat1 : Cat1` (`Obj = Empty`, classifying terminal weighted limits!). */
export declare const emptyCat1: Term;
/** Empty diagram into any `C : Cat1`. */
export declare function emptyDiagram1(C: Term): Term;
/**
 * **Negative Control (`nonRightAdjointConst0FailsTerminalLimitProof`, `0` axioms!)**:
 * `Const_0 : TerminalCat -> WalkingArrow` maps the terminal weighted limit `tt` of `TerminalCat`
 * to `0 : Obj(WalkingArrow)`, which CANNOT represent the empty conical weighted limit in
 * `WalkingArrow` (`(Π b, TypeEquiv(Hom(b, 0), WeightedCone1(..., b))) -> Empty`)!
 */
export declare const nonRightAdjointConst0FailsTerminalLimitTy: Term;
export declare const nonRightAdjointConst0FailsTerminalLimitProof: Term;
export declare function ensureWeightedLimitsGlobals(globals?: GlobalEnv): GlobalEnv;
export declare function installWeightedLimits(env: ElabEnv): ElabEnv;
