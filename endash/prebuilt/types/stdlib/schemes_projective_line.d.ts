/**
 * Phase G5 Standard Library: Commutative Rings (`CommRing1`), Uniqueness of Units
 * (`isUnitElemIsPropProof`), Principal Zariski Invertibility Sieves (`D_U(f)`),
 * Chapter 24 Universal Polynomial (`PolyUniv`) & Localization (`LocUniv`) Algebras +
 * Universal Laurent Transition Equivalence, Concrete Laurent Series/Polynomials,
 * Projective Line Global Regular Functions (`O(P^1_R) ≃ R` vs `O(A^1_{F_2}) ≄ F_2`),
 * and `.en` Tactic `cas_cech_p1` (`endash/src/stdlib/schemes_projective_line.ts`).
 *
 * Strict Isolation & Soundness Discipline:
 *   - `0 LOC` added to the trusted kernel TCB.
 *   - `0` axioms (`axiomsUsed.size === 0` across every theorem!).
 */
import { CatTerm, Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
export declare function prodEq(A: Term, B: Term, p1: Term, p2: Term, eqFst: Term, eqSnd: Term): Term;
export declare function prodOfPropIsProp(P: Term, Q: Term, hPropP: Term, hPropQ: Term): Term;
/**
 * Constructive Hedberg Theorem for `Bool`: `boolIsSetProof : IsSetGrpd(Bool)` (`0` axioms!).
 */
export declare const boolIsSetTy: Term;
export declare const boolIsSetProof: Term;
/**
 * `CommRing1 : Grpd 1`:
 *   `Σ (C : Grpd 0),`
 *   `  Σ (ops : C × (C × ((C -> C -> C) × ((C -> C -> C) × (C -> C))))),`
 *   `    IsSetGrpd(C) × CommRingLaws(C, ops)`
 * For Zariski sieves & multiplicative inverse uniqueness, `CommRingLaws` packs:
 *   `mulAssoc : Π x y z, (x * y) * z = x * (y * z)`
 *   `mulComm  : Π x y, x * y = y * x`
 *   `mulOneL  : Π x, 1 * x = x`
 *   `addAssoc : Π x y z, (x + y) + z = x + (y + z)`
 *   `addZeroL : Π x, 0 + x = x`
 *   `addNegL  : Π x, (-x) + x = 0`
 *   `distribL : Π x y z, x * (y + z) = (x * y) + (x * z)`
 */
export declare function commRingOpsTy(C: Term): Term;
export declare const ringZeroOp: (ops: Term) => Term;
export declare const ringOneOp: (ops: Term) => Term;
export declare const ringAddOp: (ops: Term) => Term;
export declare const ringMulOp: (ops: Term) => Term;
export declare const ringNegOp: (ops: Term) => Term;
export declare function commRingLawsTy(C: Term, ops: Term): Term;
export declare const commRing1InlineG: Term;
export declare const commRing1G: () => Term;
export declare const commRingCarrier: (R: Term) => Term;
export declare const commRingOps: (R: Term) => Term;
export declare const commRingHSet: (R: Term) => Term;
export declare const commRingLaws: (R: Term) => Term;
export declare const commRingZero: (R: Term) => Term;
export declare const commRingOne: (R: Term) => Term;
export declare const commRingAdd: (R: Term, a: Term, b: Term) => Term;
export declare const commRingMul: (R: Term, a: Term, b: Term) => Term;
export declare const commRingMulAssoc: (R: Term) => Term;
export declare const commRingMulComm: (R: Term) => Term;
export declare const commRingMulOneL: (R: Term) => Term;
/** `IsUnitElem(R, f) := Σ (g : Carrier R), f * g = 1_R`. */
export declare function isUnitElemInlineG(R: Term, f: Term): Term;
export declare const isUnitElemDefFn: Term;
export declare function isUnitElemG(R: Term, f: Term): Term;
/**
 * **Uniqueness of Multiplicative Inverses (`isUnitElemIsPropProof`, `0` axioms!)**:
 * In any `R : CommRing1`, `IsUnitElem(R, f)` is `IsPropGrpd`, so invertibility sieves
 * `D_R(f)` are genuine `Sheaf.Sieve` subfunctors without propositional truncation!
 */
export declare const isUnitElemIsPropTy: Term;
export declare const isUnitElemIsPropProof: Term;
/** `RingHom1(R, S)` := `Σ (φ : C_R -> C_S), (φ(1_R) = 1_S) × (Π x y, φ(x * y) = φ(x) * φ(y)) × (Π x y, φ(x + y) = φ(x) + φ(y))`. */
export declare function ringHom1InlineG(R: Term, S: Term): Term;
export declare const ringHom1DefFn: Term;
export declare function ringHom1G(R: Term, S: Term): Term;
/** Ring homomorphisms preserve units (`ringHomPreservesUnitProof`, `0` axioms!): `IsUnitElem(R, f) -> IsUnitElem(S, φ(f))`. */
export declare const ringHomPreservesUnitTy: Term;
export declare const ringHomPreservesUnitProof: Term;
/**
 * **Principal Zariski Invertibility Sieve `D_U(f) : Sheaf.Sieve(K, U)` (`0` axioms!)**:
 * Over any affine-open site `(K : StrictCat 0)` equipped with coordinate rings `O : Obj K -> CommRing1`
 * and contravariant restriction ring homomorphisms `restrHom : Π U V, Hom_K(V, U) -> RingHom1(O U, O V)`
 * respecting composition (`restrHom(U, W, p ∘ q)(x) = restrHom(V, W, q)(restrHom(U, V, p)(x))`),
 * `D_U(f)_0(V, p) := IsUnitElem(O V, restrHom(U, V, p)(f))` is a verified `Sheaf.Sieve(K, U)`!
 */
export declare function affineSiteRingDataG(K: CatTerm): Term;
export declare const zariskiPrincipalSieveTy: Term;
export declare const zariskiPrincipalSieveFn: Term;
/**
 * Two-sided unit pair `(x, y, x*y = 1, y*x = 1)` in any ring `B : CommRing1`:
 * classified universally by the Laurent algebra `A[t, t^-1] = (A[t])[t^-1]`.
 */
export declare function twoSidedUnitPairG(B: Term): Term;
/** Involution `(t, t^-1) |-> (t^-1, t)` (`u = t^-1`) on `TwoSidedUnitPair(B)`. */
export declare function swapTwoSidedUnitPair(B: Term, pair: Term): Term;
/**
 * **Chapter 24 Universal Laurent Involution (`laurentUniversalSwapEquivProof`, `0` axioms!)**:
 * `swapTwoSidedUnitPair(B)` is a self-inverse `TypeEquiv(TwoSidedUnitPair(B), TwoSidedUnitPair(B))`
 * whose round-trip `swap(swap(p)) = p` holds **by judgmental `refl`** (thanks to `endash`'s
 * judgmental Sigma η-law!), inducing `TypeEquiv(Hom(Chart01, B), Hom(Chart10, B))` across any
 * universal Laurent representations `Hom(Chart01, B) ≃ TwoSidedUnitPair(B) ≃ Hom(Chart10, B)`!
 */
export declare const laurentUniversalSwapEquivTy: Term;
export declare const laurentUniversalSwapEquivProof: Term;
/**
 * Universal Polynomial (`PolyUniv`) & Localization (`LocUniv`) Representation Types (Ch. 22 & 24):
 *   - `PolyUniv(HomA, B, At)` := `TypeEquiv(HomA(At, B), Carrier(B))` (evaluating at generator `t`);
 *   - `LocUniv(R, f, HomR, B, Rf)` := `TypeEquiv(HomR(Rf, B), Σ (φ : HomR(R, B)), IsUnitElem(B, evalF(φ)))`.
 */
export declare function polyUnivAtTargetG(homAtB: Term, B: Term): Term;
export declare function locUnivAtTargetG(homRfB: Term, homRB: Term, B: Term, evalDenomFn: Term): Term;
/** Formal chart power series / polynomial `Nat -> R` (`0 |-> c_0`, `succ k |-> coeff_{k+1}`). */
export declare const chartSeriesG: (R: Term) => Term;
/**
 * Formal Laurent series `Int -> R` (`inl n |-> coeff of t^n`, `inr k |-> coeff of t^{-(k+1)}`).
 * Using `Int -> R` (`v-pi-grpd`) avoids nested Sigma η-duplication in symbolic NbE conversion!
 */
export declare const laurentFormalG: (R: Term) => Term;
/** Embed chart `U_0` (`R[t]`) into `R[t, t^-1]`: `inl n |-> p(n)`, `inr _ |-> 0_R`. */
export declare function embedChart0(R: Term, zeroR: Term, p: Term): Term;
/** Laurent coordinate transition `Φ_{ut} : u |-> t^-1`: `(Φ_{ut} L)(z) := L(-z)`. */
export declare function laurentTransition(R: Term, L: Term): Term;
/**
 * **Concrete Laurent Transition Equivalence (`laurentFormalEquivProof`, `0` axioms!)**:
 * `Φ_{ut}` is a self-inverse `TypeEquiv(LaurentFormal R, LaurentFormal R)` (`L(-(-z)) = L(z)`)!
 */
export declare const laurentFormalEquivTy: Term;
export declare const laurentFormalEquivProof: Term;
/** Pointwise Laurent addition preserves `Φ_{ut}` judgmentally by `refl` (`laurentTransitionAddHomProof`)! */
export declare function laurentFormalAdd(R: Term, addR: Term, L1: Term, L2: Term): Term;
export declare const laurentTransitionAddHomTy: Term;
export declare const laurentTransitionAddHomProof: Term;
/**
 * Concrete Normalized Laurent Polynomials over `F_2` (`F2Laurent := F2Poly × Nat`, representing
 * `p(t) * t^{-shift}` with leading `0`-coefficients stripped against positive `shift`!):
 * Proves `t * t^{-1} = 1` **judgmentally by `refl`**!
 */
export declare const f2LaurentCarrierG: Term;
export declare const f2LaurentOneTerm: Term;
export declare const f2LaurentTTerm: Term;
export declare const f2LaurentTInvTerm: Term;
export declare const f2LaurentNormFn: Term;
export declare const f2LaurentMulFn: Term;
/** `f2LaurentMul(t, t^-1) = 1` holds **judgmentally by `refl`**! */
export declare const f2LaurentTInvUnitTy: Term;
export declare const f2LaurentTInvUnitProof: Term;
/**
 * Pointwise Laurent equality on `U_0 cap U_1`:
 *   `LaurentPointwiseEq(R, L1, L2) := Π (z : Int), L1(z) =_R L2(z)`!
 */
export declare function laurentPointwiseEqG(R: Term, L1: Term, L2: Term): Term;
/**
 * **Global Regular Functions on the Projective Line `P^1_R`** (`p1GlobalSectionsG(R, zeroR)`):
 * Pairs of chart regular series `(p_0 in O(U_0), p_1 in O(U_1))` agreeing on `U_0 cap U_1`
 * under `u = t^-1` (`embedChart0(p_0)(z) = Φ_{ut}(embedChart0(p_1))(z)` for all `z : Int`)!
 */
export declare function p1GlobalSectionsInlineG(R: Term, zeroR: Term): Term;
export declare const p1GlobalSectionsDefFn: Term;
export declare function p1GlobalSectionsG(R: Term, zeroR: Term): Term;
/**
 * **Theorem (`p1GlobalSectionsEquivBaseProof`, `0` axioms!)**:
 * For EVERY h-set `(R : Grpd 0, zeroR : R, isSetR : IsSetGrpd R)`, global regular functions
 * on the projective line satisfy:
 *   `Γ(P^1_R, O_{P^1_R}) ≃ R`!
 * (Every global regular function on `P^1_R` is constant: all positive powers of `t` on `U_0`
 * and all positive powers of `u = t^-1` on `U_1` must vanish on the Laurent overlap!)
 */
export declare const p1GlobalSectionsEquivBaseTy: Term;
export declare const p1GlobalSectionsEquivBaseProof: Term;
/**
 * **Theorem (`affineLineF2NotEquivBaseProof`, `0` axioms!)**:
 * `TypeEquiv(F2Poly, Bool) -> Empty` (`O(A^1_{F_2}) = F_2[t] ≄ F_2`), proved constructively
 * by pigeonhole on `{0 = [], 1 = [true], t = [false, true]}`!
 */
export declare const affineLineF2NotEquivBaseTy: Term;
export declare const affineLineF2NotEquivBaseProof: Term;
/**
 * **Corollary (`p1NotAffineLineF2Proof`, `0` axioms!)**:
 * `TypeEquiv(P1GlobalSections(Bool, false), F2Poly) -> Empty` — global regular functions
 * separate the projective line `P^1_{F_2}` (`Γ ≃ F_2`) from the affine line `A^1_{F_2}` (`Γ = F_2[t]`)!
 */
export declare const p1NotAffineLineF2Ty: Term;
export declare const p1NotAffineLineF2Proof: Term;
export declare function ensureGeometryGlobals(globals?: GlobalEnv): GlobalEnv;
export declare function installSchemesAndProjectiveLine(env: ElabEnv): ElabEnv;
/**
 * Attach the `.en` `cas_cech_p1` tactic handler to an `ElabEnv`
 * (used both during fresh elaboration and when hydrating `Algebra.Geometry`
 * and downstream modules from a verified Core snapshot).
 */
export declare function installGeometryTacticsOnly(env: ElabEnv): ElabEnv;
