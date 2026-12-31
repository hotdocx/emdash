/**
 * Phase S1 Standard Library (`HoTT.Spectra` — Benchmark B1 & `NC-13a`):
 *   1. HoTT `Pushout(A, B, C, f, g)` Universal Mapping Equivalence (`0` axioms),
 *   2. Unreduced/Reduced Suspension `Susp(X)`, `Circle ≃ Susp(Bool)`, Pointed Suspension–Loop
 *      Adjunction `Map_*(Σ_* X_*, Y_*) ≃ Map_*(X_*, Ω_* Y_*)`, Cofiber Sequences & Puppe Map,
 *   3. Disjoint Basepoints `T_+ := (T + 1, inr tt)` & `(T_+ ->_* Y_*) ≃ (T -> Y)`,
 *   4. `Trunc0(X)` (`||X||_0` / `π_0`) Universal Property, `Trunc0(Circle) ≃ Unit`,
 *      `π_1(S^1) := Trunc0(base = base) ≃ Int`,
 *   5. `Prespectrum`, `OmegaSpectrum` (`Sp`), Shifts `Σ^n E`, Mapping Spectrum
 *      `map_Sp(Σ^∞ T_+, E) : OmegaSpectrum`, Homotopy Classes `[Σ^∞ T_+, Σ^n E]_Sp`,
 *      Master Cohomology Equivalence
 *        `E^n(T) := [Σ^∞ T_+, Σ^n E]_Sp ≃ π_{-n} map_Sp(Σ^∞ T_+, E) ≃ Trunc0(T -> E_n)`,
 *      and Concrete Eilenberg–MacLane Computations `H^0(1; Z) ≃ Z`, `H^0(S^0; Z) ≃ Z × Z`,
 *      `H^0(S^1; Z) ≃ Z`, `H^1(1; Z) ≃ 1`, `H^1(S^0; Z) ≃ 1`, `H^1(S^1; Z) ≃ Z`,
 *      `H^2(S^1; Z) ≃ 1` (`0` axioms!),
 *   6. Mandatory Soundness Controls `NC-13a`:
 *      - `eqAp` composition fusion preserved on `pushout-glue`,
 *      - `¬IsSetGrpd(Susp Bool)`,
 *      - `¬IsGroupoidGrpd(Susp Circle)` & `¬IsSetGrpd(Susp Circle)` (2-sphere has nontrivial `π_2`!),
 *      - Pointed vs. unpointed basepoint separation `H^0(1; Z) ≃ Z ≄ H^0(∅; Z) ≃ 1`.
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
export declare const symTypeEquiv: (A: Term, B: Term, eqv: Term) => Term;
/**
 * Universe-polymorphic homotopy-transport lemma (`__coeHomotopyEqU`):
 * For `A : Grpd uA`, `B : Grpd uB`, `k1, k2 : A -> B`, `p : s0 =_A s1`, `q0 : k1 s0 =_B k2 s0`:
 *   `coe(uB, k1 s0 = k2 s0, k1 s1 = k2 s1, ap (s => k1 s = k2 s) p, q0)`
 *   `= eqTrans(B, k1 s1, k2 s0, k2 s1, ap k2 p, eqTrans(B, k1 s1, k1 s0, k2 s0, q0, sym(ap k1 p)))`.
 */
export declare function coeHomotopyEqTerm(uB: number, A: Term, B: Term, k1: Term, k2: Term, s0: Term, s1: Term, p: Term, q0: Term): Term;
/** At a constant motive `_ => B`, `apd` equals `eqAp` (1-step `eqJ`). */
export declare function apdConstEqApTerm(uB: number, A: Term, B: Term, f: Term, x: Term, y: Term, p: Term): Term;
export declare function pushoutRecTerm(uZ: number, A: Term, B: Term, C: Term, f: Term, g: Term, Z: Term, hA: (a: Term) => Term, hB: (b: Term) => Term, hGlue: (c: Term) => Term, scrutinee: Term): Term;
export declare function pushoutRecGlueEqApTerm(uZ: number, A: Term, B: Term, C: Term, f: Term, g: Term, Z: Term, hA: (a: Term) => Term, hB: (b: Term) => Term, hGlue: (c: Term) => Term, c: Term): Term;
export declare function pushoutCoconeG(A: Term, B: Term, C: Term, f: Term, g: Term, Z: Term): Term;
export declare const pushoutUniversalEquivTy: Term;
export declare const pushoutUniversalEquivProof: Term;
export declare function suspG(X: Term): Term;
export declare function suspNorth(X: Term): Term;
export declare function suspSouth(X: Term): Term;
export declare function suspMerid(X: Term, x: Term): Term;
export declare function suspPointedG(Xpt: Term): Term;
/**
 * **`Circle ≃ Susp(Bool)` (`circleEquivSuspBoolProof`, `0` axioms!)**:
 * `S^1` is equivalent to the suspension `Σ S^0 = Susp(Bool)`!
 */
export declare const circleEquivSuspBoolTy: Term;
export declare const circleEquivSuspBoolProof: Term;
/**
 * **Pointed Suspension–Loop Adjunction (`suspLoopAdjEquivProof`, `0` axioms!)**:
 * For ANY pointed groupoids `Xpt = (X, x0)` and `Ypt = (Y, y0)` in `PointedGrpd 0`
 * (at all homotopy dimensions, with zero truncation assumptions!):
 *   `PointedMap(SuspPointed Xpt, Ypt) ≃ PointedMap(Xpt, LoopPointed Ypt)`!
 */
export declare const suspLoopAdjEquivTy: Term;
export declare const suspLoopAdjEquivProof: Term;
/**
 * **Cofiber `Cofib(f) := Pushout(Unit, B, A, _ => tt, f)` & Puppe Map `Cofib(f) -> Susp(A)` (`0` axioms!)**.
 */
export declare function cofiberG(A: Term, B: Term, f: Term): Term;
export declare function cofiberBase(A: Term, B: Term, f: Term): Term;
export declare function cofiberIncl(A: Term, B: Term, f: Term): Term;
export declare function cofiberPointedG(A: Term, B: Term, f: Term): Term;
export declare const cofiberPuppeToSuspTy: Term;
export declare const cofiberPuppeToSuspDef: Term;
/**
 * **Cofiber Exactness / Nullhomotopy Universal Property (`cofiberMapEquivProof`, `0` axioms!)**:
 *   `PointedMap(CofiberPointed(A, B, f), (Z, z0)) ≃ Σ (hB : B -> Z), Π (a : A), z0 =_Z hB(f a)`.
 */
export declare const cofiberMapEquivTy: Term;
export declare const cofiberMapEquivProof: Term;
/**
 * **Disjoint Basepoint `T_+ := (T + 1, inr tt)` & `(T_+ ->_* Y_*) ≃ (T -> Y)` (`0` axioms!)**.
 */
export declare function addDisjointBasepointG(T: Term): Term;
export declare const disjointBasepointAdjEquivTy: Term;
export declare const disjointBasepointAdjEquivProof: Term;
export declare const trunc0UniversalEquivTy: Term;
export declare const trunc0UniversalEquivProof: Term;
/** Functoriality of `Trunc0`: an equivalence `A ≃ B` induces `Trunc0(A) ≃ Trunc0(B)` (`0` axioms). */
export declare const trunc0MapFn: Term;
export declare const trunc0EquivCongTy: Term;
export declare const trunc0EquivCongProof: Term;
/** Every `hSet` `S` satisfies `Trunc0(S) ≃ S` (`0` axioms). */
export declare const setEquivTrunc0Ty: Term;
export declare const setEquivTrunc0Proof: Term;
/** `Trunc0(Circle) ≃ Unit` (`π_0(S^1) ≃ 1`, `0` axioms). */
export declare const trunc0CircleEquivUnitTy: Term;
export declare const trunc0CircleEquivUnitProof: Term;
/** `π_1(S^1, base) := Trunc0(base = base) ≃ Int` (`0` axioms). */
export declare const pi1CircleEquivIntTy: Term;
export declare const pi1CircleEquivIntProof: Term;
/** `Prespectrum := Σ (E : Nat -> PointedGrpd 0), Π (n : Nat), PointedMap(SuspPointed(E n), E(succ n))`. */
export declare const prespectrumG: Term;
/** Iterated pointed suspension `iterSuspPointed(k, Xpt)` & suspension prespectrum `Σ^∞_pre Xpt : Prespectrum`. */
export declare const iterSuspPointedFn: Term;
export declare const suspInftyPrespectrumFn: Term;
/** Positive shift `shiftSpectrum(n, E) : OmegaSpectrum` (`(Σ^n E)_k = E_{k+n}`). */
export declare const shiftSpectrumFn: Term;
/**
 * Coherent spectrum map space out of `Σ^∞ Xpt` into `F : OmegaSpectrum`:
 *   `SpectrumMapFromSuspInfty(Xpt, F) := Σ (f0 : PointedMap(Xpt, F_0)) (f1 : PointedMap(Σ_* Xpt, F_1)), adj(f1) = β_0 ∘_* f0`
 * where `β_0 ∘_* f0 : PointedMap(Xpt, Ω_* F_1)`!
 */
export declare function postcompPointedMapTerm(Xpt: Term, Ypt: Term, Zpt: Term, gPt: Term, fPt: Term): Term;
export declare function pointedEquivToPointedMapTerm(Ypt: Term, Zpt: Term, peqv: Term): Term;
export declare function spectrumMapFromSuspInftyG(Xpt: Term, F: Term): Term;
/**
 * `spectrum_map_susp_infty_equiv_zeroth`:
 *   `SpectrumMapFromSuspInfty(Xpt, F) ≃ PointedMap(Xpt, F_0)` (`0` axioms, singleton contraction!).
 */
export declare const spectrumMapSuspInftyEquivZerothTy: Term;
export declare const spectrumMapSuspInftyEquivZerothProof: Term;
/**
 * **Cotensor / Mapping `OmegaSpectrum` `map_Sp(Σ^∞ T_+, E) : OmegaSpectrum` (`0` axioms!)**:
 * Level `n` is the pointed space `(T -> E_n, _ => e_{n,0})` (`≃_* PointedMap(T_+, E_n)`!),
 * with bonding pointed equivalence `(T -> E_n) ≃_* (T -> Ω_* E_{n+1}) ≃_* Ω_*(T -> E_{n+1})`
 * proved via `piFunext` ⊣ `piHapply`!
 */
export declare const funextEquivProof: Term;
export declare const postcompUnpointedEquivProof: Term;
export declare const mapSpectrumPlusFn: Term;
/**
 * Negative-degree homotopy group of an `OmegaSpectrum`:
 *   `spectrumPiNeg(n, F) := Trunc0(fst (F n))` (`π_{-n}(F) := π_0(F_n)` for `n : Nat`).
 * Homotopy classes of spectrum maps:
 *   `homotopySpectrumMapsPlus(T, F) := Trunc0(SpectrumMapFromSuspInfty(T_+, F))` (`= [Σ^∞ T_+, F]_Sp`).
 * Generalized cohomology:
 *   `SpectrumCohomology(E, n, T) := homotopySpectrumMapsPlus(T, shiftSpectrum(n, E))` (`= [Σ^∞ T_+, Σ^n E]_Sp`).
 */
export declare function spectrumPiNegG(n: Term, F: Term): Term;
export declare function homotopySpectrumMapsPlusG(T: Term, F: Term): Term;
export declare function spectrumCohomologyG(E: Term, n: Term, T: Term): Term;
/** Lemma `(shiftSpectrum n E)_0 = E_n` (`0` axioms, by `natElim` on `n` generalized over `E`). */
export declare const shiftSpectrumZeroStageEqTy: Term;
export declare const shiftSpectrumZeroStageEqProof: Term;
/**
 * **Benchmark B1 Master Cohomology Theorem (`cohomologyMasterEquivProof`, `0` axioms!)**:
 * For EVERY `OmegaSpectrum` `E`, `n : Nat`, and `T : Grpd 0`:
 *   1. `E^n(T) := [Σ^∞ T_+, Σ^n E]_Sp ≃ π_{-n} map_Sp(Σ^∞ T_+, E)` (`cohomologyEquivPiNegMapSpectrumProof`)
 *   2. `π_{-n} map_Sp(Σ^∞ T_+, E) ≡ Trunc0(T -> fst(E_n))` (judgmentally!)!
 */
export declare const cohomologyEquivPiNegMapSpectrumTy: Term;
export declare const cohomologyEquivPiNegMapSpectrumProof: Term;
/**
 * Bounded Eilenberg–MacLane prespectrum `HZ_prespectrum : Prespectrum` (`0` axioms):
 *   - `HZ_0 = (Int, 0)` (`K(Z, 0)`)
 *   - `HZ_1 = (Circle, base)` (`K(Z, 1)`, with `Σ_*(Int, 0) ->_* (Circle, base)` adjoint to `circleLoopStageEquiv`!)
 *   - `HZ_{2+k} = (Unit, tt)`
 */
export declare const hzPrespectrumDef: Term;
export declare const h0UnitEquivIntTy: Term;
export declare const h0UnitEquivIntProof: Term;
export declare const h0S0EquivIntProdTy: Term;
export declare const h0S0EquivIntProdProof: Term;
/**
 * **`H^0(S^1; Z) := Trunc0(Circle -> Int) ≃ Int` (`0` axioms!)**:
 * Because `Int` is a set, `(Circle -> Int)` already factors uniquely through `Trunc0(Circle) ≃ Unit`,
 * so `Circle -> Int` IS a set equivalent to `Int`, hence `Trunc0(Circle -> Int) ≃ Int`!
 */
export declare const h0CircleEquivIntTy: Term;
export declare const h0CircleEquivIntProof: Term;
/** `H^1(1; Z) := Trunc0(Unit -> Circle) ≃ Unit` (`0` axioms). */
export declare const h1UnitEquivUnitTy: Term;
export declare const h1UnitEquivUnitProof: Term;
/**
 * **Crown-Jewel Cohomology Calculation `H^1(S^1; Z) := Trunc0(Circle -> Circle) ≃ Int` (`0` axioms!)**:
 * Proves that `π_1(S^1)` is abelian (`loop⁻¹ ∙ q ∙ loop = q`), constructs the winding-number
 * degree functional `deg : (Σ y : Circle, y = y) -> Int`, and establishes
 *   `H^1(S^1; Z) = Trunc0(Circle -> Circle) ≃ Trunc0(Σ y : Circle, y = y) ≃ Int`!
 */
export declare const circleLoopConjIdTy: Term;
export declare const circleLoopConjIdProof: Term;
export declare const h1CircleEquivIntTy: Term;
export declare const h1CircleEquivIntProof: Term;
/**
 * **`H^2(S^1; Z) ≃ Unit` (`h2CircleK2VanishesProof`, `0` axioms!)**:
 * For ANY 0-connected delooping stage `(E2, e2)` with `(e2 =_{E2} e2) ≃ Circle` (the defining
 * axioms of `K(Z, 2)`!), `Trunc0(Circle -> E2) ≃ Unit` (`H^2(S^1; Z) = 0`)!
 */
export declare function is0ConnectedPointedG(X: Term, x0: Term): Term;
export declare const h2CircleK2VanishesTy: Term;
export declare const h2CircleK2VanishesProof: Term;
/** `NC-13a.1`: `eqAp` composition fusion holds judgmentally by `refl` on `pushout-glue`! */
export declare const pushoutGlueApFusionTy: Term;
export declare const pushoutGlueApFusionProof: Term;
/** `NC-13a.3a`: `IsSetGrpd(Susp Bool) -> Empty` (`0` axioms). */
export declare const suspBoolNotIsSetTy: Term;
export declare const suspBoolNotIsSetProof: Term;
/**
 * **`NC-13a.3b` (`suspCircleNotIsGroupoidProof` & `suspCircleNotIsSetProof`, `0` axioms!)**:
 * Constructs the Kraus–von Raumer / Whitehead family `P : Susp(Circle) -> Grpd 0` using
 * `rotHom : Π x : Circle, x = x` (`rotHom base ≡ Circle.loop`) and `uaIdLoop(0, Circle, rotHom)`,
 * proving that the 2-sphere `S^2 := Susp(Circle)` is **NOT a 1-groupoid** (`π_2(S^2) != 0`),
 * and a fortiori **NOT a set**!
 */
export declare const circleRotSelfHomotopyDef: Term;
export declare const suspCircleNotIsGroupoidTy: Term;
export declare const suspCircleNotIsGroupoidProof: Term;
export declare const suspCircleNotIsSetTy: Term;
export declare const suspCircleNotIsSetProof: Term;
/**
 * **`NC-13a.4` Pointed vs. Unpointed Basepoint Separation (`h0EmptyPlusEquivIntProof`,
 * `h0EmptyEquivUnitProof`, & `h0EmptyPlusNotEquivEmptyProof`, `0` axioms!)**:
 *   - `H^0(fst(∅_+); Z) = Trunc0((Empty + Unit) -> Int) ≃ Int` (`≃ H^0(1; Z)`)
 *   - `H^0(∅; Z) = Trunc0(Empty -> Int) ≃ Unit`
 *   - `TypeEquiv(Trunc0((Empty + Unit) -> Int), Trunc0(Empty -> Int)) -> Empty`!
 */
export declare const h0EmptyEquivUnitTy: Term;
export declare const h0EmptyEquivUnitProof: Term;
export declare const h0EmptyPlusEquivIntTy: Term;
export declare const h0EmptyPlusEquivIntProof: Term;
export declare const intNotEquivUnitTy: Term;
export declare const intNotEquivUnitProof: Term;
export declare const h0EmptyPlusNotEquivEmptyTy: Term;
export declare const h0EmptyPlusNotEquivEmptyProof: Term;
export declare function installSpectraAndCohomology(env: ElabEnv): ElabEnv;
export declare function ensureSpectraGlobals(): GlobalEnv;
