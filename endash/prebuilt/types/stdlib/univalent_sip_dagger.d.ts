/**
 * Phase P2 Standard Library (Book Chapters 14 & 15):
 *   - Ch. 14: HoTT-Strict (`IsStrictObjCat1`), Univalent (`IsUnivalentCat1`), & Gaunt
 *     (`IsGauntCat1`) Categories; Dagger Categories (`DaggerCat1`, `UnitaryIso1`,
 *     `IsUnivalentDaggerCat1`); 4-Way Strict/Univalent Separation (`Poset1` gaunt,
 *     `PathCat1(Circle)` univalent & non-strict, `BZ2` strict & non-univalent `NC-12a`).
 *   - Ch. 15: Standard Notion of Structure (`StructureData1`, `IsStandardStructure1`),
 *     Antisymmetry Criterion (Prop. 15.2), Total Structured Category (`StructuredCat1`),
 *     **Theorem 15.3 — Structure Identity Principle (`sipUnivalentCat1Proof`)**,
 *     Concrete **`CommRing1` SIP** (`commRingIsStandardStructureProof`,
 *     `commRingIsoEquivEqProof`, `commRingSipTransportUnitProof`), and Yoneda-Image /
 *     1-Categorical Rezk Weak Equivalences (`Ch. 15.7–15.8`).
 *
 * Strict Isolation & Soundness Discipline:
 *   - `0 LOC` added to the trusted kernel TCB (`src/{ast,value,kernel_ops,eval,check}.ts`).
 *   - `0` axioms (`axiomsUsed.size === 0` across every definition and theorem!).
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/**
 * Locally-small 1-category `LargeCat1 : Grpd 2` (`Obj : Grpd 1`, `Hom : Obj -> Obj -> Grpd 0`).
 * Supports both small categories (via cumulativity `Grpd 0 <= Grpd 1`) and concrete categories of
 * structured sets (`SetCat1`, `CommRingCat1`, where `Obj = Set_0 : Grpd 1`)!
 */
export declare const cat1LargeG: Term;
export declare function mkCat1Large(Obj: Term, Hom: Term, id: Term, comp: Term, idLeft: Term, idRight: Term, assoc: Term): Term;
/** Lift a small `C : Cat1` (`Obj : Grpd 0`) into `LargeCat1` (`Obj : Grpd 1`) with identical fields. */
export declare function cat1ToLarge(C: Term): Term;
/** Opaque binary product proposition closure (`SIP.__prodOfPropIsProp`). */
export declare const prodOfPropIsPropGlobalTy: Term;
export declare const prodOfPropIsPropGlobalProof: Term;
/** `unitIsSetProof : IsSetGrpd(Unit)` (proved via `eqJ` + judgmental `Unit` η!). */
export declare const unitIsSetTy: Term;
export declare const unitIsSetProof: Term;
/** Invert `e : InverseData(A, B)` to `InverseData(B, A)` (cumulative at `Grpd 1`). */
export declare const symTypeEquivTy: Term;
export declare const symTypeEquivDefFn: Term;
/** `IsStrictObjCat1(C)` := `IsSetGrpd(Obj C)` (`Ch. 14.1`). */
export declare function isStrictObjCat1G(C: Term): Term;
export declare const isStrictObjCat1DefFn: Term;
/** Identity isomorphism `idIso1(C, x) : Iso1(C, x, x)`. */
export declare function idIso1(C: Term, x: Term): Term;
/** Canonical map `idToIso1(C, x, y, p : x =_{Obj C} y) : Iso1(C, x, y)` (`Ch. 14.2`). */
export declare function idToIso1(C: Term, x: Term, y: Term, p: Term): Term;
export declare const idToIso1DefFn: Term;
/** `IsUnivalentCat1(C)` := `Π (x y : Obj C), QuasiInverse(x = y, Iso1(C, x, y), idToIso1)` (`Ch. 14.2`). */
export declare function isUnivalentCat1G(C: Term): Term;
export declare const isUnivalentCat1DefFn: Term;
/** `IsGauntCat1(C)` := `IsStrictObjCat1(C) × IsUnivalentCat1(C)` (`Ch. 14.3`). */
export declare function isGauntCat1G(C: Term): Term;
export declare const isGauntCat1DefFn: Term;
/**
 * Uniqueness of Two-Sided Inverses in any `IsSetCat1(C)` (`SIP.__iso1InvIsProp`):
 * For any `f : Hom_C(x, y)`, `Σ (g : Hom_C(y, x)), (g ∘ f = id_x) × (f ∘ g = id_y)` is `IsPropGrpd`,
 * and hence two `Iso1(C, x, y)` witnesses are equal iff their forward morphisms are equal!
 */
export declare function iso1InvWitnessTy(C: Term, x: Term, y: Term, f: Term): Term;
export declare const iso1InvIsPropTy: Term;
export declare const iso1InvIsPropProof: Term;
/** Lift `fst(e1) = fst(e2)` to `e1 =_{Iso1(C, x, y)} e2` whenever `IsSetCat1(C)`. */
export declare const iso1EqByToTy: Term;
export declare const iso1EqByToProof: Term;
/**
 * **Ch. 14.3 — Gaunt Categories Have Propositional Isomorphism Spaces (`gauntCat1IsoIsPropProof`)**:
 * `IsGauntCat1(C) -> Π x y, IsPropGrpd(Iso1(C, x, y))` (`0` axioms!).
 */
export declare const gauntCat1IsoIsPropTy: Term;
export declare const gauntCat1IsoIsPropProof: Term;
/**
 * `Poset1 : Grpd 1` (`Ch. 14.3`):
 * Antisymmetric preorder `(Obj, hSetObj, Leq, isPropLeq, reflLeq, transLeq, antisym)`.
 */
export declare const poset1G: Term;
export declare function posetToCat1(P: Term): Term;
export declare const posetToCat1DefFn: Term;
/**
 * **Ch. 14.3 — Every Poset Is a Gaunt (Strict + Univalent) Category (`discretePosetIsGauntProof`, `0` axioms!)**.
 */
export declare const discretePosetIsGauntTy: Term;
export declare const discretePosetIsGauntProof: Term;
export declare const bz2Cat1Def: Term;
export declare const bz2StrictObjTy: Term;
export declare const bz2StrictObjProof: Term;
/** Nontrivial involutive automorphism `flipIsoBZ2 : Iso1(BZ2, tt, tt)` (`true ⊕ true ≡ false`). */
export declare const bz2FlipIsoDef: Term;
export declare const bz2NotUnivalentCat1Ty: Term;
export declare const bz2NotUnivalentCat1Proof: Term;
/**
 * **Ch. 14.2 — Univalent Non-Strict 1-Groupoid Category `PathCat1(G, is1GrpdG)`**:
 * For ANY 1-groupoid `G` (`is1GrpdG : Π x y : G, IsSetGrpd(x =_G y)`), `PathCat1(G)` has
 * `Obj = G`, `Hom(x, y) = (x =_G y)`, and is **unconditionally `IsUnivalentCat1`**!
 * On `G = Circle`, `PathCat1(Circle)` is **univalent** while **refuting `IsStrictObjCat1`**!
 */
export declare function is1GrpdG(G: Term): Term;
export declare function pathCat1(G: Term): Term;
export declare const pathCat1DefFn: Term;
export declare const pathCat1IsUnivalentTy: Term;
export declare const pathCat1IsUnivalentProof: Term;
/**
 * **Ch. 14.4–14.6 — Dagger Categories (`DaggerCat1`), `UnitaryIso1`, & Univalent Dagger Categories**:
 */
export declare function daggerData1Ty(C: Term): Term;
export declare const daggerCat1G: Term;
export declare const daggerBaseCat1: (D: Term) => Term;
export declare const daggerOp: (D: Term, x: Term, y: Term, f: Term) => Term;
export declare const daggerIdLaw: (D: Term, x: Term) => Term;
/** `UnitaryIso1(D, x, y)` := `Σ (u : Hom(x, y)), (u† ∘ u = id_x) × (u ∘ u† = id_y)` (`Ch. 14.5`). */
export declare function unitaryIso1G(D: Term, x: Term, y: Term): Term;
export declare const unitaryToIso1Ty: Term;
export declare const unitaryToIso1DefFn: Term;
export declare function idUnitaryIso1(D: Term, x: Term): Term;
export declare function idToUnitaryIso1(D: Term, x: Term, y: Term, p: Term): Term;
export declare function isUnivalentDaggerCat1G(D: Term): Term;
/**
 * Concrete Univalent Dagger Category `pathDaggerCat1(G)` (`Ch. 14.5`):
 * For any 1-groupoid `G`, `PathCat1(G)` equipped with `dag := eqSym` is a **Univalent Dagger Category**!
 */
export declare const pathDaggerCat1DefFn: Term;
export declare const pathDaggerCat1IsUnivalentTy: Term;
export declare const pathDaggerCat1IsUnivalentProof: Term;
/**
 * `StructureData1(C) : Grpd 1` (`Ch. 15.1`):
 *   `P : Obj C -> Grpd 0`
 *   `H : Π x y, P x -> P y -> Hom_C(x, y) -> Grpd 0`
 *   `isPropH : Π x y α β f, IsPropGrpd(H x y α β f)`
 *   `hId : Π x α, H x x α α (id_C x)`
 *   `hComp : Π x y z α β γ g f, H y z β γ g -> H x y α β f -> H x z α γ (g ∘ f)`
 */
export declare function structureData1Ty(C: Term): Term;
export declare const strP: (S: Term, x: Term) => Term;
export declare const strPFn: (S: Term) => Term;
export declare const strH: (S: Term, x: Term, y: Term, a: Term, b: Term, f: Term) => Term;
export declare const strIsPropH: (S: Term, x: Term, y: Term, a: Term, b: Term, f: Term) => Term;
export declare const strHId: (S: Term, x: Term, a: Term) => Term;
export declare const strHComp: (S: Term, x: Term, y: Term, z: Term, a: Term, b: Term, c: Term, g: Term, f: Term, hg: Term, hf: Term) => Term;
/** Fiber isomorphism over `id_x`: `FiberIso1(C, S, x, α, β) := H x x α β (id_x) × H x x β α (id_x)`. */
export declare function fiberIso1G(C: Term, S: Term, x: Term, a: Term, b: Term): Term;
export declare function idToFiberIso1(C: Term, S: Term, x: Term, a: Term, b: Term, p: Term): Term;
/** `IsStandardStructure1(C, S)` (`Ch. 15.2`). */
export declare function isStandardStructure1G(C: Term, S: Term): Term;
/**
 * **Proposition 15.2 (`antisymGivesStandardStructureProof`, `0` axioms!)**:
 * If `P x` is an `hSet` for each `x : Obj C` and the fiber preorder `α ≤_x β := H x x α β (id_x)`
 * is antisymmetric (`H x x α β (id_x) -> H x x β α (id_x) -> α =_{P x} β`), then `(P, H)` is a
 * **Standard Notion of Structure** (`IsStandardStructure1(C, S)`)!
 */
export declare const antisymGivesStandardStructureTy: Term;
export declare const antisymGivesStandardStructureProof: Term;
/** Total Structured Category `StructuredCat1(C, S) : LargeCat1` (`Ch. 15.1`). */
export declare const structuredCat1Ty: Term;
export declare const structuredCat1DefFn: Term;
export declare function structuredCat1(C: Term, S: Term): Term;
/** `IsSetCat1(C) -> IsSetCat1(StructuredCat1(C, S))`. */
export declare const structuredCat1IsSetCatTy: Term;
export declare const structuredCat1IsSetCatProof: Term;
/**
 * **Theorem 15.3 — Structure Identity Principle (`sipUnivalentCat1Proof`, `0` axioms!)**:
 * If `C` is a univalent 1-category (`IsUnivalentCat1(C)`, `IsSetCat1(C)`) and `S = (P, H)`
 * is a Standard Notion of Structure (`IsStandardStructure1(C, S)`), then the total category
 * of structured objects **`StructuredCat1(C, S)` is univalent (`IsUnivalentCat1`)**!
 */
export declare const sipUnivalentCat1Ty: Term;
export declare const sipUnivalentCat1Proof: Term;
/** `Set0 := Σ (A : Grpd 0), IsSetGrpd(A)` and `SetCat1 : Cat1`. */
export declare const set0G: Term;
export declare const setCat1Def: Term;
export declare const setCat1IsSetCatTy: Term;
export declare const setCat1IsSetCatProof: Term;
/** `commRingLawsIsPropProof`: inside any `hSet` carrier `C`, `commRingLawsTy(C, ops)` is `IsPropGrpd`! */
export declare const commRingLawsIsPropTy: Term;
export declare const commRingLawsIsPropProof: Term;
/** `commRingOpsIsSetProof`: if `C` is `IsSetGrpd(C)`, then `commRingOpsTy(C)` is `IsSetGrpd`! */
export declare const commRingOpsIsSetTy: Term;
export declare const commRingOpsIsSetProof: Term;
/**
 * `CommRingStructure : StructureData1(SetCat1)` (`Ch. 15.2` instantiation):
 *   - `P(A, _hSetA) := Σ (ops : commRingOpsTy(A)), commRingLawsTy(A, ops)`
 *   - `H(X, Y, R_X, R_Y, φ) := ringHomLawOnOps(fst X, fst Y, fst R_X, fst R_Y, φ)`
 */
export declare function commRingFiberTy(A: Term): Term;
export declare const commRingStructureDef: Term;
/**
 * **Unconditional Standardness of `CommRingStructure` (`commRingIsStandardStructureProof`, `0` axioms!)**:
 * Over any `(A, hSetA) : Set_0`, if `id_A` is a ring homomorphism `(A, ops1) -> (A, ops2)`,
 * then `(ops1, laws1) = (ops2, laws2)`!
 */
export declare const commRingIsStandardStructureTy: Term;
export declare const commRingIsStandardStructureProof: Term;
export declare const commRingCat1Def: Term;
/**
 * **Concrete `CommRing1` SIP (`commRingIsoEquivEqProof`, `0` axioms!)**:
 * By Theorem 15.3 (`sipUnivalentCat1Proof`) + `commRingIsStandardStructureProof`,
 * `IsUnivalentCat1(SetCat1) -> IsUnivalentCat1(CommRingCat1)`, giving
 * `InverseData(R =_{CommRingCat1} S, Iso1(CommRingCat1, R, S))` for all commutative rings `R, S`!
 */
export declare const commRingCat1IsUnivalentTy: Term;
export declare const commRingCat1IsUnivalentProof: Term;
/**
 * Bridge `Geometry.CommRing1` (`Phase G5`) <-> `Obj(CommRingCat1)` (`refl` roundtrips!)
 * and `RingIso1(R, S)` <-> `Iso1(CommRingCat1, R, S)` + Unconditional `IsUnitElem` Equivalence!
 */
export declare function ringIso1G(R: Term, S: Term): Term;
export declare function commRing1ToCatObj(R: Term): Term;
export declare function catObjToCommRing1(u: Term): Term;
export declare const commRingIsoEquivEqTy: Term;
export declare const commRingIsoEquivEqProof: Term;
/**
 * **Unconditional `CommRing1` Isomorphism Transport of Units (`commRingSipTransportUnitProof`, `0` axioms!)**:
 * Any `iso : RingIso1(R, S)` induces `InverseData(IsUnitElem(R, f), IsUnitElem(S, iso.to(f)))`!
 */
export declare const commRingSipTransportUnitTy: Term;
export declare const commRingSipTransportUnitProof: Term;
/** `IsFullyFaithful1(C, D, F)` := `Π x y, QuasiInverse(Hom_C(x, y), Hom_D(F x, F y), F_1)`. */
export declare function isFullyFaithful1G(C: Term, D: Term, F: Term): Term;
/**
 * Split / Witnessed Essential Surjectivity (`IsSplitEssSurj1(C, D, F)`):
 * `Π (d : Obj D), Σ (c : Obj C), Iso1(D, F c, d)` (for univalent targets `D`, when `F` is
 * fully faithful, the fiber `Σ c : Obj C, Iso1(D, F c, d)` is contractible!).
 */
export declare function isSplitEssSurj1G(C: Term, D: Term, F: Term): Term;
export declare function isRezkWeakEquiv1G(C: Term, D: Term, F: Term): Term;
/**
 * **Ch. 15.7 — Fully Faithful Functors Reflect & Induce Equivalence on `Iso1` (`ffReflectsIsoEquivProof`)**:
 * For ANY `F : Functor1(C, D)` (`IsSetCat1(C)`, `IsSetCat1(D)`), if `F` is `IsFullyFaithful1(C, D, F)`,
 * then `InverseData(Iso1(C, x, y), Iso1(D, F x, F y))`!
 * Consequently, if `D` is `IsUnivalentCat1(D)` and `F : C -> D` is a Rezk completion
 * (`IsRezkWeakEquiv1(C, D, F)`), then **`Iso1(C, x, y) ≃ (F x =_{Obj D} F y)`**!
 */
export declare function functor1OnIso1(C: Term, D: Term, F: Term, x: Term, y: Term, e: Term): Term;
export declare const rezkCompletionIsoEquivObjEqTy: Term;
export declare const rezkCompletionIsoEquivObjEqProof: Term;
/**
 * Concrete Rezk Completion Model (`Ch. 15.8`):
 * `IndiscreteBoolCat1` (`Obj = Bool`, `Hom(b1, b2) = Unit`) is **non-univalent**
 * (`indiscreteBoolNotUnivalentProof`), and the unique collapse functor
 * `Q : IndiscreteBoolCat1 -> TerminalCat1` (`Obj = Unit`, `Hom = Unit`) is a verified
 * **Rezk Weak Equivalence (`IsRezkWeakEquiv1`)** into the gaunt univalent category `TerminalCat1`!
 */
export declare const terminalCat1Def: Term;
export declare const indiscreteBoolCat1Def: Term;
export declare const indiscreteBoolNotUnivalentTy: Term;
export declare const indiscreteBoolNotUnivalentProof: Term;
export declare const terminalCat1IsGauntTy: Term;
export declare const terminalCat1IsGauntProof: Term;
export declare const indiscreteBoolRezkFunctorDef: Term;
export declare const indiscreteBoolRezkCompletionTy: Term;
export declare const indiscreteBoolRezkCompletionProof: Term;
export declare function ensureUnivalentSipGlobals(globals?: GlobalEnv): GlobalEnv;
export declare function installUnivalentSipAndDagger(env: ElabEnv): ElabEnv;
