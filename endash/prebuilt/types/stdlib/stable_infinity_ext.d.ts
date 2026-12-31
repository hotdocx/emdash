/**
 * Phase S2 Standard Library (`Cat.StableExt` — Benchmark B2 & `NC-13b` Part 1):
 *   1. Synthetic Eckmann–Hilton `AbGroup` on 2-Loop Homotopy Groups `π_2(U, u0) := Trunc0(Ω^2(U, u0))`
 *      and Univalence Transport of `AbGroup` along Arbitrary `TypeEquiv` (`0` axioms);
 *   2. Synthetic Stable `(∞,1)`-Categories (`StableCat`, Lurie *Higher Algebra* Def. 1.1.1.9 / §1.1.2–1.1.3):
 *      pointed mapping spaces, `Susp` ⊣ `Loop`, universal `Map(X, Loop Z) ≃_* Ω_* Map(X, Z)`,
 *      stability `Z ≃ Loop(Susp Z)` & `Susp(Loop Z) ≃ Z`, integer shift ladder `Y[z]` (`z : Int`),
 *      canonical mapping `OmegaSpectrum` `stableMapSpectrum(C, X, Y) : Sp`,
 *      **`Ext^n_C(X, Y) := Trunc0(Map_C(X, Y[n])) ≃ π_{-n} stableMapSpectrum(C, X, Y)`**,
 *      natural `AbGroup` enrichment `stableHomAbGroup(C, X, Y)` & `stableExtAbGroup(C, z, X, Y)` (HA Thm 1.1.2.14),
 *      Yoneda composition product `Ext^p(Y, Z) -> Ext^q(X, Y) -> Ext^{p+q}(X, Z)` + unit laws,
 *      and Exact/Distinguished Triangles + `Trunc0` fiber/cofiber exactness (`0` axioms);
 *   3. Constructive Cochain Homotopies, Mapping Cones, and Derived Module `Ext^n_R(M, N)` Recovery:
 *      - `Ext^{-1}_R(M, N) ≃ Unit` (heart negative `Ext` vanishing),
 *      - `Ext^0_Z(Z/2Z, Z/2Z) ≃ Bool` & Bockstein `Ext^1_Z(Z/2Z, Z/2Z) ≃ Bool` (+ `intBocksteinNonsplitProof`),
 *      - `Ext^1_Z(Z/2Z, Z) ≃ Bool` (`Int / 2Z ≃ Bool`, non-vanishing),
 *      - Koszul `Ext^0_{F_2[x]}(F_2, F_2) ≃ Bool`, `Ext^1_{F_2[x]}(F_2, F_2) ≃ Bool`,
 *        and `Ext^1_{Q[x]}(Q, Q) ≃ Rat` (+ `f2PolyDeltaNonzeroProof` & `qPolyDeltaNonzeroProof`);
 *   4. Mandatory Soundness & Negative Controls (`NC-13b` Part 1, `0` axioms):
 *      - `Susp(Empty) ≃ Bool` vs. `Pullback(1 -> 1 <- 1) ≃ Unit` and `Bool ≄ Unit` (pushout != pullback in `Grpd 0`),
 *      - `(north =_{Susp Bool} north) ≃ Int` (`Ω Σ S^0 ≃ Z`) and `Bool ≄ Int` (3-point pigeonhole),
 *      - **`pointed_grpd_not_stable`**: `(Π X : PointedGrpd 0, fst X ≃ fst (Ω_*(Σ_* X))) -> Empty`!
 *
 * **`0 LOC` TCB delta**; **`0` axioms** (`axiomsUsed.size === 0`).
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
/** Dependent structure tail of `AbGroup : Σ (Carrier : Grpd 0), abGroupStructOn(Carrier)`. */
export declare function abGroupStructOnG(Carrier: Term): Term;
export declare function loop2SpaceG(U: Term, u0: Term): Term;
export declare function pi2CarrierG(U: Term, u0: Term): Term;
export declare const pi2AbGroupTy: Term;
export declare const pi2AbGroupDef: Term;
/**
 * Transport an `AbGroup` structure on `B` along `eqv : TypeEquiv(A, B)` to an `AbGroup`
 * with carrier judgmentally equal to `A` (via univalence `uaG(0, B, A, ...)`!).
 */
export declare function transportAbGroupAlongEquivTerm(A: Term, B: Term, eqvAB: Term, structOnB: Term): Term;
/** Compose two pointed equivalences `PointedEquiv(Xpt, Ypt)` and `PointedEquiv(Ypt, Zpt)` (`0` axioms). */
export declare function compPointedEquivTerm(Xpt: Term, Ypt: Term, Zpt: Term, pe1: Term, pe2: Term): Term;
/**
 * Synthetic Stable `(∞,1)`-Category `StableCat : Grpd 1` (`0` axioms):
 *   0. `Obj : Grpd 0`
 *   1. `Map : Obj -> Obj -> Grpd 0` (space/groupoid-valued mapping spaces)
 *   2. `id : Π X, Map X X`
 *   3. `comp : Π X Y Z, Map Y Z -> Map X Y -> Map X Z`
 *   4. `zeroObj : Obj`
 *   5. `zeroMor : Π X Y, Map X Y`
 *   6. `Susp : Obj -> Obj`
 *   7. `suspMap : Π X Y, Map X Y -> Map (Susp X) (Susp Y)`
 *   8. `Loop : Obj -> Obj`
 *   9. `loopDeloop : Π X Z, PointedEquiv((Map X (Loop Z), 0), Ω_*(Map X Z, 0))`
 *  10. `suspLoopAdj : Π X Y, TypeEquiv(Map (Susp X) Y, Map X (Loop Y))`
 *  11. `stabUnit : Π X Z, PointedEquiv((Map X Z, 0), (Map X (Loop (Susp Z)), 0))` (`Z ≃ Ω Σ Z`)
 *  12. `stabCounit : Π X Z, TypeEquiv(Map X (Susp (Loop Z)), Map X Z)` (`Σ Ω Z ≃ Z`)
 *  13. `laws` (`idLeft`, `idRight`, `assoc`, `compZeroLeft`, `compZeroRight`, `suspMapId`, `suspMapComp`)
 */
export declare function stableCatLawsG(Obj: Term, MapFn: Term, idFn: Term, compFn: Term, zeroMorFn: Term, SuspFn: Term, suspMapFn: Term): Term;
export declare const stableCatG: Term;
export declare const stObj: (C: Term) => Term;
export declare const stMap: (C: Term, X: Term, Y: Term) => Term;
export declare const stId: (C: Term, X: Term) => Term;
export declare const stComp: (C: Term, X: Term, Y: Term, Z: Term, g: Term, f: Term) => Term;
export declare const stZeroObj: (C: Term) => Term;
export declare const stZeroMor: (C: Term, X: Term, Y: Term) => Term;
export declare const stSusp: (C: Term, X: Term) => Term;
export declare const stSuspMap: (C: Term, X: Term, Y: Term, f: Term) => Term;
export declare const stLoop: (C: Term, X: Term) => Term;
export declare const stLoopDeloop: (C: Term, X: Term, Z: Term) => Term;
export declare const stSuspLoopAdj: (C: Term, X: Term, Y: Term) => Term;
export declare const stStabUnit: (C: Term, X: Term, Z: Term) => Term;
export declare const stStabCounit: (C: Term, X: Term, Z: Term) => Term;
export declare const stIdLeft: (C: Term, X: Term, Y: Term, f: Term) => Term;
export declare const stIdRight: (C: Term, X: Term, Y: Term, f: Term) => Term;
export declare const stAssoc: (C: Term, W: Term, X: Term, Y: Term, Z: Term, h: Term, g: Term, f: Term) => Term;
export declare const stZeroLeft: (C: Term, X: Term, Y: Term, Z: Term, f: Term) => Term;
export declare const stZeroRight: (C: Term, X: Term, Y: Term, Z: Term, g: Term) => Term;
export declare const stSuspId: (C: Term, X: Term) => Term;
export declare const stSuspComp: (C: Term, X: Term, Y: Term, Z: Term, g: Term, f: Term) => Term;
/** Concrete inhabitance witness `zeroStableCatDef : StableCat` (`0` axioms, anti-vacuity!). */
export declare const zeroStableCatDef: Term;
export declare function shiftPosTerm(C: Term, n: Term, Y: Term): Term;
export declare function shiftNegSuccTerm(C: Term, m: Term, Y: Term): Term;
export declare function shiftIntTerm(C: Term, z: Term, Y: Term): Term;
/**
 * Canonical Mapping `OmegaSpectrum` `stableMapSpectrum(C, X, Y) : OmegaSpectrum` (`0` axioms!):
 * Level `n` is `(Map_C(X, Y[n]), zeroMor(X, Y[n]))`, with bonding pointed equivalence
 * `Map_C(X, Y[n]) ≃_* Map_C(X, Loop(Susp(Y[n]))) ≃_* Ω_*(Map_C(X, Y[n+1]), 0)`!
 */
export declare const stableMapSpectrumTy: Term;
export declare const stableMapSpectrumDef: Term;
/**
 * Synthetic `Ext^z_C(X, Y) := Trunc0(Map_C(X, shiftInt(C, z, Y)))` (`Hom_{hC}(X, Y[z])`).
 */
export declare function stableExtG(C: Term, z: Term, X: Term, Y: Term): Term;
/**
 * **Benchmark B2 Master Equivalence (`extEquivPiNegMapSpectrumProof`, `0` axioms!)**:
 * For all `C : StableCat`, `n : Nat`, `X Y : Obj C`:
 *   `Ext^{+n}_C(X, Y) := Hom_{hC}(X, Y[n]) ≃ π_{-n} map_C(X, Y)`!
 * Holds judgmentally on carriers (`shiftInt(C, inl n, Y) ≡ shiftPos(C, n, Y)`)!
 */
export declare const extEquivPiNegMapSpectrumTy: Term;
export declare const extEquivPiNegMapSpectrumProof: Term;
/**
 * **Lurie HA Theorem 1.1.2.14 (`stableHomAbGroupDef` & `stableExtAbGroupDef`, `0` axioms!)**:
 * Every hom-set `Hom_{hC}(X, Y) = Trunc0(Map_C(X, Y))` (and `Ext^z_C(X, Y)`) in a stable
 * `(∞,1)`-category carries a canonical `AbGroup` structure induced by 2-fold delooping
 * `Map_C(X, Y) ≃_* Ω_*(Map_C(X, Y[1]), 0) ≃_* Ω^2_*(Map_C(X, Y[2]), 0)` + HoTT Eckmann–Hilton!
 */
export declare const stableHomAbGroupTy: Term;
export declare const stableHomAbGroupDef: Term;
export declare const stableExtAbGroupTy: Term;
export declare const stableExtAbGroupDef: Term;
/**
 * **Iterated Suspension Functoriality & Yoneda `Ext` Composition Product (`0` axioms!)**:
 *   `yonedaExtCup : Ext^p_C(Y, Z) -> Ext^q_C(X, Y) -> Ext^{q + p}_C(X, Z)`!
 */
export declare const suspIterMapFn: Term;
export declare const shiftPosCompEqProof: Term;
export declare const yonedaExtCupTy: Term;
export declare const yonedaExtCupDef: Term;
/** Right identity of Yoneda cup at `q = 0`: `yonedaExtCup(C, p, 0, X, X, Z, ug, [id_X]) = ug` (`0` axioms!). */
export declare const yonedaExtCupRightIdTy: Term;
export declare const yonedaExtCupRightIdProof: Term;
export declare function exactTriangleG(C: Term): Term;
/**
 * Induced `Ext^0` postcomposition `f_* : Ext^0_C(W, X) -> Ext^0_C(W, Y)` and proof that
 * for any `T : ExactTriangle(C)`, `g_* (f_* u) = [zeroMor(W, Z)]` (`0` axioms!).
 */
export declare function stableExt0PostcompTerm(C: Term, W: Term, A: Term, B: Term, mor: Term, u: Term): Term;
export declare const exactTriangleExt0CompZeroTy: Term;
export declare const exactTriangleExt0CompZeroProof: Term;
/**
 * 2-term Cochain Homotopy in any `P : PreadditiveCat` between chain maps
 * `(f0, f1), (g0, g1) : (A0 --dA--> A1) -> (B0 --dB--> B1)`:
 *   `s : Hom_P(A1, B0)` with `f0 - g0 = s ∘ dA` and `f1 - g1 = dB ∘ s`!
 * Proved to be an equivalence relation (`refl`, `sym`, `trans`, `0` axioms)!
 */
export declare function cochainHomotopy2G(P: Term, A0: Term, A1: Term, dA: Term, B0: Term, B1: Term, dB: Term, f0: Term, f1: Term, g0: Term, g1: Term): Term;
export declare const cochainHomotopy2ReflTy: Term;
export declare const cochainHomotopy2ReflProof: Term;
/**
 * **Derived Hom Complex `RHom_R(M, N)` for a 2-Term Free Resolution `0 -> R^r --d--> R^g -> M -> 0`**:
 * Parameterized by `(H0 : Grpd 0, zero0 : H0, H1 : Grpd 0, zero1 : H1, dStar : H0 -> H1, cokerQuot1 : Grpd 0)`:
 *   - `n = inr _` (`n < 0`): `Unit` (`Ext^{-k}_R(M, N) = 0`)
 *   - `n = inl 0`: `Σ (c : H0), dStar c = zero1` (`ker(d*) = Hom_R(M, N)`)
 *   - `n = inl 1`: `cokerQuot1` (`H1 / im(d*) = Ext^1_R(M, N)`)
 *   - `n = inl (2+k)`: `Unit` (PID global dimension 1!)
 */
export declare function derivedExt1ModG(H0: Term, H1: Term, zero1: Term, dStar: Term, cokerQuot1: Term, z: Term): Term;
/** `NC-13b` Part 1: Negative `Ext^{-1}_R(M, N) ≃ Unit` for discrete heart modules (`0` axioms). */
export declare const extNeg1DiscreteVanishesTy: Term;
export declare const extNeg1DiscreteVanishesProof: Term;
/**
 * **Concrete Recovery 1 (`Ext^0_Z(Z/2Z, Z/2Z) ≃ Bool` & Bockstein `Ext^1_Z(Z/2Z, Z/2Z) ≃ Bool`, `0` axioms!)**:
 * Free resolution of `Z/2Z`: `0 -> Z --(*2)--> Z -> Z/2Z -> 0`.
 * Applying `Hom_Z(-, Z/2Z)` gives `Bool --(b |-> xor b b)--> Bool`.
 * Since `xor b b = false` for ALL `b : Bool`:
 *   - `Ext^0_Z(Z/2Z, Z/2Z) = Σ (b : Bool), xor b b = false ≃ Bool`!
 *   - `Ext^1_Z(Z/2Z, Z/2Z) = Σ (c : Bool), (Π b : Bool, xor b b = false) ≃ Bool` (coboundaries = `{false}`!),
 *     with non-split Bockstein witness `intBocksteinNonsplitProof`!
 */
export declare const dStarZ2Z2Fn: Term;
export declare const boolXorSelfFalseProof: Term;
export declare const ext0Z2Z2Ty: Term;
/** Cokernel of `d* = 0 : Bool -> Bool` (`c` mod `im(d*) = {false}` is canonically `Bool`!). */
export declare const ext1Z2Z2CokerG: Term;
export declare const ext0Z2Z2EquivBoolTy: Term;
export declare const ext0Z2Z2EquivBoolProof: Term;
export declare const ext1Z2Z2EquivBoolTy: Term;
export declare const ext1Z2Z2EquivBoolProof: Term;
/**
 * **Concrete Recovery 2 (`Ext^1_Z(Z/2Z, Z) ≃ Bool` via Canonical Coset Representatives `IntMod2`, `0` axioms!)**:
 * Applying `Hom_Z(-, Z)` to `0 -> Z --(*2)--> Z -> Z/2Z -> 0` gives `Z --(*2)--> Z`:
 *   - `Ext^0_Z(Z/2Z, Z) = ker(*2 : Z -> Z) = {0} ≃ Unit`,
 *   - `Ext^1_Z(Z/2Z, Z) = Z / 2Z`!
 * Canonical `Z / 2Z` quotient type `IntMod2Canon := Σ (z : Int), (z = 0) + (z = 1)`
 * equipped with parity projection `intParityBool : Int -> Bool` vanishing on `2 * h` (`intParityMulTwoFalseProof`)
 * and `IntMod2Canon ≃ Bool`!
 */
export declare const natParityBoolFn: Term;
export declare const intParityBoolFn: Term;
/** Every coboundary `h * 2 : Int` has parity `false` (`0` mod `2`, `0` axioms!). */
export declare const intParityMulTwoFalseTy: Term;
export declare const intParityMulTwoFalseProof: Term;
export declare const intMod2CanonG: Term;
export declare const ext1Z2ZEquivBoolTy: Term;
export declare const ext1Z2ZEquivBoolProof: Term;
/**
 * **Concrete Recovery 3: Koszul `Ext^0_{k[x]}(k, k) ≃ k` & `Ext^1_{k[x]}(k, k) ≃ k` (`k = F_2` & `k = Q`, `0` axioms!)**:
 * Koszul resolution of `k = k[x]/(x)`: `0 -> k[x] --(*x)--> k[x] -> k -> 0`.
 * Since `x` acts by `0` on `k`, `d* : Hom_{k[x]}(k[x], k) -> Hom_{k[x]}(k[x], k)` is the zero map `_ => 0_k`!
 * For ANY field/set `(K, zeroK, isSetK)`:
 *   - `KoszulExt^0(K) = Σ (c : K), zeroK = zeroK ≃ K`
 *   - `KoszulExt^1(K) = K` (`≃ K`)!
 */
export declare const koszulSelfExt0EquivTy: Term;
export declare const koszulSelfExt0EquivProof: Term;
export declare const koszulF2xExt1EquivBoolTy: Term;
export declare const koszulF2xExt1EquivBoolProof: Term;
export declare const koszulQxExt1EquivRatTy: Term;
export declare const koszulQxExt1EquivRatProof: Term;
/** `NC-13b.1a`: `Susp(Empty) = Pushout(1 <- ∅ -> 1) ≃ Bool` (`S^0`, `0` axioms!). */
export declare const suspEmptyEquivBoolTy: Term;
export declare const suspEmptyEquivBoolProof: Term;
/** `NC-13b.1b`: `TypeEquiv(Bool, Unit) -> Empty` (`Pushout(1 <- ∅ -> 1) ≄ Pullback(1 -> 1 <- 1) = 1`!). */
export declare const boolNotEquivUnitTy: Term;
export declare const boolNotEquivUnitProof: Term;
/** `NC-13b.1c`: `(north =_{Susp Bool} north) ≃ Int` (`Ω_*(Σ_* S^0) ≃ Z`, `0` axioms via `ua`!). */
export declare const loopSuspBoolEquivIntTy: Term;
export declare const loopSuspBoolEquivIntProof: Term;
/** `NC-13b.1d`: `TypeEquiv(Bool, Int) -> Empty` (`0` axioms, 3-point pigeonhole on `0, 1, 2 : Int`!). */
export declare const boolNotEquivIntTy: Term;
export declare const boolNotEquivIntProof: Term;
/**
 * **`NC-13b.1e` (`pointedGrpdNotStableProof`, `0` axioms!)**:
 * `PointedGrpd 0` (pointed spaces / ∞-groupoids) is **NOT** a stable `(∞,1)`-category:
 * the unit `X -> Ω_*(Σ_* X)` fails to be an equivalence on `S^0 = (Bool, false)`,
 * since `fst(Ω_*(Σ_* S^0)) = (north =_{Susp Bool} north) ≃ Int` whereas `Bool ≄ Int`!
 */
export declare const pointedGrpdNotStableTy: Term;
export declare const pointedGrpdNotStableProof: Term;
export declare function installStableCategoriesAndExt(env: ElabEnv): ElabEnv;
export declare function ensureStableExtGlobals(): GlobalEnv;
