/**
 * Phase H5 Standard Library: Formal Exact Rings (`Int`, `F2Poly`, `Rat`, `QPoly`),
 * Constructive `FiniteFree(R)` / `PresentedMod(R)` Matrix & SNF/Homology Certificate
 * Types, and 0-Axiom Nonsplitness & Nonzero-Connecting-Morphism Proofs for BOTH
 * `0 -> Z --(*2)--> Z -> Z/2Z -> 0` and `0 -> k[x] --(*x)--> k[x] -> k[x]/(x) -> 0`
 * (`k = F_2` and `k = Q`) (`endash/src/stdlib/presented_modules_bridge.ts`).
 */
import { Term } from '../ast';
export declare const intCarrierG: Term;
export declare const intZeroTerm: Term;
export declare const intOneTerm: Term;
export declare const intTwoTerm: Term;
export declare const natAddFn: Term;
export declare const natMulFn: Term;
/** Exact signed difference `a - b : Int` for `a, b : Nat`. */
export declare const intOfNatSubFn: Term;
export declare const intNegFn: Term;
export declare const intAddFn: Term;
export declare const intSubFn: Term;
export declare const intMulFn: Term;
export declare function exactNatTerm(n: bigint): Term;
export declare function mkIntTerm(n: bigint): Term;
export declare const f2PolyCarrierG: Term;
export declare const f2PolyZeroTerm: Term;
export declare const f2PolyOneTerm: Term;
export declare const f2PolyXTerm: Term;
export declare const boolXorFn: Term;
export declare const boolAndFn: Term;
export declare const listIsEmptyBoolFn: (elemTy: Term) => Term;
/** Push `c : Bool` onto canonical `tail : F2Poly`, dropping `[false]` at end! */
export declare const f2ConsNormFn: Term;
export declare const f2PolyAddFn: Term;
export declare const f2PolyScaleFn: Term;
export declare const f2PolyMulFn: Term;
export declare const f2PolyConstTermFn: Term;
export declare const ratCarrierG: Term;
export declare const ratZeroTerm: Term;
export declare const ratOneTerm: Term;
export declare const natLeBoolFn: Term;
export declare const natSubTruncFn: Term;
export declare function natModFuelFnFrom(natLeBool: Term, natSubTrunc: Term): Term;
export declare const natModFuelFn: Term;
export declare function natDivFuelFnFrom(natLeBool: Term, natSubTrunc: Term): Term;
export declare const natDivFuelFn: Term;
export declare function natGcdFuelFnFrom(natModFuel: Term): Term;
export declare const natGcdFuelFn: Term;
export declare const intAbsNatFn: Term;
export declare const intIsZeroBoolFn: Term;
/** Evaluates to `0` on every closed `Nat`, and stays neutral (`n-nat-elim`) on any open variable! */
export declare const natZeroBarrierFn: Term;
/** Normalize `(num : Int, denPos : Nat)` (`denPos >= 1`) into canonical reduced `Rat = Int x Nat`. */
export declare function mkCanonicalRatFnFrom(natAdd: Term, natGcdFuel: Term, natDivFuel: Term): Term;
export declare const mkCanonicalRatFn: Term;
export declare function ratAddFnFrom(intAdd: Term, intMul: Term, natMul: Term, mkCanonicalRat: Term): Term;
export declare const ratAddFn: Term;
export declare function ratMulFnFrom(intMul: Term, natMul: Term, mkCanonicalRat: Term): Term;
export declare const ratMulFn: Term;
export declare const qPolyCarrierG: Term;
export declare const qPolyZeroTerm: Term;
export declare const qPolyOneTerm: Term;
export declare const qPolyXTerm: Term;
export declare const ratIsZeroBoolFn: Term;
export declare const qPolyConsNormFn: Term;
export declare function qPolyAddFnFrom(consNorm: Term, ratAdd: Term): Term;
export declare const qPolyAddFn: Term;
export declare function qPolyScaleFnFrom(consNorm: Term, ratMul: Term): Term;
export declare const qPolyScaleFn: Term;
export declare function qPolyMulFnFrom(polyAdd: Term, polyScale: Term, consNorm: Term): Term;
export declare const qPolyMulFn: Term;
export declare const qPolyConstTermFn: Term;
export declare const formalMatrixTy: (R: Term) => Term;
export declare function listNthDefaultFn(elemTy: Term, defaultVal: Term): Term;
export declare function vecDotFn(R: Term, zeroR: Term, addFn: Term, mulFn: Term): Term;
export declare function natRangeFn(): Term;
export declare function listMapFn(A: Term, B: Term): Term;
/**
 * Parametric kernel-evaluatable matrix multiplication:
 * `formalMatMul(R, zeroR, addFn, mulFn, pCols, A, B) : List (List R)`!
 */
export declare function formalMatMulTerm(R: Term, zeroR: Term, addFn: Term, mulFn: Term, pCols: Term, A: Term, B: Term): Term;
export declare const natEqBoolFn: Term;
export declare function formalIdentityMatrixTerm(R: Term, zeroR: Term, oneR: Term, n: Term): Term;
/**
 * Formal LCF SNF Certificate Proposition in `endash`:
 *   `Σ U UInv V VInv, (U*UInv = I_m) × (UInv*U = I_m) × (V*VInv = I_n) × (VInv*V = I_n) × ((U*M)*V = D)`!
 */
export declare function formalBasisChangeTypeG(R: Term, zeroR: Term, oneR: Term, addFn: Term, mulFn: Term, m: number, n: number, M: Term, D: Term): Term;
/**
 * **Theorem `intBocksteinDeltaNonzeroProof` (`0` axioms)**:
 * `Π (h : Int), (1 = 2 * h) -> Empty`!
 * Certifies that `[1] != [0]` in `Z / 2Z`, hence the connecting map `delta_1 = id_{Z/2Z} != 0`!
 */
export declare const intBocksteinDeltaNonzeroTy: Term;
/** Parity predicate `isOddIntBool(x : Int) : Bool` (`1` is `true`, `2 * h` is `false` for ALL `h : Int`!). */
export declare const natIsOddBoolFn: Term;
export declare const intOneNotMulTwoRightTy: Term;
export declare const intOneNotMulTwoRightProof: Term;
/**
 * **Theorem `intBocksteinNonsplitProof` (`0` axioms)**:
 * Refutes ANY Z-module section `(s, h : Int)` of `p : Z ->> Z/2Z`:
 *   `Π (s : Int) (h : Int), ((s * 2 = 0) × (s = 1 + h * 2)) -> Empty`!
 * Proof:
 *   - Case `s = inl 0`: `0 = 1 + h * 2`!
 *     - Subcase `h = inl k`: `1 + k * 2 = inl (succ (k * 2))` != `inl 0`!
 *     - Subcase `h = inr 0`: `1 + (-2) = inr 0` != `inl 0`!
 *     - Subcase `h = inr (succ k)`: `1 + (-(2 + (k+1)*2)) = inr (succ ...)` != `inl 0`!
 *   - Case `s = inl (succ k)`: `s * 2 = inl (succ (succ ...))` != `inl 0`!
 *   - Case `s = inr k`: `s * 2 = inr (succ ...)` != `inl 0`!
 */
export declare const intBocksteinNonsplitTy: Term;
export declare const intBocksteinNonsplitProof: Term;
/**
 * **Theorem `f2PolyDeltaNonzeroProof` & `f2PolyNonsplitProof` (`0` axioms)**:
 *   1. `Π (h : F2[x]), (1 = h * x) -> Empty` (`constTerm(1) = true != false = constTerm(h * x)`!)
 *      Note: in `f2PolyMulFn(x, h)`, `x = [false, true]` has `hp = false`, so `f2PolyMulFn(x, h)`
 *      evaluates judgmentally on OPEN `h` to `f2PolyAdd(0, f2ConsNorm(false, f2PolyAdd(h, 0)))`!
 *      Even simpler: `f2ShiftX(h) = f2ConsNorm(false, h)` IS multiplication by `x` on canonical `h`,
 *      AND `f2PolyMulFn(f2PolyXTerm, h)`: let's check `f2PolyConstTermFn(f2ConsNorm(false, t))`:
 *      split on `t` (`nil` -> `constTerm(nil) = false`, `cons _ _` -> `constTerm(cons false _) = false`)!
 */
export declare const f2MulXFn: Term;
export declare const f2PolyDeltaNonzeroTy: Term;
export declare const f2PolyDeltaNonzeroProof: Term;
/**
 * **Theorem `f2PolyNonsplitProof` (`0` axioms)**:
 * Refutes ANY `F_2[x]`-linear section `(s, h : F_2[x])` of `p : F_2[x] ->> F_2[x]/(x)`:
 *   `Π (s : F_2[x]) (h : F_2[x]), ((x * s = 0) × (s = 1 + x * h)) -> Empty`!
 */
export declare const f2PolyNonsplitTy: Term;
export declare const f2PolyNonsplitProof: Term;
/**
 * **Theorem `qPolyDeltaNonzeroProof` & `qPolyNonsplitProof` (`0` axioms, Chapter 31 Q[x]!)**:
 *   1. `Π (h : Q[x]), (1 = x * h) -> Empty`
 *   2. `Π (s : Q[x]) (h : Q[x]), ((x * s = 0) × (s = 1 + x * h)) -> Empty`!
 */
export declare const qMulXFn: Term;
export declare const qPolyDeltaNonzeroTy: Term;
export declare const qPolyDeltaNonzeroProof: Term;
export declare function qPolyNonsplitTyFrom(polyAdd: Term, mulX?: Term): Term;
export declare function qPolyNonsplitProofFrom(polyAdd: Term, mulX?: Term): Term;
export declare const qPolyNonsplitProof: Term;
