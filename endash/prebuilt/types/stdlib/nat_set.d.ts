/**
 * Phase 3 Standard Library: `Nat` Disjointness (`0 != succ n`), `succ` Injectivity,
 * and `IsSetGrpd(Nat)` proved purely in `endash`'s intensional MLTT via large
 * elimination (`Grpd(0) : Grpd(1)`).
 */
import { Term } from '../ast';
export declare const succMapG: Term;
export declare const natPredMapG: Term;
/** `NatZeroCode : Nat -> Grpd(0)` sending `0 |-> Unit`, `succ _ |-> Empty`. */
export declare const natZeroCodeG: Term;
/** Theorem `natZeroNeqSucc : Pi (n : Nat), (0 = succ n) -> Empty` */
export declare const natZeroNeqSuccTy: Term;
export declare const natZeroNeqSuccProof: Term;
/** Theorem `natSuccInj : Pi (m n : Nat), (succ m = succ n) -> (m = n)` */
export declare const natSuccInjTy: Term;
export declare const natSuccInjProof: Term;
/**
 * Symmetric observational equality family `natEqCode : Nat -> Nat -> Grpd(0)`:
 *   `natEqCode(0, 0) = Unit`
 *   `natEqCode(0, succ _) = Empty`
 *   `natEqCode(succ _, 0) = Empty`
 *   `natEqCode(succ m, succ n) = natEqCode(m, n)`
 */
export declare const natEqCodeG: Term;
/** `natEqCodeRefl : Pi (m : Nat), natEqCode m m` */
export declare const natEqCodeReflProof: Term;
/** `natEncodeEq : Pi (m n : Nat), (m = n) -> natEqCode m n` */
export declare const natEncodeEqProof: Term;
/** `natDecodeEq : Pi (m n : Nat), natEqCode m n -> (m = n)` */
export declare const natDecodeEqProof: Term;
/** `natDecodeRefl : Pi (m : Nat), natDecodeEq m m (natEqCodeRefl m) = refl m` */
export declare const natDecodeReflProof: Term;
/** `natDecodeEncode : Pi (m n : Nat) (p : m = n), natDecodeEq m n (natEncodeEq m n p) = p` */
export declare const natDecodeEncodeProof: Term;
export declare const natEqCodeIsPropProof: Term;
/** Theorem `natIsSetProof : IsSetGrpd(Nat)`! */
export declare const natIsSetTy: Term;
export declare const natIsSetProof: Term;
export declare const natIsSetFromUnit: (unitProof: Term) => Term;
