/**
 * Phase 4 Standard Library: Contextual Directed HIT `WalkingEnd`, Derived
 * `walkingIndSec` & `walkingRec`, `Code`, `encode`, `Rep(base)`, `power`,
 * 1-Token `walkingPowerSpiral`, `decode^d`, Directed Normalization Cell `ν_p`
 * (Milestone M1), and Full `Hom(WalkingEnd, base, base) ≃ Nat` + `IsSet` +
 * Directed Negative Consequences `loop != id`, `noLeftInverse`, `noRightInverse`,
 * `~IsIso(loop)` (Milestone M2).
 */
import { CatTerm, Term } from '../ast';
export declare const homBaseBaseCat: CatTerm;
export declare const homBaseBaseG: Term;
export declare const idWalkingBase: Term;
/** Iterate `walkingLoop` `k` times (`loop^k : Hom(WalkingEnd, base, base)`). */
export declare function walkingLoopPowLit(k: number): Term;
/**
 * Dependent section eliminator `walkingIndSec(level, D, baseObj, loopArrow) : Pi(WalkingEnd, D)`
 * derived purely from `walkingIndFuncd(Const(1), D, ...)` with ZERO extra kernel primitives!
 */
export declare function walkingIndSec(level: number, D: Term, baseObj: Term, loopArrow: Term): Term;
/**
 * Strict functor recursor `walkingRec(level, C, baseObj, loopEndo) : Functor(WalkingEnd, C)`
 * derived purely from `constSecToFun` + `walkingIndSec`!
 * Automatically satisfies outward spine homomorphism `rec(q o p) === rec(q) o rec(p)`!
 */
export declare function walkingRec(level: number, C: CatTerm, baseObj: Term, loopEndo: Term): Term;
/** `Path_map(succ) : Functor(Path(Nat), Path(Nat))` */
export declare const succPathFun: Term;
/**
 * Directed `Code : Functor(WalkingEnd, CatCart(0))` sending `base |-> Path(Nat)`
 * and `loop |-> Path_map(succ)`.
 */
export declare const walkingCodeCatd: Term;
/**
 * `walkingEncode(x, p) : Obj(Code[x])` transporting `0 : Nat` along `p : Hom(WalkingEnd, base, x)`.
 */
export declare function walkingEncode(x: Term, p: Term): Term;
/** Loop-space encoding function `walkingEncodeBase : Obj(Hom(WalkingEnd, base, base)) -> Nat`. */
export declare const walkingEncodeBase: Term;
/** Covariant represented family `Rep(base) = Hom(WalkingEnd, base, -) : Functor(WalkingEnd, CatCart(0))`. */
export declare const walkingRepBase: Term;
/** `walkingPower : Nat -> Obj(Hom(WalkingEnd, base, base))` iterating `walkingLoop`. */
export declare const walkingPower: Term;
/**
 * `walkingPowerFunc : Functor(Path(Nat), Hom(WalkingEnd, base, base))` :=
 *   `Core_incl(Hom(WalkingEnd, base, base)) o Path_map(walkingPower)`
 */
export declare const walkingPowerFunc: Term;
/**
 * **1-TOKEN SPIRAL COHERENCE**:
 * Thanks to semantic Core-inclusion naturality
 *   `Rep[loop] o Core_incl o Path_map(power) === Core_incl o Path_map(power) o Path_map(succ)`,
 * both endpoints convert JUDGMENTALLY, so `walkingPowerSpiral` is literally `idTransf('cart', ...)`!
 */
export declare const walkingPowerSpiral: Term;
/** Contextual HIT displayed decoder `walkingDecodeFuncd : Functord(Code, Rep(base))`! */
export declare const walkingDecodeFuncd: Term;
/**
 * Directed normalization 2-cell `walkingNormCell(x, p)`:
 *   `ν_p : Hom(Hom(WalkingEnd, base, x), p, decode_x[encode(x, p)])`
 * At `x = walkingBase`, `decode_base[encode(base, p)] === power(encode(base, p))` judgmentally!
 * Evaluates judgmentally to `id` on `id`, `loop`, `loop^2`, `loop^3`, ...!
 */
export declare function walkingNormCell(x: Term, p: Term): Term;
/** `IsDiscreteCat(Hom(WalkingEnd, base, base))` instantiated from `walkingIsOneCat`. */
export declare const walkingHomBaseDiscrete: Term;
/**
 * Roundtrip 1 (`walkingPowerEncodeRoundtrip`):
 *   `Pi (p : Obj(Hom(WalkingEnd, base, base))), walkingPower(walkingEncodeBase(p)) = p`
 */
export declare const walkingPowerEncodeRoundtripTy: Term;
export declare const walkingPowerEncodeRoundtripProof: Term;
/**
 * Roundtrip 2 (`walkingEncodePowerRoundtrip`):
 *   `Pi (n : Nat), walkingEncodeBase(walkingPower(n)) = n`
 * Notice the 1-line successor step `eqAp(succ, ih)` because
 * `encode(power(succ n)) === succ(encode(power(n)))` JUDGMENTALLY!
 */
export declare const walkingEncodePowerRoundtripTy: Term;
export declare const walkingEncodePowerRoundtripProof: Term;
/**
 * Full Equivalence Theorem (`walkingHomNatEquiv`):
 *   `TypeEquiv(Obj(Hom(WalkingEnd, base, base)), Nat)`
 */
export declare const walkingHomNatEquivTy: Term;
export declare const walkingHomNatEquivProof: Term;
/** `IsSetGrpd(Obj(Hom(WalkingEnd, base, base)))` directly from 1-categorical discreteness. */
export declare const walkingHomIsSetTy: Term;
export declare const walkingHomIsSetFromDimProof: Term;
/** `IsSetGrpd(Obj(Hom(WalkingEnd, base, base)))` transferred from `IsSetGrpd(Nat)` via `walkingHomNatEquiv`! */
export declare const walkingHomIsSetFromEquivProof: Term;
/** `walkingLoopNotIdentity : (walkingLoop = id_base) -> Empty` */
export declare const walkingLoopNotIdentityTy: Term;
export declare const walkingLoopNotIdentityProof: Term;
/**
 * `walkingLoopNoRightInverse : Pi (r : Hom(WalkingEnd, base, base)), (walkingLoop o r = id_base) -> Empty`
 * Uses judgmental `encode(walkingLoop o r) === succ(encode(r))`!
 */
export declare const walkingLoopNoRightInverseTy: Term;
export declare const walkingLoopNoRightInverseProof: Term;
/**
 * Commutation lemma `walkingPowerCommutesWithLoop : Pi (n : Nat), power(n) o loop = loop o power(n)`
 * (Notice that `(loop o power(k)) o loop === loop o (power(k) o loop)` holds judgmentally by spine associativity!)
 */
export declare const walkingPowerCommutesWithLoopProof: Term;
/**
 * `walkingLoopNoLeftInverse : Pi (l : Hom(WalkingEnd, base, base)), (l o walkingLoop = id_base) -> Empty`
 */
export declare const walkingLoopNoLeftInverseTy: Term;
export declare const walkingLoopNoLeftInverseProof: Term;
/**
 * `walkingLoopNotIso : IsIsoCell(WalkingEnd, base, base, walkingLoop) -> Empty`
 * Proves `WalkingEnd` is genuinely directed (not groupoidal)!
 */
export declare const walkingLoopNotIsoTy: Term;
export declare const walkingLoopNotIsoProof: Term;
