/**
 * Phase 4 Standard Library: Contextual Directed HIT `WalkingEnd`, Derived
 * `walkingIndSec` & `walkingRec`, `Code`, `encode`, `Rep(base)`, `power`,
 * 1-Token `walkingPowerSpiral`, `decode^d`, Directed Normalization Cell `ν_p`
 * (Milestone M1), and Full `Hom(WalkingEnd, base, base) ≃ Nat` + `IsSet` +
 * Directed Negative Consequences `loop != id`, `noLeftInverse`, `noRightInverse`,
 * `~IsIso(loop)` (Milestone M2).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  cartCat,
  catAsTerm,
  catCart,
  compCell,
  compFun,
  constCatFam,
  constFun,
  constSecToFun,
  constTransf,
  coreInclFun,
  emptyG,
  eqAp,
  eqG,
  eqSym,
  eqTrans,
  fapp0,
  fappCell,
  fibreCat,
  fstG,
  homCat,
  homRepFun,
  idCell,
  idTransf,
  lamFun,
  lamG,
  natElim,
  natG,
  natLit,
  objGrpd,
  pathCat,
  pathMapFun,
  piG,
  refl,
  sndG,
  succ,
  tapp0,
  terminalCat,
  tlaxity,
  walkingBase,
  walkingEndCat,
  walkingIndFuncd,
  walkingIsOneCat,
  walkingLoop,
  zero,
} from '../../prebuilt/types/builders';
import {
  homToPath,
  isIsoCellG,
  isSetFromInverseData,
  isSetGrpdG,
  mkInverseData,
  inverseDataG,
} from './equiv';
import { natIsSetProof, natZeroNeqSuccProof, succMapG } from './nat_set';

export const homBaseBaseCat: CatTerm = homCat(walkingEndCat, walkingBase, walkingBase);
export const homBaseBaseG: Term = objGrpd(homBaseBaseCat);
export const idWalkingBase: Term = idCell(walkingEndCat, walkingBase);

/** Iterate `walkingLoop` `k` times (`loop^k : Hom(WalkingEnd, base, base)`). */
export function walkingLoopPowLit(k: number): Term {
  let acc: Term = idWalkingBase;
  for (let i = 0; i < k; i++) {
    acc = compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, walkingLoop, acc);
  }
  return acc;
}

// ============================================================================
// 1. Derived Section Induction (`walkingIndSec`) & Strict Recursor (`walkingRec`)
// ============================================================================

/**
 * Dependent section eliminator `walkingIndSec(level, D, baseObj, loopArrow) : Pi(WalkingEnd, D)`
 * derived purely from `walkingIndFuncd(Const(1), D, ...)` with ZERO extra kernel primitives!
 */
export function walkingIndSec(
  level: number,
  D: Term,
  baseObj: Term,
  loopArrow: Term,
): Term {
  const const1 = constCatFam(level, walkingEndCat, terminalCat);
  const D0 = fibreCat(level, walkingEndCat, D, walkingBase);
  const Dl = fappCell(walkingEndCat, catCart(level), D, walkingBase, walkingBase, walkingLoop);
  const u = constFun(terminalCat, D0, baseObj);
  const sigma = constTransf(
    'cart',
    terminalCat,
    D0,
    fapp0(D0, D0, Dl, baseObj),
    baseObj,
    loopArrow,
  );
  return walkingIndFuncd(level, const1, D, u, sigma);
}

/**
 * Strict functor recursor `walkingRec(level, C, baseObj, loopEndo) : Functor(WalkingEnd, C)`
 * derived purely from `constSecToFun` + `walkingIndSec`!
 * Automatically satisfies outward spine homomorphism `rec(q o p) === rec(q) o rec(p)`!
 */
export function walkingRec(
  level: number,
  C: CatTerm,
  baseObj: Term,
  loopEndo: Term,
): Term {
  const constC = constCatFam(level, walkingEndCat, C);
  const sec = walkingIndSec(level, constC, baseObj, loopEndo);
  return constSecToFun(level, walkingEndCat, C, sec);
}

// ============================================================================
// 2. Milestone M1: `Code`, `encode`, `Rep(base)`, `power`, 1-Token `spiral`, `decode^d`, `ν_p`
// ============================================================================

/** `Path_map(succ) : Functor(Path(Nat), Path(Nat))` */
export const succPathFun: Term = pathMapFun(natG, natG, succMapG);

/**
 * Directed `Code : Functor(WalkingEnd, CatCart(0))` sending `base |-> Path(Nat)`
 * and `loop |-> Path_map(succ)`.
 */
export const walkingCodeCatd: Term = walkingRec(
  1,
  catCart(0),
  catAsTerm(pathCat(natG)),
  succPathFun,
);

/**
 * `walkingEncode(x, p) : Obj(Code[x])` transporting `0 : Nat` along `p : Hom(WalkingEnd, base, x)`.
 */
export function walkingEncode(x: Term, p: Term): Term {
  const codeX = fibreCat(0, walkingEndCat, walkingCodeCatd, x);
  const codeP = fappCell(walkingEndCat, catCart(0), walkingCodeCatd, walkingBase, x, p);
  return fapp0(pathCat(natG), codeX, codeP, zero);
}

/** Loop-space encoding function `walkingEncodeBase : Obj(Hom(WalkingEnd, base, base)) -> Nat`. */
export const walkingEncodeBase: Term = lamG('p', homBaseBaseG, (p) =>
  walkingEncode(walkingBase, p),
);

/** Covariant represented family `Rep(base) = Hom(WalkingEnd, base, -) : Functor(WalkingEnd, CatCart(0))`. */
export const walkingRepBase: Term = homRepFun(0, walkingEndCat, walkingBase);

/** `walkingPower : Nat -> Obj(Hom(WalkingEnd, base, base))` iterating `walkingLoop`. */
export const walkingPower: Term = lamG('n', natG, (n) =>
  natElim(
    'k',
    () => homBaseBaseG,
    idWalkingBase,
    ['_k', 'ih'],
    (_k, ih) => compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, walkingLoop, ih),
    n,
  ),
);

/**
 * `walkingPowerFunc : Functor(Path(Nat), Hom(WalkingEnd, base, base))` :=
 *   `Core_incl(Hom(WalkingEnd, base, base)) o Path_map(walkingPower)`
 */
export const walkingPowerFunc: Term = compFun(
  pathCat(natG),
  pathCat(homBaseBaseG),
  homBaseBaseCat,
  coreInclFun(homBaseBaseCat),
  pathMapFun(natG, homBaseBaseG, walkingPower),
);

/**
 * **1-TOKEN SPIRAL COHERENCE**:
 * Thanks to semantic Core-inclusion naturality
 *   `Rep[loop] o Core_incl o Path_map(power) === Core_incl o Path_map(power) o Path_map(succ)`,
 * both endpoints convert JUDGMENTALLY, so `walkingPowerSpiral` is literally `idTransf('cart', ...)`!
 */
export const walkingPowerSpiral: Term = (() => {
  const repLoop = fappCell(
    walkingEndCat,
    catCart(0),
    walkingRepBase,
    walkingBase,
    walkingBase,
    walkingLoop,
  );
  return idTransf(
    'cart',
    pathCat(natG),
    homBaseBaseCat,
    compFun(pathCat(natG), homBaseBaseCat, homBaseBaseCat, repLoop, walkingPowerFunc),
  );
})();

/** Contextual HIT displayed decoder `walkingDecodeFuncd : Functord(Code, Rep(base))`! */
export const walkingDecodeFuncd: Term = walkingIndFuncd(
  0,
  walkingCodeCatd,
  walkingRepBase,
  walkingPowerFunc,
  walkingPowerSpiral,
);

/**
 * Directed normalization 2-cell `walkingNormCell(x, p)`:
 *   `ν_p : Hom(Hom(WalkingEnd, base, x), p, decode_x[encode(x, p)])`
 * At `x = walkingBase`, `decode_base[encode(base, p)] === power(encode(base, p))` judgmentally!
 * Evaluates judgmentally to `id` on `id`, `loop`, `loop^2`, `loop^3`, ...!
 */
export function walkingNormCell(x: Term, p: Term): Term {
  const homBX = homCat(walkingEndCat, walkingBase, x);
  const codeX = fibreCat(0, walkingEndCat, walkingCodeCatd, x);
  const repX = fibreCat(0, walkingEndCat, walkingRepBase, x);
  const lax = tlaxity(
    'lax',
    walkingEndCat,
    catCart(0),
    walkingCodeCatd,
    walkingRepBase,
    walkingDecodeFuncd,
    walkingBase,
    x,
  );
  const lhsFun = lamFun('u', homBX, cartCat(pathCat(natG), repX), (u) =>
    compFun(
      pathCat(natG),
      homBaseBaseCat,
      repX,
      fappCell(walkingEndCat, catCart(0), walkingRepBase, walkingBase, x, u),
      walkingPowerFunc,
    ),
  );
  const rhsFun = lamFun('u', homBX, cartCat(pathCat(natG), repX), (u) =>
    compFun(
      pathCat(natG),
      codeX,
      repX,
      tapp0(
        'lax',
        walkingEndCat,
        catCart(0),
        walkingCodeCatd,
        walkingRepBase,
        walkingDecodeFuncd,
        x,
      ),
      fappCell(walkingEndCat, catCart(0), walkingCodeCatd, walkingBase, x, u),
    ),
  );
  const strictTransfAtP = tapp0(
    'lax',
    homBX,
    cartCat(pathCat(natG), repX),
    lhsFun,
    rhsFun,
    lax,
    p,
  );
  const srcF = compFun(
    pathCat(natG),
    homBaseBaseCat,
    repX,
    fappCell(walkingEndCat, catCart(0), walkingRepBase, walkingBase, x, p),
    walkingPowerFunc,
  );
  const dstF = compFun(
    pathCat(natG),
    codeX,
    repX,
    tapp0(
      'lax',
      walkingEndCat,
      catCart(0),
      walkingCodeCatd,
      walkingRepBase,
      walkingDecodeFuncd,
      x,
    ),
    fappCell(walkingEndCat, catCart(0), walkingCodeCatd, walkingBase, x, p),
  );
  return tapp0('cart', pathCat(natG), repX, srcF, dstF, strictTransfAtP, zero);
}

// ============================================================================
// 3. Milestone M2: Full `Hom(WalkingEnd, base, base) ≃ Nat` + `IsSet` + Negative Laws
// ============================================================================

/** `IsDiscreteCat(Hom(WalkingEnd, base, base))` instantiated from `walkingIsOneCat`. */
export const walkingHomBaseDiscrete: Term = appG(walkingIsOneCat, walkingBase, walkingBase);

/**
 * Roundtrip 1 (`walkingPowerEncodeRoundtrip`):
 *   `Pi (p : Obj(Hom(WalkingEnd, base, base))), walkingPower(walkingEncodeBase(p)) = p`
 */
export const walkingPowerEncodeRoundtripTy: Term = piG('p', homBaseBaseG, (p) =>
  eqG(homBaseBaseG, appG(walkingPower, appG(walkingEncodeBase, p)), p),
);

export const walkingPowerEncodeRoundtripProof: Term = lamG('p', homBaseBaseG, (p) => {
  const target = appG(walkingPower, appG(walkingEncodeBase, p));
  const pToPow = homToPath(
    homBaseBaseCat,
    walkingHomBaseDiscrete,
    p,
    target,
    walkingNormCell(walkingBase, p),
  );
  return eqSym(homBaseBaseG, p, target, pToPow);
});

/**
 * Roundtrip 2 (`walkingEncodePowerRoundtrip`):
 *   `Pi (n : Nat), walkingEncodeBase(walkingPower(n)) = n`
 * Notice the 1-line successor step `eqAp(succ, ih)` because
 * `encode(power(succ n)) === succ(encode(power(n)))` JUDGMENTALLY!
 */
export const walkingEncodePowerRoundtripTy: Term = piG('n', natG, (n) =>
  eqG(natG, appG(walkingEncodeBase, appG(walkingPower, n)), n),
);

export const walkingEncodePowerRoundtripProof: Term = lamG('n', natG, (n) =>
  natElim(
    'k',
    (k) => eqG(natG, appG(walkingEncodeBase, appG(walkingPower, k)), k),
    refl(natG, zero),
    ['k', 'ih'],
    (k, ih) =>
      eqAp(
        natG,
        natG,
        succMapG,
        appG(walkingEncodeBase, appG(walkingPower, k)),
        k,
        ih,
      ),
    n,
  ),
);

/**
 * Full Equivalence Theorem (`walkingHomNatEquiv`):
 *   `TypeEquiv(Obj(Hom(WalkingEnd, base, base)), Nat)`
 */
export const walkingHomNatEquivTy: Term = inverseDataG(homBaseBaseG, natG);

export const walkingHomNatEquivProof: Term = mkInverseData(
  homBaseBaseG,
  natG,
  walkingEncodeBase,
  walkingPower,
  walkingPowerEncodeRoundtripProof,
  walkingEncodePowerRoundtripProof,
);

/** `IsSetGrpd(Obj(Hom(WalkingEnd, base, base)))` directly from 1-categorical discreteness. */
export const walkingHomIsSetTy: Term = isSetGrpdG(homBaseBaseG);
export const walkingHomIsSetFromDimProof: Term = fstG(walkingHomBaseDiscrete);

/** `IsSetGrpd(Obj(Hom(WalkingEnd, base, base)))` transferred from `IsSetGrpd(Nat)` via `walkingHomNatEquiv`! */
export const walkingHomIsSetFromEquivProof: Term = isSetFromInverseData(
  homBaseBaseG,
  natG,
  walkingHomNatEquivProof,
  natIsSetProof,
);

// ============================================================================
// 4. Directed Negative Consequences (`NC-6`)
// ============================================================================

/** `walkingLoopNotIdentity : (walkingLoop = id_base) -> Empty` */
export const walkingLoopNotIdentityTy: Term = arrG(
  eqG(homBaseBaseG, walkingLoop, idWalkingBase),
  emptyG,
);

export const walkingLoopNotIdentityProof: Term = lamG(
  'eq',
  eqG(homBaseBaseG, walkingLoop, idWalkingBase),
  (eq) => {
    const oneEqZero = eqAp(
      homBaseBaseG,
      natG,
      walkingEncodeBase,
      walkingLoop,
      idWalkingBase,
      eq,
    );
    return appG(natZeroNeqSuccProof, zero, eqSym(natG, natLit(1), zero, oneEqZero));
  },
);

/**
 * `walkingLoopNoRightInverse : Pi (r : Hom(WalkingEnd, base, base)), (walkingLoop o r = id_base) -> Empty`
 * Uses judgmental `encode(walkingLoop o r) === succ(encode(r))`!
 */
export const walkingLoopNoRightInverseTy: Term = piG('r', homBaseBaseG, (r) =>
  arrG(
    eqG(
      homBaseBaseG,
      compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, walkingLoop, r),
      idWalkingBase,
    ),
    emptyG,
  ),
);

export const walkingLoopNoRightInverseProof: Term = lamG('r', homBaseBaseG, (r) =>
  lamG(
    'eq',
    eqG(
      homBaseBaseG,
      compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, walkingLoop, r),
      idWalkingBase,
    ),
    (eq) => {
      const lr = compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, walkingLoop, r);
      const encR = appG(walkingEncodeBase, r);
      const succEqZero = eqAp(
        homBaseBaseG,
        natG,
        walkingEncodeBase,
        lr,
        idWalkingBase,
        eq,
      );
      return appG(natZeroNeqSuccProof, encR, eqSym(natG, succ(encR), zero, succEqZero));
    },
  ),
);

/**
 * Commutation lemma `walkingPowerCommutesWithLoop : Pi (n : Nat), power(n) o loop = loop o power(n)`
 * (Notice that `(loop o power(k)) o loop === loop o (power(k) o loop)` holds judgmentally by spine associativity!)
 */
export const walkingPowerCommutesWithLoopProof: Term = lamG('n', natG, (n) =>
  natElim(
    'k',
    (k) =>
      eqG(
        homBaseBaseG,
        compCell(
          walkingEndCat,
          walkingBase,
          walkingBase,
          walkingBase,
           appG(walkingPower, k),
          walkingLoop,
        ),
        compCell(
          walkingEndCat,
          walkingBase,
          walkingBase,
          walkingBase,
          walkingLoop,
          appG(walkingPower, k),
        ),
      ),
    refl(homBaseBaseG, walkingLoop),
    ['k', 'ih'],
    (k, ih) => {
      const postLoop = lamG('u', homBaseBaseG, (u) =>
        compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, walkingLoop, u),
      );
      return eqAp(
        homBaseBaseG,
        homBaseBaseG,
        postLoop,
        compCell(
          walkingEndCat,
          walkingBase,
          walkingBase,
          walkingBase,
          appG(walkingPower, k),
          walkingLoop,
        ),
        compCell(
          walkingEndCat,
          walkingBase,
          walkingBase,
          walkingBase,
          walkingLoop,
          appG(walkingPower, k),
        ),
        ih,
      );
    },
    n,
  ),
);

/**
 * `walkingLoopNoLeftInverse : Pi (l : Hom(WalkingEnd, base, base)), (l o walkingLoop = id_base) -> Empty`
 */
export const walkingLoopNoLeftInverseTy: Term = piG('l', homBaseBaseG, (l) =>
  arrG(
    eqG(
      homBaseBaseG,
      compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, l, walkingLoop),
      idWalkingBase,
    ),
    emptyG,
  ),
);

export const walkingLoopNoLeftInverseProof: Term = lamG('l', homBaseBaseG, (l) =>
  lamG(
    'eq',
    eqG(
      homBaseBaseG,
      compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, l, walkingLoop),
      idWalkingBase,
    ),
    (eq) => {
      const k = appG(walkingEncodeBase, l);
      const pk = appG(walkingPower, k);
      const preLoop = lamG('u', homBaseBaseG, (u) =>
        compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, u, walkingLoop),
      );
      // pk o loop = l o loop
      const pkLoopEqLLoop = eqAp(
        homBaseBaseG,
        homBaseBaseG,
        preLoop,
        pk,
        l,
        appG(walkingPowerEncodeRoundtripProof, l),
      );
      // pk o loop = id_base
      const pkLoopEqId = eqTrans(
        homBaseBaseG,
        compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, pk, walkingLoop),
        compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, l, walkingLoop),
        idWalkingBase,
        eq,
        pkLoopEqLLoop,
      );
      // loop o pk = pk o loop
      const loopPkEqPkLoop = eqSym(
        homBaseBaseG,
        compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, pk, walkingLoop),
        compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, walkingLoop, pk),
        appG(walkingPowerCommutesWithLoopProof, k),
      );
      // loop o pk = id_base
      const loopPkEqId = eqTrans(
        homBaseBaseG,
        compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, walkingLoop, pk),
        compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, pk, walkingLoop),
        idWalkingBase,
        pkLoopEqId,
        loopPkEqPkLoop,
      );
      return appG(walkingLoopNoRightInverseProof, pk, loopPkEqId);
    },
  ),
);

/**
 * `walkingLoopNotIso : IsIsoCell(WalkingEnd, base, base, walkingLoop) -> Empty`
 * Proves `WalkingEnd` is genuinely directed (not groupoidal)!
 */
export const walkingLoopNotIsoTy: Term = arrG(
  isIsoCellG(walkingEndCat, walkingBase, walkingBase, walkingLoop),
  emptyG,
);

export const walkingLoopNotIsoProof: Term = lamG(
  'iso',
  isIsoCellG(walkingEndCat, walkingBase, walkingBase, walkingLoop),
  (iso) => {
    const g = fstG(iso);
    const rightInv = sndG(sndG(iso)); // loop o g = id_base
    return appG(walkingLoopNoRightInverseProof, g, rightInv);
  },
);
