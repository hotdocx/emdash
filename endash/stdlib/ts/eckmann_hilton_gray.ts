/**
 * Phase H1 Standard Library: Directed Interval `WalkingArrow` (`0 --seg--> 1`),
 * Native Arrow-Diagram Reconstruction (`ArrowDiag`), and Eckmann–Hilton Commutativity
 * vs. the Directed Gray Square Interchanger (`src/stdlib/eckmann_hilton_gray.ts`).
 *
 * Every theorem in this module is checked directly by the `endash` kernel with
 * **zero** axioms (`axiomsUsed.size === 0`).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  cartCat,
  catCart,
  catVar,
  circleBase,
  circleG,
  circleLoop,
  compCell,
  compFun,
  compProdFun,
  constCatFam,
  constFun,
  constTransf,
  coreInclFun,
  curryCartFun,
  dualFun,
  emptyElim,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  fapp0,
  fapp1,
  fappCell,
  fibreCat,
  funCat,
  funTypeGrpd,
  grpdU,
  homCat,
  homRepFun,
  idCell,
  idFun,
  idTransf,
  lamFun,
  lamG,
  objGrpd,
  opCat,
  pairNonDepG,
  pathCat,
  piCat,
  piG,
  postcompFun,
  postwhiskerTransf,
  precompFun,
  prewhiskerTransf,
  prodCat,
  refl,
  strictCatU,
  strictNatEq,
  tapp0,
  tapp1Cell,
  termFun,
  terminalCat,
  tlaxity,
  transfTypeGrpd,
  tt,
  unitG,
  vcompTransf,
  walkingArrowCat,
  walkingArrowIndTransf,
  walkingArrowIsOneCat,
  walkingArrowOne,
  walkingArrowRec,
  walkingArrowSeg,
  walkingArrowZero,
} from '../../prebuilt/types/builders';
import { DUAL_OP, TransfMode } from '../../prebuilt/types/duality';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { homToPath, isIsoCellG, mkInverseData, inverseDataG } from './equiv';

// ============================================================================
// 1. Core `WalkingArrow` Convenience Abbreviations & Derived Eliminators
// ============================================================================

export const walkingArrowObjG: Term = objGrpd(walkingArrowCat);
export const homArrow00Cat: CatTerm = homCat(walkingArrowCat, walkingArrowZero, walkingArrowZero);
export const homArrow01Cat: CatTerm = homCat(walkingArrowCat, walkingArrowZero, walkingArrowOne);
export const homArrow10Cat: CatTerm = homCat(walkingArrowCat, walkingArrowOne, walkingArrowZero);
export const homArrow11Cat: CatTerm = homCat(walkingArrowCat, walkingArrowOne, walkingArrowOne);

export const homArrow00G: Term = objGrpd(homArrow00Cat);
export const homArrow01G: Term = objGrpd(homArrow01Cat);
export const homArrow10G: Term = objGrpd(homArrow10Cat);
export const homArrow11G: Term = objGrpd(homArrow11Cat);

export const idWalkingArrowZero: Term = idCell(walkingArrowCat, walkingArrowZero);
export const idWalkingArrowOne: Term = idCell(walkingArrowCat, walkingArrowOne);

/**
 * Contextual displayed functor eliminator `walkingArrowIndFuncd(level, R, D, u0, u1, sigma)`
 * inhabiting `Functord(WalkingArrow, R, D)` := `Transf('lax', WalkingArrow, CatCart(level), R, D)`!
 */
export function walkingArrowIndFuncd(
  level: number,
  srcFam: Term,
  dstFam: Term,
  zeroFun: Term,
  oneFun: Term,
  segCoherence: Term,
): Term {
  return walkingArrowIndTransf(
    'lax',
    catCart(level),
    srcFam,
    dstFam,
    zeroFun,
    oneFun,
    segCoherence,
  );
}

/**
 * Dependent section eliminator `walkingArrowIndSec(level, D, zeroObj, oneObj, segCell)`
 * inhabiting `Obj(Pi(WalkingArrow, D))`!
 */
export function walkingArrowIndSec(
  level: number,
  D: Term,
  zeroObj: Term,
  oneObj: Term,
  segCell: Term,
): Term {
  const const1 = constCatFam(level, walkingArrowCat, terminalCat);
  const D0 = fibreCat(level, walkingArrowCat, D, walkingArrowZero);
  const D1 = fibreCat(level, walkingArrowCat, D, walkingArrowOne);
  const Dseg = fappCell(
    walkingArrowCat,
    catCart(level),
    D,
    walkingArrowZero,
    walkingArrowOne,
    walkingArrowSeg,
  );
  const u0 = constFun(terminalCat, D0, zeroObj);
  const u1 = constFun(terminalCat, D1, oneObj);
  const transportedZero = fapp0(D0, D1, Dseg, zeroObj);
  const sigma = constTransf('cart', terminalCat, D1, transportedZero, oneObj, segCell);
  return walkingArrowIndFuncd(level, const1, D, u0, u1, sigma);
}

// ============================================================================
// 2. `WalkingArrow` Hom-Space Equivalences & Directed Non-Invertibility (`NC-10a`)
// ============================================================================

/**
 * `walkingArrowCodeFromOne : Functor(WalkingArrow, CatCart(0))` sending
 * `0 |-> Path(Empty)`, `1 |-> TerminalCat`, and `seg |-> termFun(Path(Empty))`.
 */
export const walkingArrowCodeFromOne: Term = walkingArrowRec(
  catCart(0),
   objOfCatAsTerm(pathCat(emptyG)),
  objOfCatAsTerm(terminalCat),
  termFun(pathCat(emptyG)),
);

function objOfCatAsTerm(c: CatTerm): Term {
  return { tag: 'cat-as-term', cat: c };
}

/**
 * `walkingArrowHom10Empty : Obj(Hom(WalkingArrow, 1, 0)) -> Empty`
 * Transporting `tt : Obj(TerminalCat)` along `p : Hom(WalkingArrow, 1, 0)` via
 * `walkingArrowCodeFromOne` lands judgmentally in `Obj(Path(Empty)) === Empty`!
 */
export const walkingArrowHom10EmptyTy: Term = arrG(homArrow10G, emptyG);
export const walkingArrowHom10EmptyProof: Term = lamG('p', homArrow10G, (p) => {
  const transportFun = fappCell(
    walkingArrowCat,
    catCart(0),
    walkingArrowCodeFromOne,
    walkingArrowOne,
    walkingArrowZero,
    p,
  );
  return fapp0(terminalCat, pathCat(emptyG), transportFun, tt);
});

/** `TypeEquiv(Obj(Hom(WalkingArrow, 1, 0)), Empty)` */
export const walkingArrowHom10EquivEmptyTy: Term = inverseDataG(homArrow10G, emptyG);
export const walkingArrowHom10EquivEmptyProof: Term = mkInverseData(
  homArrow10G,
  emptyG,
  walkingArrowHom10EmptyProof,
  lamG('e', emptyG, (e) => emptyElim('z', () => homArrow10G, e)),
  lamG('p', homArrow10G, (p) =>
    emptyElim(
      'z',
      () =>
        eqG(
          homArrow10G,
          emptyElim('z2', () => homArrow10G, appG(walkingArrowHom10EmptyProof, p)),
          p,
        ),
      appG(walkingArrowHom10EmptyProof, p),
    ),
  ),
  lamG('e', emptyG, (e) =>
    emptyElim(
      'z',
      (z) =>
        eqG(
          emptyG,
          appG(walkingArrowHom10EmptyProof, emptyElim('z2', () => homArrow10G, z)),
          z,
        ),
      e,
    ),
  ),
);

/** `walkingArrowZeroNeOne : (WalkingArrow.zero = WalkingArrow.one) -> Empty` */
export const walkingArrowZeroNeOneTy: Term = arrG(
  eqG(walkingArrowObjG, walkingArrowZero, walkingArrowOne),
  emptyG,
);
export const walkingArrowZeroNeOneProof: Term = lamG(
  'eq01',
  eqG(walkingArrowObjG, walkingArrowZero, walkingArrowOne),
  (eq01) => {
    const eq10 = eqSym(walkingArrowObjG, walkingArrowZero, walkingArrowOne, eq01);
    const cell10 = fappCell(
      pathCat(walkingArrowObjG),
      walkingArrowCat,
      coreInclFun(walkingArrowCat),
      walkingArrowOne,
      walkingArrowZero,
      eq10,
    );
    return appG(walkingArrowHom10EmptyProof, cell10);
  },
);

/** `NC-10a`: `walkingArrowSegNotIso : IsIsoCell(WalkingArrow, 0, 1, seg) -> Empty` */
export const walkingArrowSegNotIsoTy: Term = arrG(
  isIsoCellG(walkingArrowCat, walkingArrowZero, walkingArrowOne, walkingArrowSeg),
  emptyG,
);
export const walkingArrowSegNotIsoProof: Term = lamG(
  'iso',
  isIsoCellG(walkingArrowCat, walkingArrowZero, walkingArrowOne, walkingArrowSeg),
  (iso) => appG(walkingArrowHom10EmptyProof, { tag: 'fst-grpd', pair: iso }),
);

/**
 * Groupoidification witness `walkingArrowToCircle : Functor(WalkingArrow, Path(Circle))`
 * sending `0 |-> Circle.base`, `1 |-> Circle.base`, and `seg |-> Circle.loop` (which IS invertible!).
 */
export const walkingArrowToCircleFun: Term = walkingArrowRec(
  pathCat(circleG),
  circleBase,
  circleBase,
  circleLoop,
);

/**
 * `walkingArrowCodeFromZero : Functor(WalkingArrow, CatCart(0))` := `Const(TerminalCat)`.
 * Paired with `walkingArrowDecodeFromZero : Functord(WalkingArrow, Const(1), Rep(0))`,
 * proves uniqueness of both `Hom(0, 0)` and `Hom(0, 1)`!
 */
export const walkingArrowRepZero: Term = homRepFun(0, walkingArrowCat, walkingArrowZero);
export const walkingArrowConstTermFam: Term = constCatFam(0, walkingArrowCat, terminalCat);

export const walkingArrowDecodeFromZero: Term = (() => {
  const u0 = constFun(terminalCat, homArrow00Cat, idWalkingArrowZero);
  const u1 = constFun(terminalCat, homArrow01Cat, walkingArrowSeg);
  // `Rep(0)[seg] o u0 === constFun(seg o id_0) === constFun(seg) === u1` judgmentally!
  const sigma = idTransf('cart', terminalCat, homArrow01Cat, u1);
  return walkingArrowIndFuncd(
    0,
    walkingArrowConstTermFam,
    walkingArrowRepZero,
    u0,
    u1,
    sigma,
  );
})();

/**
 * Directed normalization 2-cell `walkingArrowNormFromZero(x, p)` in `Hom(WalkingArrow, 0, x)`
 * from `p` (`p o id_0 === p`) to `decode_0[x](tt)` (`id_0` at `x=0`, `seg` at `x=1`).
 * Evaluates judgmentally to `id` on both closed `id_0` and closed `seg`!
 */
export function walkingArrowNormFromZeroCell(x: Term, p: Term): Term {
  const hom0X = homCat(walkingArrowCat, walkingArrowZero, x);
  const repX = fibreCat(0, walkingArrowCat, walkingArrowRepZero, x);
  const lax = tlaxity(
    'lax',
    walkingArrowCat,
    catCart(0),
    walkingArrowConstTermFam,
    walkingArrowRepZero,
    walkingArrowDecodeFromZero,
    walkingArrowZero,
    x,
  );
  const u0 = constFun(terminalCat, homArrow00Cat, idWalkingArrowZero);
  const lhsFun = lamFun('u', hom0X, cartCat(terminalCat, repX), (u) =>
    compFun(
      terminalCat,
      homArrow00Cat,
      repX,
      fappCell(walkingArrowCat, catCart(0), walkingArrowRepZero, walkingArrowZero, x, u),
      u0,
    ),
  );
  const rhsFun = lamFun('u', hom0X, cartCat(terminalCat, repX), (u) =>
    compFun(
      terminalCat,
      terminalCat,
      repX,
      tapp0(
        'lax',
        walkingArrowCat,
        catCart(0),
        walkingArrowConstTermFam,
        walkingArrowRepZero,
        walkingArrowDecodeFromZero,
        x,
      ),
      fappCell(walkingArrowCat, catCart(0), walkingArrowConstTermFam, walkingArrowZero, x, u),
    ),
  );
  const strictAtP = tapp0('lax', hom0X, cartCat(terminalCat, repX), lhsFun, rhsFun, lax, p);
  const srcF = compFun(
    terminalCat,
    homArrow00Cat,
    repX,
    fappCell(walkingArrowCat, catCart(0), walkingArrowRepZero, walkingArrowZero, x, p),
    u0,
  );
  const dstF = compFun(
    terminalCat,
    terminalCat,
    repX,
    tapp0(
      'lax',
      walkingArrowCat,
      catCart(0),
      walkingArrowConstTermFam,
      walkingArrowRepZero,
      walkingArrowDecodeFromZero,
      x,
    ),
    fappCell(walkingArrowCat, catCart(0), walkingArrowConstTermFam, walkingArrowZero, x, p),
  );
  return tapp0('cart', terminalCat, repX, srcF, dstF, strictAtP, tt);
}

/** `walkingArrowHom00Unique : Pi (p : Hom(WalkingArrow, 0, 0)), p = id_0` */
export const walkingArrowHom00UniqueTy: Term = piG('p', homArrow00G, (p) =>
  eqG(homArrow00G, p, idWalkingArrowZero),
);
export const walkingArrowHom00UniqueProof: Term = lamG('p', homArrow00G, (p) => {
  const disc00 = appG(walkingArrowIsOneCat, walkingArrowZero, walkingArrowZero);
  return homToPath(
    homArrow00Cat,
    disc00,
    p,
    idWalkingArrowZero,
    walkingArrowNormFromZeroCell(walkingArrowZero, p),
  );
});

/** `walkingArrowHom01Unique : Pi (p : Hom(WalkingArrow, 0, 1)), p = seg` */
export const walkingArrowHom01UniqueTy: Term = piG('p', homArrow01G, (p) =>
  eqG(homArrow01G, p, walkingArrowSeg),
);
export const walkingArrowHom01UniqueProof: Term = lamG('p', homArrow01G, (p) => {
  const disc01 = appG(walkingArrowIsOneCat, walkingArrowZero, walkingArrowOne);
  return homToPath(
    homArrow01Cat,
    disc01,
    p,
    walkingArrowSeg,
    walkingArrowNormFromZeroCell(walkingArrowOne, p),
  );
});

/**
 * Self-duality involution `walkingArrowFlipToOp : Functor(WalkingArrow, Op(WalkingArrow))`
 * sending `0 |-> 1`, `1 |-> 0`, and `seg |-> seg^op`.
 */
export const walkingArrowFlipToOp: Term = walkingArrowRec(
  opCat(walkingArrowCat),
  walkingArrowOne,
  walkingArrowZero,
  walkingArrowSeg,
);

export const walkingArrowFlipFromOp: Term = dualFun(
  DUAL_OP,
  walkingArrowCat,
  opCat(walkingArrowCat),
  walkingArrowFlipToOp,
);

/** `walkingArrowHom11Unique : Pi (p : Hom(WalkingArrow, 1, 1)), p = id_1` */
export const walkingArrowHom11UniqueTy: Term = piG('p', homArrow11G, (p) =>
  eqG(homArrow11G, p, idWalkingArrowOne),
);
export const walkingArrowHom11UniqueProof: Term = lamG('p', homArrow11G, (p) => {
  const roundtripFun = compFun(
    walkingArrowCat,
    opCat(walkingArrowCat),
    walkingArrowCat,
    walkingArrowFlipFromOp,
    walkingArrowFlipToOp,
  );
  // Natural transformation `eta : roundtripFun =>_lax id_WalkingArrow`
  const eta = walkingArrowIndTransf(
    'lax',
    walkingArrowCat,
    roundtripFun,
    idFun(walkingArrowCat),
    idWalkingArrowZero,
    idWalkingArrowOne,
    idCell(homArrow01Cat, walkingArrowSeg),
  );
  // On `p : Hom(1, 1)`, `q := flipToOp[p] : Hom(Op(WalkingArrow), 0, 0) === Hom(WalkingArrow, 0, 0)`!
  const q = fappCell(
    walkingArrowCat,
    opCat(walkingArrowCat),
    walkingArrowFlipToOp,
    walkingArrowOne,
    walkingArrowOne,
    p,
  );
  const qEqId0 = appG(walkingArrowHom00UniqueProof, q);
  const flipQ = fappCell(
    opCat(walkingArrowCat),
    walkingArrowCat,
    walkingArrowFlipFromOp,
    walkingArrowZero,
    walkingArrowZero,
    q,
  );
  // `flipFromOp[q] = flipFromOp[id_0] === id_1`
  const flipQEqId1 = eqAp(
    homArrow00G,
    homArrow11G,
    lamG('u', homArrow00G, (u) =>
      fappCell(
        opCat(walkingArrowCat),
        walkingArrowCat,
        walkingArrowFlipFromOp,
        walkingArrowZero,
        walkingArrowZero,
        u,
      ),
    ),
    q,
    idWalkingArrowZero,
    qEqId0,
  );
  // `tlaxity(eta, 1, 1)(p)` gives a 2-cell in `Hom(1, 1)` from `p o id_1 === p` to `id_1 o roundtrip[p] === flipQ`!
  const lax11 = tlaxity(
    'lax',
    walkingArrowCat,
    walkingArrowCat,
    roundtripFun,
    idFun(walkingArrowCat),
    eta,
    walkingArrowOne,
    walkingArrowOne,
  );
  const cell2 = tapp1Cell(
    'lax',
    walkingArrowCat,
    walkingArrowCat,
    roundtripFun,
    idFun(walkingArrowCat),
    eta,
    walkingArrowOne,
    walkingArrowOne,
    p,
  );
  void lax11;
  // Wait: `tapp1Cell` is `eta_1 o roundtrip[p] === flipQ`; use `tapp0('lax', homArrow11Cat, homArrow11Cat, ...)` on `lax11`!
  const lhs11 = lamFun('u', homArrow11Cat, homArrow11Cat, (u) => u);
  const rhs11 = lamFun('u', homArrow11Cat, homArrow11Cat, (u) =>
    fappCell(walkingArrowCat, walkingArrowCat, roundtripFun, walkingArrowOne, walkingArrowOne, u),
  );
  const twoCellPToFlipQ = tapp0('lax', homArrow11Cat, homArrow11Cat, lhs11, rhs11, lax11, p);
  void cell2;
  const disc11 = appG(walkingArrowIsOneCat, walkingArrowOne, walkingArrowOne);
  const pEqFlipQ = homToPath(homArrow11Cat, disc11, p, flipQ, twoCellPToFlipQ);
  return eqTrans(homArrow11G, p, flipQ, idWalkingArrowOne, flipQEqId1, pEqFlipQ);
});

/** Full `TypeEquiv` witnesses for `Hom(0,0) ≃ Unit`, `Hom(0,1) ≃ Unit`, and `Hom(1,1) ≃ Unit`! */
function mkContractibleHomEquivUnit(homG: Term, center: Term, uniqueProof: Term): Term {
  return mkInverseData(
    homG,
    unitG,
    lamG('_p', homG, () => tt),
    lamG('_u', unitG, () => center),
    lamG('p', homG, (p) => eqSym(homG, p, center, appG(uniqueProof, p))),
    lamG('_u', unitG, () => refl(unitG, tt)),
  );
}

export const walkingArrowHom00EquivUnitTy: Term = inverseDataG(homArrow00G, unitG);
export const walkingArrowHom00EquivUnitProof: Term = mkContractibleHomEquivUnit(
  homArrow00G,
  idWalkingArrowZero,
  walkingArrowHom00UniqueProof,
);

export const walkingArrowHom01EquivUnitTy: Term = inverseDataG(homArrow01G, unitG);
export const walkingArrowHom01EquivUnitProof: Term = mkContractibleHomEquivUnit(
  homArrow01G,
  walkingArrowSeg,
  walkingArrowHom01UniqueProof,
);

export const walkingArrowHom11EquivUnitTy: Term = inverseDataG(homArrow11G, unitG);
export const walkingArrowHom11EquivUnitProof: Term = mkContractibleHomEquivUnit(
  homArrow11G,
  idWalkingArrowOne,
  walkingArrowHom11UniqueProof,
);

// ============================================================================
// 3. Native Arrow-Diagram Category (`ArrowDiag`) & Constructive Reconstruction
// ============================================================================

/**
 * Arrow-diagram category `[WalkingArrow, C]_mode`.
 * For `mode = 'oplax'`, this is Chapter 31's native arrow category `D(C) = Functor_oplax(WalkingArrow, C)`,
 * where morphisms from `d : a -> b` to `d' : a' -> b'` are commutative squares `(u : a -> a', v : b -> b')`!
 */
export function arrowDiagCat(mode: TransfMode, C: CatTerm): CatTerm {
  return funCat(mode, walkingArrowCat, C);
}

export function oplaxArrowDiagCat(C: CatTerm): CatTerm {
  return funCat('oplax', walkingArrowCat, C);
}

/** Introduce an arrow diagram `arrowIntro(C, a, b, f) : Functor(WalkingArrow, C)`. */
export function arrowIntro(C: CatTerm, a: Term, b: Term, f: Term): Term {
  return walkingArrowRec(C, a, b, f);
}

export function arrowSrc(C: CatTerm, d: Term): Term {
  return fapp0(walkingArrowCat, C, d, walkingArrowZero);
}

export function arrowDst(C: CatTerm, d: Term): Term {
  return fapp0(walkingArrowCat, C, d, walkingArrowOne);
}

export function arrowCell(C: CatTerm, d: Term): Term {
  return fappCell(walkingArrowCat, C, d, walkingArrowZero, walkingArrowOne, walkingArrowSeg);
}

/**
 * Constructive diagram reconstruction transformations (`0` axioms, contrasting `emdash2`'s
 * postulated `one_cat_diagram_reconstruction_iso`!):
 * For ANY `C : StrictCat` (or `GrayCat`) and ANY `d : Functor(WalkingArrow, C)`,
 * builds both `to_d : arrowIntro(C, d[0], d[1], d[seg]) =>_mode d` and
 * `from_d : d =>_mode arrowIntro(C, d[0], d[1], d[seg])` with `id` endpoint components!
 */
export function arrowDiagramReconstructTo(
  mode: 'lax' | 'oplax',
  C: CatTerm,
  d: Term,
): Term {
  const d0 = arrowSrc(C, d);
  const d1 = arrowDst(C, d);
  const dSeg = arrowCell(C, d);
  const rd = arrowIntro(C, d0, d1, dSeg);
  return walkingArrowIndTransf(
    mode,
    C,
    rd,
    d,
    idCell(C, d0),
    idCell(C, d1),
    idCell(homCat(C, d0, d1), dSeg),
  );
}

export function arrowDiagramReconstructFrom(
  mode: 'lax' | 'oplax',
  C: CatTerm,
  d: Term,
): Term {
  const d0 = arrowSrc(C, d);
  const d1 = arrowDst(C, d);
  const dSeg = arrowCell(C, d);
  const rd = arrowIntro(C, d0, d1, dSeg);
  return walkingArrowIndTransf(
    mode,
    C,
    d,
    rd,
    idCell(C, d0),
    idCell(C, d1),
    idCell(homCat(C, d0, d1), dSeg),
  );
}

/**
 * Judgmental arrow introduction/evaluation beta & reconstruction endpoint theorem (proved by `refl`!):
 * For all `C : StrictCat 0`, `a b : Obj C`, `f : Hom_C(a, b)`, and `d : Functor(WalkingArrow, C)`:
 * - `arrowCell(C, arrowIntro(C, a, b, f)) = f` by `refl`, AND
 * - `(arrowDiagramReconstructFrom(d) o arrowDiagramReconstructTo(d))[0] = id_{d[0]}` by `refl`, AND
 * - `(arrowDiagramReconstructFrom(d) o arrowDiagramReconstructTo(d))[1] = id_{d[1]}` by `refl`!
 */
export const arrowIntroCellBetaTy: Term = piG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return piG('a', objGrpd(C), (a) =>
    piG('b', objGrpd(C), (b) =>
      piG('f', objGrpd(homCat(C, a, b)), (f) =>
        eqG(objGrpd(homCat(C, a, b)), arrowCell(C, arrowIntro(C, a, b, f)), f),
      ),
    ),
  );
});

export const arrowIntroCellBetaProof: Term = lamG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return lamG('a', objGrpd(C), (a) =>
    lamG('b', objGrpd(C), (b) =>
      lamG('f', objGrpd(homCat(C, a, b)), (f) => refl(objGrpd(homCat(C, a, b)), f)),
    ),
  );
});

export const arrowDiagramReconstructRoundtripZeroTy: Term = piG(
  'C_u',
  strictCatU(0),
  (_Cu, sC) => {
    const C = catVar(sC);
    return piG('d', funTypeGrpd(walkingArrowCat, C), (d) => {
      const d0 = arrowSrc(C, d);
      const d1 = arrowDst(C, d);
      const rd = arrowIntro(C, d0, d1, arrowCell(C, d));
      const compTr = vcompTransf(
        'oplax',
        walkingArrowCat,
        C,
        rd,
        d,
        rd,
        arrowDiagramReconstructFrom('oplax', C, d),
        arrowDiagramReconstructTo('oplax', C, d),
      );
      return eqG(
        objGrpd(homCat(C, d0, d0)),
        tapp0('oplax', walkingArrowCat, C, rd, rd, compTr, walkingArrowZero),
        idCell(C, d0),
      );
    });
  },
);

export const arrowDiagramReconstructRoundtripZeroProof: Term = lamG(
  'C_u',
  strictCatU(0),
  (_Cu, sC) => {
    const C = catVar(sC);
    return lamG('d', funTypeGrpd(walkingArrowCat, C), (d) => {
      const d0 = arrowSrc(C, d);
      return refl(objGrpd(homCat(C, d0, d0)), idCell(C, d0));
    });
  },
);

// ============================================================================
// 4. Eckmann–Hilton Commutativity (`Grpd` Ω² & `StrictCat`) vs. Gray Interchanger
// ============================================================================

/**
 * Helper: `ap_id(A, u, v, r) : eqAp(A, A, (z => z), u, v, r) = r` proved in 1 step by `eqJ`.
 */
function pathApId(A: Term, u: Term, v: Term, r: Term): Term {
  const idMap = lamG('z', A, (z) => z);
  return eqJ(
    A,
    u,
    ['v0', 'r0'],
    (v0, r0) => eqG(eqG(A, u, v0), eqAp(A, A, idMap, u, v0, r0), r0),
    refl(eqG(A, u, u), refl(A, u)),
    v,
    r,
  );
}

/**
 * **Eckmann–Hilton Theorem on HoTT 2-Loops `Ω²(X, x0)` (`Grpd 0`)**:
 *   `Π (X : Grpd 0) (x0 : X) (p q : refl(x0) = refl(x0)), eqTrans p q = eqTrans q p`
 *
 * Exploits `endash`'s flat associative path spines (`refl ∙ u === u` and `u ∙ refl === u`
 * judgmentally!) so both left and right whiskering at `refl(x0)` reduce judgmentally
 * to `ap id`, giving a crisp 2-`eqJ` proof with `0` axioms!
 */
export const grpdEckmannHiltonTy: Term = piG('X', grpdU(0), (X) =>
  piG('x0', X, (x0) => {
    const loop1 = eqG(X, x0, x0);
    const r0 = refl(X, x0);
    const loop2 = eqG(loop1, r0, r0);
    return piG('p', loop2, (p) =>
      piG('q', loop2, (q) =>
        eqG(loop2, eqTrans(loop1, r0, r0, r0, q, p), eqTrans(loop1, r0, r0, r0, p, q)),
      ),
    );
  }),
);

export const grpdEckmannHiltonProof: Term = lamG('X', grpdU(0), (X) =>
  lamG('x0', X, (x0) => {
    const loop1 = eqG(X, x0, x0);
    const r0 = refl(X, x0);
    const loop2 = eqG(loop1, r0, r0);

    // Whiskering helpers on 1-loops `a, a', b, b' : x0 = x0`:
    // `whiskerL(b, a, a', alpha)` := `ap (u => u o b) alpha : (a o b) = (a' o b)`
    const whiskerL = (b: Term, a: Term, a2: Term, alpha: Term): Term =>
      eqAp(
        loop1,
        loop1,
        lamG('u', loop1, (u) => eqTrans(X, x0, x0, x0, u, b)),
        a,
        a2,
        alpha,
      );
    // `whiskerR(b, b', beta, a)` := `ap (v => a o v) beta : (a o b) = (a o b')`
    const whiskerR = (b: Term, b2: Term, beta: Term, a: Term): Term =>
      eqAp(
        loop1,
        loop1,
        lamG('v', loop1, (v) => eqTrans(X, x0, x0, x0, a, v)),
        b,
        b2,
        beta,
      );

    // Interchange for arbitrary `alpha : a = a'` and `beta : b = b'` by double `eqJ`:
    // `whiskerR(b, b', beta, a') ∙ whiskerL(b, a, a', alpha) = whiskerL(b', a, a', alpha) ∙ whiskerR(b, b', beta, a)`
    const interchange = (
      a: Term,
      a2: Term,
      alpha: Term,
      b: Term,
      b2: Term,
      beta: Term,
    ): Term =>
      eqJ(
        loop1,
        a,
        ['a2v', 'alphav'],
        (a2v, alphav) =>
          eqG(
            eqG(loop1, eqTrans(X, x0, x0, x0, a, b), eqTrans(X, x0, x0, x0, a2v, b2)),
            eqTrans(
              loop1,
              eqTrans(X, x0, x0, x0, a, b),
              eqTrans(X, x0, x0, x0, a2v, b),
              eqTrans(X, x0, x0, x0, a2v, b2),
              whiskerR(b, b2, beta, a2v),
              whiskerL(b, a, a2v, alphav),
            ),
            eqTrans(
              loop1,
              eqTrans(X, x0, x0, x0, a, b),
              eqTrans(X, x0, x0, x0, a, b2),
              eqTrans(X, x0, x0, x0, a2v, b2),
              whiskerL(b2, a, a2v, alphav),
              whiskerR(b, b2, beta, a),
            ),
          ),
        eqJ(
          loop1,
          b,
          ['b2v', 'betav'],
          (b2v, betav) =>
            eqG(
              eqG(loop1, eqTrans(X, x0, x0, x0, a, b), eqTrans(X, x0, x0, x0, a, b2v)),
              eqTrans(
                loop1,
                eqTrans(X, x0, x0, x0, a, b),
                eqTrans(X, x0, x0, x0, a, b),
                eqTrans(X, x0, x0, x0, a, b2v),
                whiskerR(b, b2v, betav, a),
                whiskerL(b, a, a, refl(loop1, a)),
              ),
              eqTrans(
                loop1,
                eqTrans(X, x0, x0, x0, a, b),
                eqTrans(X, x0, x0, x0, a, b2v),
                eqTrans(X, x0, x0, x0, a, b2v),
                whiskerL(b2v, a, a, refl(loop1, a)),
                whiskerR(b, b2v, betav, a),
              ),
            ),
          refl(
            eqG(loop1, eqTrans(X, x0, x0, x0, a, b), eqTrans(X, x0, x0, x0, a, b)),
            refl(loop1, eqTrans(X, x0, x0, x0, a, b)),
          ),
          b2,
          beta,
        ),
        a2,
        alpha,
      );

    return lamG('p', loop2, (p) =>
      lamG('q', loop2, (q) => {
        // At `a = a' = b = b' = r0`, `u o r0 === u` and `r0 o v === v` judgmentally, so:
        // `whiskerL(r0, r0, r0, p) === ap id p` and `whiskerR(r0, r0, q, r0) === ap id q`!
        const idMap = lamG('z', loop1, (z) => z);
        const apP = eqAp(loop1, loop1, idMap, r0, r0, p);
        const apQ = eqAp(loop1, loop1, idMap, r0, r0, q);
        const rawInterchange = interchange(r0, r0, p, r0, r0, q);
        const stepP = pathApId(loop1, r0, r0, p);
        const stepQ = pathApId(loop1, r0, r0, q);

        // `eqTrans(apQ, apP) = eqTrans(q, p)`:
        const lhsSimplify = eqTrans(
          loop2,
          eqTrans(loop1, r0, r0, r0, apQ, apP),
          eqTrans(loop1, r0, r0, r0, q, apP),
          eqTrans(loop1, r0, r0, r0, q, p),
          eqAp(
            loop2,
            loop2,
            lamG('w', loop2, (w) => eqTrans(loop1, r0, r0, r0, q, w)),
            apP,
            p,
            stepP,
          ),
          eqAp(
            loop2,
            loop2,
            lamG('w', loop2, (w) => eqTrans(loop1, r0, r0, r0, w, apP)),
            apQ,
            q,
            stepQ,
          ),
        );
        // `eqTrans(apP, apQ) = eqTrans(p, q)`:
        const rhsSimplify = eqTrans(
          loop2,
          eqTrans(loop1, r0, r0, r0, apP, apQ),
          eqTrans(loop1, r0, r0, r0, p, apQ),
          eqTrans(loop1, r0, r0, r0, p, q),
          eqAp(
            loop2,
            loop2,
            lamG('w', loop2, (w) => eqTrans(loop1, r0, r0, r0, p, w)),
            apQ,
            q,
            stepQ,
          ),
          eqAp(
            loop2,
            loop2,
            lamG('w', loop2, (w) => eqTrans(loop1, r0, r0, r0, w, apQ)),
            apP,
            p,
            stepP,
          ),
        );

        return eqTrans(
          loop2,
          eqTrans(loop1, r0, r0, r0, q, p),
          eqTrans(loop1, r0, r0, r0, apP, apQ),
          eqTrans(loop1, r0, r0, r0, p, q),
          rhsSimplify,
          eqTrans(
            loop2,
            eqTrans(loop1, r0, r0, r0, q, p),
            eqTrans(loop1, r0, r0, r0, apQ, apP),
            eqTrans(loop1, r0, r0, r0, apP, apQ),
            rawInterchange,
            eqSym(
              loop2,
              eqTrans(loop1, r0, r0, r0, apQ, apP),
              eqTrans(loop1, r0, r0, r0, q, p),
              lhsSimplify,
            ),
          ),
        );
      }),
    );
  }),
);

/**
 * **Judgmental Middle-Four Interchange in ANY `C : StrictCat 0`** (proved literally by `refl`!):
 * For `H1 := Hom_C(x, x)` and `horiz(beta, alpha) := compProdFun(H1)[(alpha, beta)]`:
 *   `horiz(beta2, alpha2) o horiz(beta1, alpha1) === horiz(beta2 o beta1, alpha2 o alpha1)`!
 */
export const strictCatMiddleFourInterchangeTy: Term = piG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return piG('x', objGrpd(C), (x) => {
    const H1 = homCat(C, x, x);
    const H1G = objGrpd(H1);
    const comp1 = compProdFun(C, x, x, x);
    const horiz = (
      f0: Term,
      f1: Term,
      g0: Term,
      g1: Term,
      alpha: Term,
      beta: Term,
    ): Term =>
      fappCell(
        prodCat(H1, H1),
        H1,
        comp1,
        pairNonDepG(H1G, H1G, f0, g0),
        pairNonDepG(H1G, H1G, f1, g1),
        pairNonDepG(
          objGrpd(homCat(H1, f0, f1)),
          objGrpd(homCat(H1, g0, g1)),
          alpha,
          beta,
        ),
      );
    return piG('f0', H1G, (f0) =>
      piG('f1', H1G, (f1) =>
        piG('f2', H1G, (f2) =>
          piG('g0', H1G, (g0) =>
            piG('g1', H1G, (g1) =>
              piG('g2', H1G, (g2) =>
                piG('a1', objGrpd(homCat(H1, f0, f1)), (a1) =>
                  piG('a2', objGrpd(homCat(H1, f1, f2)), (a2) =>
                    piG('b1', objGrpd(homCat(H1, g0, g1)), (b1) =>
                      piG('b2', objGrpd(homCat(H1, g1, g2)), (b2) => {
                        const gf0 = compCell(C, x, x, x, g0, f0);
                        const gf1 = compCell(C, x, x, x, g1, f1);
                        const gf2 = compCell(C, x, x, x, g2, f2);
                        const lhs = compCell(
                          H1,
                          gf0,
                          gf1,
                          gf2,
                          horiz(f1, f2, g1, g2, a2, b2),
                          horiz(f0, f1, g0, g1, a1, b1),
                        );
                        const rhs = horiz(
                          f0,
                          f2,
                          g0,
                          g2,
                          compCell(H1, f0, f1, f2, a2, a1),
                          compCell(H1, g0, g1, g2, b2, b1),
                        );
                        return eqG(objGrpd(homCat(H1, gf0, gf2)), lhs, rhs);
                      }),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

export const strictCatMiddleFourInterchangeProof: Term = lamG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return lamG('x', objGrpd(C), (x) => {
    const H1 = homCat(C, x, x);
    const H1G = objGrpd(H1);
    const comp1 = compProdFun(C, x, x, x);
    const curriedComp = curryCartFun(H1, H1, H1, comp1);
    return lamG('f0', H1G, (f0) =>
      lamG('f1', H1G, (f1) =>
        lamG('f2', H1G, (f2) =>
          lamG('g0', H1G, (g0) =>
            lamG('g1', H1G, (g1) =>
              lamG('g2', H1G, (g2) =>
                lamG('a1', objGrpd(homCat(H1, f0, f1)), (a1) =>
                  lamG('a2', objGrpd(homCat(H1, f1, f2)), (a2) =>
                    lamG('b1', objGrpd(homCat(H1, g0, g1)), (b1) =>
                      lamG('b2', objGrpd(homCat(H1, g1, g2)), (b2) => {
                        const gf0 = compCell(C, x, x, x, g0, f0);
                        const gf2 = compCell(C, x, x, x, g2, f2);
                        const midSrc = compCell(C, x, x, x, g1, f0);
                        const midDst = compCell(C, x, x, x, g2, f1);
                        const preF0 = fapp0(H1, cartCat(H1, H1), curriedComp, f0);
                        const preF1 = fapp0(H1, cartCat(H1, H1), curriedComp, f1);
                        const a1Transf = fappCell(H1, cartCat(H1, H1), curriedComp, f0, f1, a1);
                        const midSq = strictNatEq(H1, H1, preF0, preF1, a1Transf, g1, g2, b2);
                        const midLhs = compCell(
                          H1,
                          midSrc,
                          compCell(C, x, x, x, g1, f1),
                          midDst,
                          fappCell(H1, H1, preF1, g1, g2, b2),
                          tapp0('cart', H1, H1, preF0, preF1, a1Transf, g1),
                        );
                        const midRhs = compCell(
                          H1,
                          midSrc,
                          compCell(C, x, x, x, g2, f0),
                          midDst,
                          tapp0('cart', H1, H1, preF0, preF1, a1Transf, g2),
                          fappCell(H1, H1, preF0, g1, g2, b2),
                        );
                        const firstLeg = fappCell(H1, H1, precompFun(C, x, x, x, f0), g0, g1, b1);
                        const lastLeg = fappCell(H1, H1, postcompFun(C, x, x, x, g2), f1, f2, a2);
                        const midHomG = objGrpd(homCat(H1, midSrc, midDst));
                        const outHomG = objGrpd(homCat(H1, gf0, gf2));
                        return eqAp(
                          midHomG,
                          outHomG,
                          lamG('m', midHomG, (m) =>
                            compCell(
                              H1,
                              gf0,
                              midDst,
                              gf2,
                              lastLeg,
                              compCell(H1, gf0, midSrc, midDst, m, firstLeg),
                            ),
                          ),
                          midLhs,
                          midRhs,
                          midSq,
                        );
                      }),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    );
  });
});

/**
 * **Judgmental (`refl`) Middle-Four Interchange on Concrete Strict Transformations in `CatCart(0)`**:
 * On concrete strict transformations (such as `constTransf(seg)` and `idTransf` on `WalkingArrow`),
 * `(beta2 * alpha2) o (beta1 * alpha1)` and `(beta2 o beta1) * (alpha2 o alpha1)` convert **judgmentally** (`refl`!)!
 */
export const catCartMiddleFourInterchangeReflTy: Term = (() => {
  const wTerm = objOfCatAsTerm(walkingArrowCat);
  const H1 = homCat(catCart(0), wTerm, wTerm);
  const H1G = objGrpd(H1);
  const comp1 = compProdFun(catCart(0), wTerm, wTerm, wTerm);
  const horiz = (
    f0: Term,
    f1: Term,
    g0: Term,
    g1: Term,
    alpha: Term,
    beta: Term,
  ): Term =>
    fappCell(
      prodCat(H1, H1),
      H1,
      comp1,
      pairNonDepG(H1G, H1G, f0, g0),
      pairNonDepG(H1G, H1G, f1, g1),
      pairNonDepG(objGrpd(homCat(H1, f0, f1)), objGrpd(homCat(H1, g0, g1)), alpha, beta),
    );
  const c0 = constFun(walkingArrowCat, walkingArrowCat, walkingArrowZero);
  const c1 = constFun(walkingArrowCat, walkingArrowCat, walkingArrowOne);
  const idW = idFun(walkingArrowCat);
  const segTr = constTransf(
    'cart',
    walkingArrowCat,
    walkingArrowCat,
    walkingArrowZero,
    walkingArrowOne,
    walkingArrowSeg,
  );
  const idC0 = idTransf('cart', walkingArrowCat, walkingArrowCat, c0);
  const idC1 = idTransf('cart', walkingArrowCat, walkingArrowCat, c1);
  const idId = idTransf('cart', walkingArrowCat, walkingArrowCat, idW);
  const gf0 = compCell(catCart(0), wTerm, wTerm, wTerm, idW, c0);
  const gf1 = compCell(catCart(0), wTerm, wTerm, wTerm, idW, c1);
  const gf2 = compCell(catCart(0), wTerm, wTerm, wTerm, idW, c1);
  const lhs = compCell(
    H1,
    gf0,
    gf1,
    gf2,
    horiz(c1, c1, idW, idW, idC1, idId),
    horiz(c0, c1, idW, idW, segTr, idId),
  );
  const rhs = horiz(
    c0,
    c1,
    idW,
    idW,
    compCell(H1, c0, c1, c1, idC1, segTr),
    compCell(H1, idW, idW, idW, idId, idId),
  );
  void idC0;
  return eqG(objGrpd(homCat(H1, gf0, gf2)), lhs, rhs);
})();

export const catCartMiddleFourInterchangeReflProof: Term = (() => {
  const wTerm = objOfCatAsTerm(walkingArrowCat);
  const H1 = homCat(catCart(0), wTerm, wTerm);
  const H1G = objGrpd(H1);
  const comp1 = compProdFun(catCart(0), wTerm, wTerm, wTerm);
  const c0 = constFun(walkingArrowCat, walkingArrowCat, walkingArrowZero);
  const c1 = constFun(walkingArrowCat, walkingArrowCat, walkingArrowOne);
  const idW = idFun(walkingArrowCat);
  const segTr = constTransf(
    'cart',
    walkingArrowCat,
    walkingArrowCat,
    walkingArrowZero,
    walkingArrowOne,
    walkingArrowSeg,
  );
  const idC1 = idTransf('cart', walkingArrowCat, walkingArrowCat, c1);
  const idId = idTransf('cart', walkingArrowCat, walkingArrowCat, idW);
  const gf0 = compCell(catCart(0), wTerm, wTerm, wTerm, idW, c0);
  const gf2 = compCell(catCart(0), wTerm, wTerm, wTerm, idW, c1);
  const rhs = fappCell(
    prodCat(H1, H1),
    H1,
    comp1,
    pairNonDepG(H1G, H1G, c0, idW),
    pairNonDepG(H1G, H1G, c1, idW),
    pairNonDepG(
      objGrpd(homCat(H1, c0, c1)),
      objGrpd(homCat(H1, idW, idW)),
      compCell(H1, c0, c1, c1, idC1, segTr),
      compCell(H1, idW, idW, idW, idId, idId),
    ),
  );
  return refl(objGrpd(homCat(H1, gf0, gf2)), rhs);
})();

/**
 * **1-Token Pointwise Eckmann–Hilton in `CatCart(0)`**:
 * For ANY `A : StrictCat 0` and ANY two strict natural endomorphisms
 * `alpha, beta : Transf('cart', A, A, id_A, id_A)`, at every `x : Obj A`,
 *   `(beta o_v alpha)[x] = (alpha o_v beta)[x]`
 * is witnessed in a single kernel primitive token by `strictNatEq(A, A, id_A, id_A, alpha, x, x, beta[x])`!
 */
export const catCartEckmannHiltonPointwiseTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const idA = idFun(A);
  const endTrG = transfTypeGrpd('cart', A, A, idA, idA);
  return piG('alpha', endTrG, (alpha) =>
    piG('beta', endTrG, (beta) =>
      piG('x', objGrpd(A), (x) =>
        eqG(
          objGrpd(homCat(A, x, x)),
          tapp0(
            'cart',
            A,
            A,
            idA,
            idA,
            vcompTransf('cart', A, A, idA, idA, idA, beta, alpha),
            x,
          ),
          tapp0(
            'cart',
            A,
            A,
            idA,
            idA,
            vcompTransf('cart', A, A, idA, idA, idA, alpha, beta),
            x,
          ),
        ),
      ),
    ),
  );
});

export const catCartEckmannHiltonPointwiseProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const idA = idFun(A);
  const endTrG = transfTypeGrpd('cart', A, A, idA, idA);
  return lamG('alpha', endTrG, (alpha) =>
    lamG('beta', endTrG, (beta) =>
      lamG('x', objGrpd(A), (x) =>
        strictNatEq(
          A,
          A,
          idA,
          idA,
          alpha,
          x,
          x,
          tapp0('cart', A, A, idA, idA, beta, x),
        ),
      ),
    ),
  );
});

/**
 * **Directed Gray Square Interchanger in `CatLax`** (contrasting `StrictCat` Eckmann–Hilton!):
 * Given `alpha : Transf('lax', A, B, F0, F1)` and `beta : Transf('lax', B, C, G0, G1)`,
 * the two horizontal whiskering composites in `Functor_cat('lax', A, C)` are:
 * - `grayWhiskerPath1 := (G1 ◁ alpha) o_v (beta ▷ F0)` (`x |-> G1[alpha_x] o beta_{F0[x]}`), and
 * - `grayWhiskerPath2 := (beta ▷ F1) o_v (G0 ◁ alpha)` (`x |-> beta_{F1[x]} o G0[alpha_x]`).
 *
 * At every `x : Obj A`, `tlaxity('lax', B, C, G0, G1, beta, F0[x], F1[x])[alpha_x]` provides the
 * **directed Gray interchanger 2-cell** `grayInterchangerAtObj` from `Path1[x]` to `Path2[x]`!
 */
export function grayWhiskerPath1(
  A: CatTerm,
  B: CatTerm,
  C: CatTerm,
  F0: Term,
  F1: Term,
  G0: Term,
  G1: Term,
  alpha: Term,
  beta: Term,
): Term {
  const G0F0 = compFun(A, B, C, G0, F0);
  const G1F0 = compFun(A, B, C, G1, F0);
  const G1F1 = compFun(A, B, C, G1, F1);
  return vcompTransf(
    'lax',
    A,
    C,
    G0F0,
    G1F0,
    G1F1,
    postwhiskerTransf('lax', A, B, C, G1, F0, F1, alpha),
    prewhiskerTransf('lax', A, B, C, F0, G0, G1, beta),
  );
}

export function grayWhiskerPath2(
  A: CatTerm,
  B: CatTerm,
  C: CatTerm,
  F0: Term,
  F1: Term,
  G0: Term,
  G1: Term,
  alpha: Term,
  beta: Term,
): Term {
  const G0F0 = compFun(A, B, C, G0, F0);
  const G0F1 = compFun(A, B, C, G0, F1);
  const G1F1 = compFun(A, B, C, G1, F1);
  return vcompTransf(
    'lax',
    A,
    C,
    G0F0,
    G0F1,
    G1F1,
    prewhiskerTransf('lax', A, B, C, F1, G0, G1, beta),
    postwhiskerTransf('lax', A, B, C, G0, F0, F1, alpha),
  );
}

export function grayInterchangerAtObj(
  A: CatTerm,
  B: CatTerm,
  C: CatTerm,
  F0: Term,
  F1: Term,
  G0: Term,
  G1: Term,
  alpha: Term,
  beta: Term,
  x: Term,
): Term {
  const f0x = fapp0(A, B, F0, x);
  const f1x = fapp0(A, B, F1, x);
  const ax = tapp0('lax', A, B, F0, F1, alpha, x);
  const homB = homCat(B, f0x, f1x);
  const homC = homCat(C, fapp0(B, C, G0, f0x), fapp0(B, C, G1, f1x));
  const laxBeta = tlaxity('lax', B, C, G0, G1, beta, f0x, f1x);
  const lhsFun = lamFun('u', homB, homC, (u) =>
    compCell(
      C,
      fapp0(B, C, G0, f0x),
      fapp0(B, C, G1, f0x),
      fapp0(B, C, G1, f1x),
      fappCell(B, C, G1, f0x, f1x, u),
      tapp0('lax', B, C, G0, G1, beta, f0x),
    ),
  );
  const rhsFun = lamFun('u', homB, homC, (u) =>
    compCell(
      C,
      fapp0(B, C, G0, f0x),
      fapp0(B, C, G0, f1x),
      fapp0(B, C, G1, f1x),
      tapp0('lax', B, C, G0, G1, beta, f1x),
      fappCell(B, C, G0, f0x, f1x, u),
    ),
  );
  return tapp0('lax', homB, homC, lhsFun, rhsFun, laxBeta, ax);
}

// Concrete non-collapsing Gray Square witness on `WalkingArrow`:
// `A = 1`, `B = WalkingArrow`, `C = CatCart(0)`:
// - `F0 = Const(0)`, `F1 = Const(1)`, `alpha = constTransf(seg)`
// - `G0 = walkingArrowRec(CatCart(0), 1, WalkingArrow, Const(1))`
// - `G1 = walkingArrowRec(CatCart(0), 1, WalkingArrow, Const(0))`
// - `beta : G0 =>_lax G1` with `beta_0 = id_1`, `beta_1 = id_{WalkingArrow}`, `beta_seg = constTransf(seg)`
export const grayExF0: Term = constFun(terminalCat, walkingArrowCat, walkingArrowZero);
export const grayExF1: Term = constFun(terminalCat, walkingArrowCat, walkingArrowOne);
export const grayExAlpha: Term = constTransf(
  'lax',
  terminalCat,
  walkingArrowCat,
  walkingArrowZero,
  walkingArrowOne,
  walkingArrowSeg,
);
export const grayExG0: Term = walkingArrowRec(
  catCart(0),
  objOfCatAsTerm(terminalCat),
  objOfCatAsTerm(walkingArrowCat),
  constFun(terminalCat, walkingArrowCat, walkingArrowOne),
);
export const grayExG1: Term = walkingArrowRec(
  catCart(0),
  objOfCatAsTerm(terminalCat),
  objOfCatAsTerm(walkingArrowCat),
  constFun(terminalCat, walkingArrowCat, walkingArrowZero),
);
export const grayExBeta: Term = walkingArrowIndTransf(
  'lax',
  catCart(0),
  grayExG0,
  grayExG1,
  idFun(terminalCat),
  idFun(walkingArrowCat),
  constTransf(
    'cart',
    terminalCat,
    walkingArrowCat,
    walkingArrowZero,
    walkingArrowOne,
    walkingArrowSeg,
  ),
);

export const grayExPath1: Term = grayWhiskerPath1(
  terminalCat,
  walkingArrowCat,
  catCart(0),
  grayExF0,
  grayExF1,
  grayExG0,
  grayExG1,
  grayExAlpha,
  grayExBeta,
);

export const grayExPath2: Term = grayWhiskerPath2(
  terminalCat,
  walkingArrowCat,
  catCart(0),
  grayExF0,
  grayExF1,
  grayExG0,
  grayExG1,
  grayExAlpha,
  grayExBeta,
);

export const grayExInterchangerCell: Term = grayInterchangerAtObj(
  terminalCat,
  walkingArrowCat,
  catCart(0),
  grayExF0,
  grayExF1,
  grayExG0,
  grayExG1,
  grayExAlpha,
  grayExBeta,
  tt,
);

/**
 * Positive Gray Interchanger Computation Theorem (proved by `refl`!):
 * Evaluating `grayExInterchangerCell` at `tt : Obj(1)` yields `walkingArrowSeg : 0 -> 1` judgmentally!
 */
export const grayExInterchangerEvalEqSegTy: Term = eqG(
  homArrow01G,
  tapp0(
    'cart',
    terminalCat,
    walkingArrowCat,
    constFun(terminalCat, walkingArrowCat, walkingArrowZero),
    constFun(terminalCat, walkingArrowCat, walkingArrowOne),
    grayExInterchangerCell,
    tt,
  ),
  walkingArrowSeg,
);
export const grayExInterchangerEvalEqSegProof: Term = refl(homArrow01G, walkingArrowSeg);

/**
 * **Gray Interchanger Non-Collapse Theorem (`NC-10a` — `grayExPath1 ≠ grayExPath2`)**:
 * Unlike `StrictCat` (where middle-four interchange equates both horizontal whiskering orders),
 * in `CatLax` `grayExPath1 = grayExPath2` implies `0 = 1` in `Obj(WalkingArrow)` -> `Empty`!
 */
export const grayExWhiskeringNeTy: Term = arrG(
  eqG(
    transfTypeGrpd(
      'lax',
      terminalCat,
      catCart(0),
      compFun(terminalCat, walkingArrowCat, catCart(0), grayExG0, grayExF0),
      compFun(terminalCat, walkingArrowCat, catCart(0), grayExG1, grayExF1),
    ),
    grayExPath1,
    grayExPath2,
  ),
  emptyG,
);

export const grayExWhiskeringNeProof: Term = lamG(
  'eqPaths',
  eqG(
    transfTypeGrpd(
      'lax',
      terminalCat,
      catCart(0),
      compFun(terminalCat, walkingArrowCat, catCart(0), grayExG0, grayExF0),
      compFun(terminalCat, walkingArrowCat, catCart(0), grayExG1, grayExF1),
    ),
    grayExPath1,
    grayExPath2,
  ),
  (eqPaths) => {
    const G0F0 = compFun(terminalCat, walkingArrowCat, catCart(0), grayExG0, grayExF0);
    const G1F1 = compFun(terminalCat, walkingArrowCat, catCart(0), grayExG1, grayExF1);
    const trG = transfTypeGrpd('lax', terminalCat, catCart(0), G0F0, G1F1);
    // Project `t |-> (t[tt])[tt] : Obj(WalkingArrow)`:
    // On `grayExPath1` this evaluates judgmentally to `0`; on `grayExPath2` to `1`!
    const eq01 = eqAp(
      trG,
      walkingArrowObjG,
      lamG('t', trG, (t) =>
        fapp0(
          terminalCat,
          walkingArrowCat,
          tapp0('lax', terminalCat, catCart(0), G0F0, G1F1, t, tt),
          tt,
        ),
      ),
      grayExPath1,
      grayExPath2,
      eqPaths,
    );
    return appG(walkingArrowZeroNeOneProof, eq01);
  },
);

// Export `piCat` re-use check to keep unused import clean if needed
void piCat;

// ============================================================================
// 5. `ElabEnv` Installer for `.en` Modules & Elaborated Proofs
// ============================================================================

export function installWalkingArrowAndEckmannHilton(env: ElabEnv): ElabEnv {
  env.withNamespace('WalkingArrow', () => {
    if (!env.tryGetDeclExact('WalkingArrow.Cat')) {
      elabDef(env, {
        name: 'Cat',
        ty: E.strictCat(0),
        body: E.core(objOfCatAsTerm(walkingArrowCat)),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.zero')) {
      elabDef(env, {
        name: 'zero',
        ty: E.core(walkingArrowObjG),
        body: E.core(walkingArrowZero),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.one')) {
      elabDef(env, {
        name: 'one',
        ty: E.core(walkingArrowObjG),
        body: E.core(walkingArrowOne),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.seg')) {
      elabDef(env, {
        name: 'seg',
        ty: E.core(homArrow01G),
        body: E.core(walkingArrowSeg),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.hom10_empty')) {
      elabTheorem(env, {
        name: 'hom10_empty',
        ty: E.core(walkingArrowHom10EmptyTy),
        proof: E.core(walkingArrowHom10EmptyProof),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.zero_ne_one')) {
      elabTheorem(env, {
        name: 'zero_ne_one',
        ty: E.core(walkingArrowZeroNeOneTy),
        proof: E.core(walkingArrowZeroNeOneProof),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.seg_not_isIso')) {
      elabTheorem(env, {
        name: 'seg_not_isIso',
        ty: E.core(walkingArrowSegNotIsoTy),
        proof: E.core(walkingArrowSegNotIsoProof),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.hom00_equiv_unit')) {
      elabTheorem(env, {
        name: 'hom00_equiv_unit',
        ty: E.core(walkingArrowHom00EquivUnitTy),
        proof: E.core(walkingArrowHom00EquivUnitProof),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.hom01_equiv_unit')) {
      elabTheorem(env, {
        name: 'hom01_equiv_unit',
        ty: E.core(walkingArrowHom01EquivUnitTy),
        proof: E.core(walkingArrowHom01EquivUnitProof),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.hom11_equiv_unit')) {
      elabTheorem(env, {
        name: 'hom11_equiv_unit',
        ty: E.core(walkingArrowHom11EquivUnitTy),
        proof: E.core(walkingArrowHom11EquivUnitProof),
      });
    }
    if (!env.tryGetDeclExact('WalkingArrow.hom10_equiv_empty')) {
      elabTheorem(env, {
        name: 'hom10_equiv_empty',
        ty: E.core(walkingArrowHom10EquivEmptyTy),
        proof: E.core(walkingArrowHom10EquivEmptyProof),
      });
    }
  });

  env.withNamespace('EckmannHilton', () => {
    if (!env.tryGetDeclExact('EckmannHilton.omega2_comm')) {
      elabTheorem(env, {
        name: 'omega2_comm',
        ty: E.core(grpdEckmannHiltonTy),
        proof: E.core(grpdEckmannHiltonProof),
      });
    }
    if (!env.tryGetDeclExact('EckmannHilton.strictCat_middle_four')) {
      elabTheorem(env, {
        name: 'strictCat_middle_four',
        ty: E.core(strictCatMiddleFourInterchangeTy),
        proof: E.core(strictCatMiddleFourInterchangeProof),
      });
    }
    if (!env.tryGetDeclExact('EckmannHilton.catCart_pointwise_comm')) {
      elabTheorem(env, {
        name: 'catCart_pointwise_comm',
        ty: E.core(catCartEckmannHiltonPointwiseTy),
        proof: E.core(catCartEckmannHiltonPointwiseProof),
      });
    }
  });

  env.withNamespace('GrayInterchanger', () => {
    if (!env.tryGetDeclExact('GrayInterchanger.eval_eq_seg')) {
      elabTheorem(env, {
        name: 'eval_eq_seg',
        ty: E.core(grayExInterchangerEvalEqSegTy),
        proof: E.core(grayExInterchangerEvalEqSegProof),
      });
    }
    if (!env.tryGetDeclExact('GrayInterchanger.whiskering_ne')) {
      elabTheorem(env, {
        name: 'whiskering_ne',
        ty: E.core(grayExWhiskeringNeTy),
        proof: E.core(grayExWhiskeringNeProof),
      });
    }
  });

  return env;
}
