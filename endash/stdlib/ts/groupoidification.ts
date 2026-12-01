/**
 * Phase P3 Standard Library — Book Chapter 27: Free Inversion, Groupoidification HIT,
 * Universal Theorem 27.1, Circle & Interval Recoveries, Non-Set Soundness (`NC-12a`),
 * Source Functoriality, 1-Groupoid Reflection, and `Groupoidify ⊣ Path`
 * (`endash/src/stdlib/groupoidification.ts`).
 *
 * Upstream mathematical authorities:
 *   - `emdash2/book/chapters/27-free-inversion-and-groupoidification.md`
 *   - `emdash2/emdash3_2_groupoidification_hit.lp`
 *   - `emdash2/emdash3_2_groupoidification_universality.lp`
 *   - `emdash2/emdash3_2_groupoidification_interval_recovery.lp`
 *
 * Every theorem in this module is kernel-verified with **0 axioms** (`axiomsUsed.size === 0`).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  catAsTerm,
  catCart,
  circleBase,
  circleG,
  circleInd,
  circleIndLoopBeta,
  circleIsGroupoid,
  circleLoop,
  coeG,
  compFun,
  constCatFam,
  coreInclFun,
  dualFun,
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
  fstG,
  funCat,
  globalRef,
  groupoidifyG,
  groupoidifyHomotopy,
  groupoidifyIsGroupoid,
  groupoidifyPt,
  groupoidifyRec,
  groupoidifyRecBeta,
  groupoidifyUnitFun,
  grpdU,
  homCat,
  idFun,
  lamFun,
  lamG,
  objGrpd,
  opCat,
  pairG,
  pathCat,
  pathMapFun,
  piFunext,
  piG,
  postcompFun,
  precompFun,
  refl,
  sigmaG,
  sndG,
  strictCatU,
  tapp0,
  termCat,
  terminalCat,
  tlaxity,
  tt,
  unitG,
  walkingArrowCat,
  walkingArrowIndTransf,
  walkingArrowOne,
  walkingArrowRec,
  walkingArrowSeg,
  walkingArrowZero,
  walkingBase,
  walkingEndCat,
  walkingLoop,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { DUAL_OP } from '../../prebuilt/types/duality';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  isIsoCellG,
  isSetGrpdG,
  mkTypeEquiv,
  pathRightInvCancel,
  typeEquivG,
} from './equiv';
import { installHottCircle, pathLeftInvCancel } from './hott_circle';
import { installNatLemmas } from './nat_lemmas';
import { installPrelude } from './prelude';
import { unitIsSetProof, unitIsSetTy } from './univalent_sip_dagger';
import { walkingIndSec, walkingRec } from './walking_end';

// ============================================================================
// 1. Canonical Predicates & `Groupoidify` Combinators
// ============================================================================

/** HoTT 1-groupoid predicate `IsGroupoidGrpd(G) := Π (x y : G), IsSetGrpd(x =_G y)`. */
export function isGroupoidGrpdG(G: Term): Term {
  return piG('x', G, (x) => piG('y', G, (y) => isSetGrpdG(eqG(G, x, y))));
}

/** Strict functor carrier `Obj(FunctorCat('cart', dom, cod))`. */
export function strictFunTypeG(dom: CatTerm, cod: CatTerm): Term {
  return objGrpd(funCat('cart', dom, cod));
}

/** Edge action `η_C(f) : pt(C, x) =_{Groupoidify C} pt(C, y)` of the localization unit. */
export function groupoidifyUnitEdge(C: CatTerm, x: Term, y: Term, f: Term): Term {
  return fappCell(C, pathCat(groupoidifyG(C)), groupoidifyUnitFun(C), x, y, f);
}

/** Restriction `(Groupoidify C -> G) -> Functor(C, Path G)` via `Path_map(g) ∘ η_C`. */
export function groupoidifyRestrict(C: CatTerm, G: Term, g: Term): Term {
  return compFun(
    C,
    pathCat(groupoidifyG(C)),
    pathCat(G),
    pathMapFun(groupoidifyG(C), G, g),
    groupoidifyUnitFun(C),
  );
}

/** Kan extension `Functor(C, Path G) -> (Groupoidify C -> G)` via `groupoidifyRec`. */
export function groupoidifyExtend(C: CatTerm, G: Term, F: Term): Term {
  return lamG('u', groupoidifyG(C), (u) => groupoidifyRec(C, G, F, u));
}

/**
 * Reusable naturality-to-homotopy combinator:
 * Any lax transformation `α : Transf('lax', C, Path G, restrict(m1), restrict(m2))`
 * into `Path G` (where `G` is a 1-groupoid `hG : IsGroupoidGrpd G`) canonically induces
 * the pointwise homotopy `Π (u : Groupoidify C), m1 u =_G m2 u`!
 */
export function homotopyFromLaxPathTransf(
  C: CatTerm,
  G: Term,
  hG: Term,
  m1: Term,
  m2: Term,
  alpha: Term,
): Term {
  const GrpC = groupoidifyG(C);
  const ObjC = objGrpd(C);
  const pathG = pathCat(G);
  const F1 = groupoidifyRestrict(C, G, m1);
  const F2 = groupoidifyRestrict(C, G, m2);
  const ptEq = lamG('x', ObjC, (x) => tapp0('lax', C, pathG, F1, F2, alpha, x));
  const edgeNat = lamG('x', ObjC, (x) =>
    lamG('y', ObjC, (y) =>
      lamG('f', objGrpd(homCat(C, x, y)), (f) => {
        const homXY = homCat(C, x, y);
        const f1x = fapp0(C, pathG, F1, x);
        const f1y = fapp0(C, pathG, F1, y);
        const f2x = fapp0(C, pathG, F2, x);
        const f2y = fapp0(C, pathG, F2, y);
        const homCod = homCat(pathG, f1x, f2y);
        const hx = tapp0('lax', C, pathG, F1, F2, alpha, x);
        const hy = tapp0('lax', C, pathG, F1, F2, alpha, y);
        const postLeft = compFun(
          homXY,
          homCat(pathG, f2x, f2y),
          homCod,
          precompFun(pathG, f1x, f2x, f2y, hx),
          fapp1(C, pathG, F2, x, y),
        );
        const preRight = compFun(
          homXY,
          homCat(pathG, f1x, f1y),
          homCod,
          postcompFun(pathG, f1x, f1y, f2y, hy),
          fapp1(C, pathG, F1, x, y),
        );
        const laxTransf = tlaxity('lax', C, pathG, F1, F2, alpha, x, y);
        const raw2Cell = tapp0('lax', homXY, homCod, postLeft, preRight, laxTransf, f);
        const sqLhs = eqTrans(
          G,
          f1x,
          f1y,
          f2y,
          hy,
          eqAp(GrpC, G, m1, groupoidifyPt(C, x), groupoidifyPt(C, y), groupoidifyUnitEdge(C, x, y, f)),
        );
        const sqRhs = eqTrans(
          G,
          f1x,
          f2x,
          f2y,
          eqAp(GrpC, G, m2, groupoidifyPt(C, x), groupoidifyPt(C, y), groupoidifyUnitEdge(C, x, y, f)),
          hx,
        );
        return eqSym(eqG(G, f1x, f2y), sqRhs, sqLhs, raw2Cell);
      }),
    ),
  );
  return lamG('u', GrpC, (u) => groupoidifyHomotopy(C, G, hG, m1, m2, ptEq, edgeNat, u));
}

// ============================================================================
// 2. Theorem 27.1: Universal Property `(Groupoidify C -> G) ≃ Functor(C, Path G)`
// ============================================================================

export const groupoidifyUniversalEquivTy: Term = piG('C', strictCatU(0), (C) =>
  piG('G', grpdU(0), (G) =>
    arrG(
      isGroupoidGrpdG(G),
      typeEquivG(arrG(groupoidifyG(termCat(C)), G), strictFunTypeG(termCat(C), pathCat(G))),
    ),
  ),
);

export const groupoidifyUniversalEquivDefFn: Term = lamG('C', strictCatU(0), (C) =>
  lamG('G', grpdU(0), (G) =>
    lamG('hG', isGroupoidGrpdG(G), (hG) => {
      const cCat = termCat(C);
      const GrpC = groupoidifyG(cCat);
      const MapTy = arrG(GrpC, G);
      const FunTy = strictFunTypeG(cCat, pathCat(G));
      const toFn = lamG('g', MapTy, (g) => groupoidifyRestrict(cCat, G, g));
      const fromFn = lamG('F', FunTy, (F) => groupoidifyExtend(cCat, G, F));
      const leftInv = lamG('g', MapTy, (g) => {
        const extG = appG(fromFn, appG(toFn, g));
        const ObjC = objGrpd(cCat);
        const ptEq = lamG('x', ObjC, (x) => refl(G, appG(g, groupoidifyPt(cCat, x))));
        const edgeNat = lamG('x', ObjC, (x) =>
          lamG('y', ObjC, (y) =>
            lamG('f', objGrpd(homCat(cCat, x, y)), (f) =>
              groupoidifyRecBeta(cCat, G, groupoidifyRestrict(cCat, G, g), x, y, f),
            ),
          ),
        );
        return piFunext(
          'u',
          GrpC,
          () => G,
          extG,
          g,
          lamG('u', GrpC, (u) => groupoidifyHomotopy(cCat, G, hG, extG, g, ptEq, edgeNat, u)),
        );
      });
      const rightInv = lamG('F', FunTy, (F) => refl(FunTy, F));
      return mkTypeEquiv(MapTy, FunTy, toFn, fromFn, leftInv, rightInv);
    }),
  ),
);

export const groupoidifyUniversalEquivProof: Term = groupoidifyUniversalEquivDefFn;

// ============================================================================
// 3. Every Image `η_C(f)` is a Categorical Isomorphism & `WalkingEnd` Non-Setness (`NC-12a`)
// ============================================================================

/** Every arrow `f : Hom_C(x, y)` maps under `η_C` to an invertible cell in `Path(Groupoidify C)`. */
export const groupoidifyUnitEdgeIsIsoTy: Term = piG('C', strictCatU(0), (C) => {
  const cCat = termCat(C);
  const ObjC = objGrpd(cCat);
  return piG('x', ObjC, (x) =>
    piG('y', ObjC, (y) =>
      piG('f', objGrpd(homCat(cCat, x, y)), (f) =>
        isIsoCellG(
          pathCat(groupoidifyG(cCat)),
          groupoidifyPt(cCat, x),
          groupoidifyPt(cCat, y),
          groupoidifyUnitEdge(cCat, x, y, f),
        ),
      ),
    ),
  );
});

export const groupoidifyUnitEdgeIsIsoProof: Term = lamG('C', strictCatU(0), (C) => {
  const cCat = termCat(C);
  const GrpC = groupoidifyG(cCat);
  const ObjC = objGrpd(cCat);
  return lamG('x', ObjC, (x) =>
    lamG('y', ObjC, (y) =>
      lamG('f', objGrpd(homCat(cCat, x, y)), (f) => {
        const px = groupoidifyPt(cCat, x);
        const py = groupoidifyPt(cCat, y);
        const ef = groupoidifyUnitEdge(cCat, x, y, f);
        const invEf = eqSym(GrpC, px, py, ef);
        const eqXX = eqG(GrpC, px, px);
        const eqYY = eqG(GrpC, py, py);
        const rightCancel = eqJ(
          GrpC,
          px,
          ['y0', 'p0'],
          (y0, p0) =>
            eqG(
              eqG(GrpC, y0, y0),
              eqTrans(GrpC, y0, px, y0, p0, eqSym(GrpC, px, y0, p0)),
              refl(GrpC, y0),
            ),
          refl(eqXX, refl(GrpC, px)),
          py,
          ef,
        );
        return pairG(
          'g',
          eqG(GrpC, py, px),
          (g) =>
            sigmaG(
              '_l',
              eqG(eqXX, eqTrans(GrpC, px, py, px, g, ef), refl(GrpC, px)),
              () => eqG(eqYY, eqTrans(GrpC, py, px, py, ef, g), refl(GrpC, py)),
            ),
          invEf,
          pairG(
            '_l',
            eqG(eqXX, eqTrans(GrpC, px, py, px, invEf, ef), refl(GrpC, px)),
            () => eqG(eqYY, eqTrans(GrpC, py, px, py, ef, invEf), refl(GrpC, py)),
            pathLeftInvCancel(GrpC, px, py, ef),
            rightCancel,
          ),
        );
      }),
    ),
  );
});

// ============================================================================
// 4. Theorem 27.2: `Groupoidify(WalkingEnd) ≃ Circle` & `~IsSetGrpd(Groupoidify WalkingEnd)`
// ============================================================================

const GrpWalkingEnd: Term = groupoidifyG(walkingEndCat);
const ptWalkingBase: Term = groupoidifyPt(walkingEndCat, walkingBase);
const etaWalkingLoop: Term = groupoidifyUnitEdge(
  walkingEndCat,
  walkingBase,
  walkingBase,
  walkingLoop,
);

const walkingToPathCircleFun: Term = walkingRec(0, pathCat(circleG), circleBase, circleLoop);

export const groupoidifyWalkingEndToCircleFn: Term = lamG('u', GrpWalkingEnd, (u) =>
  groupoidifyRec(walkingEndCat, circleG, walkingToPathCircleFun, u),
);

export const groupoidifyWalkingEndFromCircleFn: Term = lamG('s', circleG, (s) =>
  circleInd(0, '_s', () => GrpWalkingEnd, ptWalkingBase, etaWalkingLoop, s),
);

/**
 * **`NC-12a` Soundness Control**:
 * `Groupoidify(WalkingEnd)` is a genuine non-discrete 1-groupoid (`IsSetGrpd(Groupoidify WalkingEnd) -> Empty`)!
 */
export const groupoidifyWalkingEndNotSetTy: Term = arrG(isSetGrpdG(GrpWalkingEnd), emptyG);

export const groupoidifyWalkingEndNotSetProof: Term = lamG(
  'hSet',
  isSetGrpdG(GrpWalkingEnd),
  (hSet) => {
    const loopTyW = eqG(GrpWalkingEnd, ptWalkingBase, ptWalkingBase);
    const loopTyC = eqG(circleG, circleBase, circleBase);
    const toC = globalRef('Groupoidify.walkingEndToCircle');
    const etaEqRefl = appG(hSet, ptWalkingBase, ptWalkingBase, etaWalkingLoop, refl(GrpWalkingEnd, ptWalkingBase));
    const apToEqRefl = eqAp(
      loopTyW,
      loopTyC,
      lamG('p', loopTyW, (p) => eqAp(GrpWalkingEnd, circleG, toC, ptWalkingBase, ptWalkingBase, p)),
      etaWalkingLoop,
      refl(GrpWalkingEnd, ptWalkingBase),
      etaEqRefl,
    );
    const recBeta = groupoidifyRecBeta(
      walkingEndCat,
      circleG,
      walkingToPathCircleFun,
      walkingBase,
      walkingBase,
      walkingLoop,
    );
    const circleLoopEqRefl = eqTrans(
      loopTyC,
      circleLoop,
      eqAp(GrpWalkingEnd, circleG, toC, ptWalkingBase, ptWalkingBase, etaWalkingLoop),
      refl(circleG, circleBase),
      apToEqRefl,
      eqSym(
        loopTyC,
        eqAp(GrpWalkingEnd, circleG, toC, ptWalkingBase, ptWalkingBase, etaWalkingLoop),
        circleLoop,
        recBeta,
      ),
    );
    return appG(globalRef('Circle.loop_ne_refl'), circleLoopEqRefl);
  },
);

/**
 * Helper 1: `apd` at a constant motive `_ => B` equals `eqAp` (1-step `eqJ`).
 */
function apdConstEqAp0(A: Term, B: Term, f: Term, x: Term, y: Term, p: Term): Term {
  const apdAt = (y0: Term, p0: Term): Term =>
    eqJ(
      A,
      x,
      ['y1', 'p1'],
      (y1, p1) =>
        eqG(
          B,
          coeG(0, B, B, eqAp(A, grpdU(0), lamG('_', A, () => B), x, y1, p1), appG(f, x)),
          appG(f, y1),
        ),
      refl(B, appG(f, x)),
      y0,
      p0,
    );
  return eqJ(
    A,
    x,
    ['y0', 'p0'],
    (y0, p0) => eqG(eqG(B, appG(f, x), appG(f, y0)), apdAt(y0, p0), eqAp(A, B, f, x, y0, p0)),
    refl(eqG(B, appG(f, x), appG(f, x)), refl(B, appG(f, x))),
    y,
    p,
  );
}

/**
 * Helper 2: Transport in `s |-> k1(s) =_A k2(s)` along `p : s0 =_A s1` equals
 * `ap(k2, p) ∙ q0 ∙ sym(ap(k1, p))` (1-step `eqJ`).
 */
const coeHomotopyEqTy: Term = piG('A', grpdU(0), (A) =>
  piG('k1', arrG(A, A), (k1) =>
    piG('k2', arrG(A, A), (k2) =>
      piG('s0', A, (s0) =>
        piG('s1', A, (s1) =>
          piG('p', eqG(A, s0, s1), (p) =>
            piG('q0', eqG(A, appG(k1, s0), appG(k2, s0)), (q0) => {
              const fam = lamG('s', A, (s) => eqG(A, appG(k1, s), appG(k2, s)));
              const lhs = coeG(
                0,
                eqG(A, appG(k1, s0), appG(k2, s0)),
                eqG(A, appG(k1, s1), appG(k2, s1)),
                eqAp(A, grpdU(0), fam, s0, s1, p),
                q0,
              );
              const symAp1 = eqSym(
                A,
                appG(k1, s0),
                appG(k1, s1),
                eqAp(A, A, k1, s0, s1, p),
              );
              const rhs = eqTrans(
                A,
                appG(k1, s1),
                appG(k2, s0),
                appG(k2, s1),
                eqAp(A, A, k2, s0, s1, p),
                eqTrans(A, appG(k1, s1), appG(k1, s0), appG(k2, s0), q0, symAp1),
              );
              return eqG(eqG(A, appG(k1, s1), appG(k2, s1)), lhs, rhs);
            }),
          ),
        ),
      ),
    ),
  ),
);

const coeHomotopyEqProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('k1', arrG(A, A), (k1) =>
    lamG('k2', arrG(A, A), (k2) =>
      lamG('s0', A, (s0) =>
        lamG('s1', A, (s1) =>
          lamG('p', eqG(A, s0, s1), (p) =>
            lamG('q0', eqG(A, appG(k1, s0), appG(k2, s0)), (q0) => {
              const fam = lamG('s', A, (s) => eqG(A, appG(k1, s), appG(k2, s)));
              return eqJ(
                A,
                s0,
                ['y', 'py'],
                (y, py) => {
                  const lhs = coeG(
                    0,
                    eqG(A, appG(k1, s0), appG(k2, s0)),
                    eqG(A, appG(k1, y), appG(k2, y)),
                    eqAp(A, grpdU(0), fam, s0, y, py),
                    q0,
                  );
                  const symAp1 = eqSym(
                    A,
                    appG(k1, s0),
                    appG(k1, y),
                    eqAp(A, A, k1, s0, y, py),
                  );
                  const rhs = eqTrans(
                    A,
                    appG(k1, y),
                    appG(k2, s0),
                    appG(k2, y),
                    eqAp(A, A, k2, s0, y, py),
                    eqTrans(A, appG(k1, y), appG(k1, s0), appG(k2, s0), q0, symAp1),
                  );
                  return eqG(eqG(A, appG(k1, y), appG(k2, y)), lhs, rhs);
                },
                refl(eqG(A, appG(k1, s0), appG(k2, s0)), q0),
                s1,
                p,
              );
            }),
          ),
        ),
      ),
    ),
  ),
);

/**
 * Helper 3: Conjugate-to-square rearrangement `(q ∙ hx ∙ sym(p) = hy) -> (hy ∙ p = q ∙ hx)`
 * proved in 1 step by `eqJ` on `p : a0 =_G a1`!
 */
const conjEqToSquareTy: Term = piG('G', grpdU(0), (G) =>
  piG('a0', G, (a0) =>
    piG('a1', G, (a1) =>
      piG('b0', G, (b0) =>
        piG('b1', G, (b1) =>
          piG('p', eqG(G, a0, a1), (p) =>
            piG('q', eqG(G, b0, b1), (q) =>
              piG('hx', eqG(G, a0, b0), (hx) =>
                piG('hy', eqG(G, a1, b1), (hy) =>
                  arrG(
                    eqG(
                      eqG(G, a1, b1),
                      eqTrans(
                        G,
                        a1,
                        b0,
                        b1,
                        q,
                        eqTrans(G, a1, a0, b0, hx, eqSym(G, a0, a1, p)),
                      ),
                      hy,
                    ),
                    eqG(
                      eqG(G, a0, b1),
                      eqTrans(G, a0, a1, b1, hy, p),
                      eqTrans(G, a0, b0, b1, q, hx),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

const conjEqToSquareProof: Term = lamG('G', grpdU(0), (G) =>
  lamG('a0', G, (a0) =>
    lamG('a1', G, (a1) =>
      lamG('b0', G, (b0) =>
        lamG('b1', G, (b1) =>
          lamG('p', eqG(G, a0, a1), (p) =>
            eqJ(
              G,
              a0,
              ['a1v', 'pv'],
              (a1v, pv) =>
                piG('q', eqG(G, b0, b1), (q) =>
                  piG('hx', eqG(G, a0, b0), (hx) =>
                    piG('hy', eqG(G, a1v, b1), (hy) =>
                      arrG(
                        eqG(
                          eqG(G, a1v, b1),
                          eqTrans(
                            G,
                            a1v,
                            b0,
                            b1,
                            q,
                            eqTrans(G, a1v, a0, b0, hx, eqSym(G, a0, a1v, pv)),
                          ),
                          hy,
                        ),
                        eqG(
                          eqG(G, a0, b1),
                          eqTrans(G, a0, a1v, b1, hy, pv),
                          eqTrans(G, a0, b0, b1, q, hx),
                        ),
                      ),
                    ),
                  ),
                ),
              // At `pv = refl(G, a0)`, `q ∙ (hx ∙ sym(refl)) ≡ q ∙ hx` and `hy ∙ refl ≡ hy`,
              // so `h : q ∙ hx = hy` gives `hy = q ∙ hx` directly via `eqSym`!
              lamG('q', eqG(G, b0, b1), (q) =>
                lamG('hx', eqG(G, a0, b0), (hx) =>
                  lamG('hy', eqG(G, a0, b1), (hy) =>
                    lamG('h', eqG(eqG(G, a0, b1), eqTrans(G, a0, b0, b1, q, hx), hy), (h) =>
                      eqSym(eqG(G, a0, b1), eqTrans(G, a0, b0, b1, q, hx), hy, h),
                    ),
                  ),
                ),
              ),
              a1,
              p,
            ),
          ),
        ),
      ),
    ),
  ),
);

/** `fromCircleLoopBeta : eqAp(fromCircle, circleLoop) = etaWalkingLoop` */
const fromCircleLoopBetaTy: Term = eqG(
  eqG(GrpWalkingEnd, ptWalkingBase, ptWalkingBase),
  eqAp(
    circleG,
    GrpWalkingEnd,
    globalRef('Groupoidify.walkingEndFromCircle'),
    circleBase,
    circleBase,
    circleLoop,
  ),
  etaWalkingLoop,
);

const fromCircleLoopBetaProof: Term = (() => {
  const fromC = globalRef('Groupoidify.walkingEndFromCircle');
  const eqTy = eqG(GrpWalkingEnd, ptWalkingBase, ptWalkingBase);
  const rawBeta = circleIndLoopBeta(0, '_s', () => GrpWalkingEnd, ptWalkingBase, etaWalkingLoop);
  const apdEq = apdConstEqAp0(circleG, GrpWalkingEnd, fromC, circleBase, circleBase, circleLoop);
  const apdVal = eqJ(
    circleG,
    circleBase,
    ['y1', 'p1'],
    (y1, p1) =>
      eqG(
        GrpWalkingEnd,
        coeG(
          0,
          GrpWalkingEnd,
          GrpWalkingEnd,
          eqAp(circleG, grpdU(0), lamG('_', circleG, () => GrpWalkingEnd), circleBase, y1, p1),
          ptWalkingBase,
        ),
        appG(fromC, y1),
      ),
    refl(GrpWalkingEnd, ptWalkingBase),
    circleBase,
    circleLoop,
  );
  return eqTrans(
    eqTy,
    eqAp(circleG, GrpWalkingEnd, fromC, circleBase, circleBase, circleLoop),
    apdVal,
    etaWalkingLoop,
    rawBeta,
    eqSym(
      eqTy,
      apdVal,
      eqAp(circleG, GrpWalkingEnd, fromC, circleBase, circleBase, circleLoop),
      apdEq,
    ),
  );
})();

export const groupoidifyWalkingEndEquivCircleTy: Term = typeEquivG(GrpWalkingEnd, circleG);

export const groupoidifyWalkingEndEquivCircleProof: Term = (() => {
  const toC = globalRef('Groupoidify.walkingEndToCircle');
  const fromC = globalRef('Groupoidify.walkingEndFromCircle');
  const loopTyW = eqG(GrpWalkingEnd, ptWalkingBase, ptWalkingBase);
  const loopTyC = eqG(circleG, circleBase, circleBase);

  // 1. Right inverse: `Π (s : Circle), toC(fromC(s)) =_{Circle} s`
  const compCF = lamG('s', circleG, (s) => appG(toC, appG(fromC, s)));
  const idC = lamG('s', circleG, (s) => s);
  const toLoopBeta = groupoidifyRecBeta(
    walkingEndCat,
    circleG,
    walkingToPathCircleFun,
    walkingBase,
    walkingBase,
    walkingLoop,
  );
  // `eqAp(compCF, circleLoop) ≡ eqAp(toC, eqAp(fromC, circleLoop)) = eqAp(toC, etaWalkingLoop) = circleLoop`
  const apCompOnLoop = eqAp(circleG, circleG, compCF, circleBase, circleBase, circleLoop);
  const apCompStep1 = eqAp(
    loopTyW,
    loopTyC,
    lamG('p', loopTyW, (p) => eqAp(GrpWalkingEnd, circleG, toC, ptWalkingBase, ptWalkingBase, p)),
    eqAp(circleG, GrpWalkingEnd, fromC, circleBase, circleBase, circleLoop),
    etaWalkingLoop,
    globalRef('Groupoidify.__fromCircleLoopBeta'),
  );
  const apCompEqLoop = eqTrans(
    loopTyC,
    apCompOnLoop,
    eqAp(GrpWalkingEnd, circleG, toC, ptWalkingBase, ptWalkingBase, etaWalkingLoop),
    circleLoop,
    toLoopBeta,
    apCompStep1,
  );
  const coeAtRefl = appG(
    globalRef('Groupoidify.__coeHomotopyEq'),
    circleG,
    compCF,
    idC,
    circleBase,
    circleBase,
    circleLoop,
    refl(circleG, circleBase),
  );
  const whiskerSym = eqAp(
    loopTyC,
    loopTyC,
    lamG('r', loopTyC, (r) =>
      eqTrans(
        circleG,
        circleBase,
        circleBase,
        circleBase,
        circleLoop,
        eqSym(circleG, circleBase, circleBase, r),
      ),
    ),
    apCompOnLoop,
    circleLoop,
    apCompEqLoop,
  );
  const loopCancelC = pathRightInvCancel(circleG, circleBase, circleBase, circleLoop);
  const loopOverC = eqTrans(
    loopTyC,
    coeG(
      0,
      loopTyC,
      loopTyC,
      eqAp(
        circleG,
        grpdU(0),
        lamG('s', circleG, (s) => eqG(circleG, appG(compCF, s), s)),
        circleBase,
        circleBase,
        circleLoop,
      ),
      refl(circleG, circleBase),
    ),
    eqTrans(
      circleG,
      circleBase,
      circleBase,
      circleBase,
      circleLoop,
      eqSym(circleG, circleBase, circleBase, circleLoop),
    ),
    refl(circleG, circleBase),
    loopCancelC,
    eqTrans(
      loopTyC,
      coeG(
        0,
        loopTyC,
        loopTyC,
        eqAp(
          circleG,
          grpdU(0),
          lamG('s', circleG, (s) => eqG(circleG, appG(compCF, s), s)),
          circleBase,
          circleBase,
          circleLoop,
        ),
        refl(circleG, circleBase),
      ),
      eqTrans(
        circleG,
        circleBase,
        circleBase,
        circleBase,
        circleLoop,
        eqSym(circleG, circleBase, circleBase, apCompOnLoop),
      ),
      eqTrans(
        circleG,
        circleBase,
        circleBase,
        circleBase,
        circleLoop,
        eqSym(circleG, circleBase, circleBase, circleLoop),
      ),
      whiskerSym,
      coeAtRefl,
    ),
  );
  const rightInv = lamG('s', circleG, (s) =>
    circleInd(
      0,
      's0',
      (s0) => eqG(circleG, appG(compCF, s0), s0),
      refl(circleG, circleBase),
      loopOverC,
      s,
    ),
  );

  // 2. Left inverse: `Π (u : Groupoidify WalkingEnd), fromC(toC(u)) =_{GrpW} u`
  const compFC = lamG('u', GrpWalkingEnd, (u) => appG(fromC, appG(toC, u)));
  const idW = lamG('u', GrpWalkingEnd, (u) => u);
  const F1 = groupoidifyRestrict(walkingEndCat, GrpWalkingEnd, compFC);
  const F2 = groupoidifyUnitFun(walkingEndCat);
  const pathGrpW = pathCat(GrpWalkingEnd);
  const F1Inv = dualFun(
    DUAL_OP,
    walkingEndCat,
    opCat(pathGrpW),
    compFun(
      walkingEndCat,
      pathGrpW,
      opCat(pathGrpW),
      coreInclFun(opCat(pathGrpW)),
      F1,
    ),
  );
  const EqFam = lamFun('x', walkingEndCat, catCart(0), (x) =>
    catAsTerm(
      homCat(
        pathGrpW,
        fapp0(opCat(walkingEndCat), pathGrpW, F1Inv, x),
        fapp0(walkingEndCat, pathGrpW, F2, x),
      ),
    ),
  );
  // `ap(compFC, etaWalkingLoop) = ap(fromC, ap(toC, etaWalkingLoop)) = ap(fromC, circleLoop) = etaWalkingLoop`
  const apFCOnEta = eqAp(GrpWalkingEnd, GrpWalkingEnd, compFC, ptWalkingBase, ptWalkingBase, etaWalkingLoop);
  const apFCStep1 = eqAp(
    loopTyC,
    loopTyW,
    lamG('q', loopTyC, (q) => eqAp(circleG, GrpWalkingEnd, fromC, circleBase, circleBase, q)),
    eqAp(GrpWalkingEnd, circleG, toC, ptWalkingBase, ptWalkingBase, etaWalkingLoop),
    circleLoop,
    toLoopBeta,
  );
  const apFCEqEta = eqTrans(
    loopTyW,
    apFCOnEta,
    eqAp(circleG, GrpWalkingEnd, fromC, circleBase, circleBase, circleLoop),
    etaWalkingLoop,
    globalRef('Groupoidify.__fromCircleLoopBeta'),
    apFCStep1,
  );
  const whiskerSymW = eqAp(
    loopTyW,
    loopTyW,
    lamG('r', loopTyW, (r) =>
      eqTrans(
        GrpWalkingEnd,
        ptWalkingBase,
        ptWalkingBase,
        ptWalkingBase,
        etaWalkingLoop,
        eqSym(GrpWalkingEnd, ptWalkingBase, ptWalkingBase, r),
      ),
    ),
    apFCOnEta,
    etaWalkingLoop,
    apFCEqEta,
  );
  const loopArrowW = eqTrans(
    loopTyW,
    eqTrans(
      GrpWalkingEnd,
      ptWalkingBase,
      ptWalkingBase,
      ptWalkingBase,
      etaWalkingLoop,
      eqSym(GrpWalkingEnd, ptWalkingBase, ptWalkingBase, apFCOnEta),
    ),
    eqTrans(
      GrpWalkingEnd,
      ptWalkingBase,
      ptWalkingBase,
      ptWalkingBase,
      etaWalkingLoop,
      eqSym(GrpWalkingEnd, ptWalkingBase, ptWalkingBase, etaWalkingLoop),
    ),
    refl(GrpWalkingEnd, ptWalkingBase),
    pathRightInvCancel(GrpWalkingEnd, ptWalkingBase, ptWalkingBase, etaWalkingLoop),
    whiskerSymW,
  );
  const secW = walkingIndSec(0, EqFam, refl(GrpWalkingEnd, ptWalkingBase), loopArrowW);
  const const1W = constCatFam(0, walkingEndCat, terminalCat);
  const ObjW = objGrpd(walkingEndCat);
  const ptEqW = lamG('x', ObjW, (x) =>
    fapp0(
      terminalCat,
      fibreCat(0, walkingEndCat, EqFam, x),
      tapp0('lax', walkingEndCat, catCart(0), const1W, EqFam, secW, x),
      tt,
    ),
  );
  const edgeNatW = lamG('x', ObjW, (x) =>
    lamG('y', ObjW, (y) =>
      lamG('f', objGrpd(homCat(walkingEndCat, x, y)), (f) => {
        const homXY = homCat(walkingEndCat, x, y);
        const fibX = fibreCat(0, walkingEndCat, EqFam, x);
        const fibY = fibreCat(0, walkingEndCat, EqFam, y);
        const homCart1Y = homCat(catCart(0), catAsTerm(terminalCat), catAsTerm(fibY));
        const secX = tapp0('lax', walkingEndCat, catCart(0), const1W, EqFam, secW, x);
        const secY = tapp0('lax', walkingEndCat, catCart(0), const1W, EqFam, secW, y);
        const postLeft = compFun(
          homXY,
          homCat(catCart(0), catAsTerm(fibX), catAsTerm(fibY)),
          homCart1Y,
          precompFun(catCart(0), catAsTerm(terminalCat), catAsTerm(fibX), catAsTerm(fibY), secX),
          fapp1(walkingEndCat, catCart(0), EqFam, x, y),
        );
        const preRight = compFun(
          homXY,
          homCat(catCart(0), catAsTerm(terminalCat), catAsTerm(terminalCat)),
          homCart1Y,
          postcompFun(catCart(0), catAsTerm(terminalCat), catAsTerm(terminalCat), catAsTerm(fibY), secY),
          fapp1(walkingEndCat, catCart(0), const1W, x, y),
        );
        const laxAtF = tapp0(
          'lax',
          homXY,
          homCart1Y,
          postLeft,
          preRight,
          tlaxity('lax', walkingEndCat, catCart(0), const1W, EqFam, secW, x, y),
          f,
        );
        const cohAtTt = tapp0(
          'cart',
          terminalCat,
          fibY,
          fapp0(homXY, homCart1Y, postLeft, f),
          fapp0(homXY, homCart1Y, preRight, f),
          laxAtF,
          tt,
        );
        const px = groupoidifyPt(walkingEndCat, x);
        const py = groupoidifyPt(walkingEndCat, y);
        const ef = groupoidifyUnitEdge(walkingEndCat, x, y, f);
        return appG(
          globalRef('Groupoidify.__conjEqToSquare'),
          GrpWalkingEnd,
          appG(compFC, px),
          appG(compFC, py),
          px,
          py,
          eqAp(GrpWalkingEnd, GrpWalkingEnd, compFC, px, py, ef),
          ef,
          appG(ptEqW, x),
          appG(ptEqW, y),
          cohAtTt,
        );
      }),
    ),
  );
  const leftInv = lamG('u', GrpWalkingEnd, (u) =>
    groupoidifyHomotopy(
      walkingEndCat,
      GrpWalkingEnd,
      groupoidifyIsGroupoid(walkingEndCat),
      compFC,
      idW,
      ptEqW,
      edgeNatW,
      u,
    ),
  );

  return mkTypeEquiv(GrpWalkingEnd, circleG, toC, fromC, leftInv, rightInv);
})();

// ============================================================================
// 5. Theorem 27.3: `Groupoidify(WalkingArrow) ≃ Unit` & Interval Mapping Property
// ============================================================================

const GrpWalkingArrow: Term = groupoidifyG(walkingArrowCat);
const ptArrowZero: Term = groupoidifyPt(walkingArrowCat, walkingArrowZero);
const ptArrowOne: Term = groupoidifyPt(walkingArrowCat, walkingArrowOne);
const etaArrowSeg: Term = groupoidifyUnitEdge(
  walkingArrowCat,
  walkingArrowZero,
  walkingArrowOne,
  walkingArrowSeg,
);

export const groupoidifyWalkingArrowEquivUnitTy: Term = typeEquivG(GrpWalkingArrow, unitG);

export const groupoidifyWalkingArrowEquivUnitProof: Term = (() => {
  const toFn = lamG('_u', GrpWalkingArrow, () => tt);
  const fromFn = lamG('_t', unitG, () => ptArrowZero);
  const rightInv = lamG('_t', unitG, () => refl(unitG, tt));
  const m1 = lamG('_u', GrpWalkingArrow, () => ptArrowZero);
  const m2 = lamG('u', GrpWalkingArrow, (u) => u);
  const alpha = walkingArrowIndTransf(
    'lax',
    pathCat(GrpWalkingArrow),
    groupoidifyRestrict(walkingArrowCat, GrpWalkingArrow, m1),
    groupoidifyRestrict(walkingArrowCat, GrpWalkingArrow, m2),
    refl(GrpWalkingArrow, ptArrowZero),
    etaArrowSeg,
    refl(eqG(GrpWalkingArrow, ptArrowZero, ptArrowOne), etaArrowSeg),
  );
  const leftInv = homotopyFromLaxPathTransf(
    walkingArrowCat,
    GrpWalkingArrow,
    groupoidifyIsGroupoid(walkingArrowCat),
    m1,
    m2,
    alpha,
  );
  return mkTypeEquiv(GrpWalkingArrow, unitG, toFn, fromFn, leftInv, rightInv);
})();

/**
 * Interval Path-Classification Theorem (`emdash3_2_groupoidification_interval_recovery.lp`):
 *   `Π (G : Grpd 0), IsGroupoidGrpd G -> TypeEquiv (Groupoidify WalkingArrow -> G) (Σ (a0 a1 : G), a0 =_G a1)`
 */
export function pathTripleG(G: Term): Term {
  return sigmaG('a0', G, (a0) => sigmaG('a1', G, (a1) => eqG(G, a0, a1)));
}

export const groupoidifyWalkingArrowMapEquivTy: Term = piG('G', grpdU(0), (G) =>
  arrG(isGroupoidGrpdG(G), typeEquivG(arrG(GrpWalkingArrow, G), pathTripleG(G))),
);

export const groupoidifyWalkingArrowMapEquivProof: Term = lamG('G', grpdU(0), (G) =>
  lamG('hG', isGroupoidGrpdG(G), (hG) => {
    const MapTy = arrG(GrpWalkingArrow, G);
    const TripleTy = pathTripleG(G);
    const toFn = lamG('g', MapTy, (g) =>
      pairG(
        'a0',
        G,
        (a0) => sigmaG('a1', G, (a1) => eqG(G, a0, a1)),
        appG(g, ptArrowZero),
        pairG(
          'a1',
          G,
          (a1) => eqG(G, appG(g, ptArrowZero), a1),
          appG(g, ptArrowOne),
          eqAp(GrpWalkingArrow, G, g, ptArrowZero, ptArrowOne, etaArrowSeg),
        ),
      ),
    );
    const fromFn = lamG('tr', TripleTy, (tr) => {
      const a0 = fstG(tr);
      const a1 = fstG(sndG(tr));
      const p = sndG(sndG(tr));
      const F = walkingArrowRec(pathCat(G), a0, a1, p);
      return groupoidifyExtend(walkingArrowCat, G, F);
    });
    const rightInv = lamG('tr', TripleTy, (tr) => {
      const a0 = fstG(tr);
      const a1 = fstG(sndG(tr));
      const p = sndG(sndG(tr));
      const F = walkingArrowRec(pathCat(G), a0, a1, p);
      const extF = groupoidifyExtend(walkingArrowCat, G, F);
      const betaP = groupoidifyRecBeta(
        walkingArrowCat,
        G,
        F,
        walkingArrowZero,
        walkingArrowOne,
        walkingArrowSeg,
      );
      return eqAp(
        eqG(G, a0, a1),
        TripleTy,
        lamG('q', eqG(G, a0, a1), (q) =>
          pairG(
            'x0',
            G,
            (x0) => sigmaG('x1', G, (x1) => eqG(G, x0, x1)),
            a0,
            pairG('x1', G, (x1) => eqG(G, a0, x1), a1, q),
          ),
        ),
        eqAp(GrpWalkingArrow, G, extF, ptArrowZero, ptArrowOne, etaArrowSeg),
        p,
        betaP,
      );
    });
    const leftInv = lamG('g', MapTy, (g) => {
      const a0 = appG(g, ptArrowZero);
      const a1 = appG(g, ptArrowOne);
      const p = eqAp(GrpWalkingArrow, G, g, ptArrowZero, ptArrowOne, etaArrowSeg);
      const Fg = walkingArrowRec(pathCat(G), a0, a1, p);
      const m1 = groupoidifyExtend(walkingArrowCat, G, Fg);
      const betaFg = groupoidifyRecBeta(
        walkingArrowCat,
        G,
        Fg,
        walkingArrowZero,
        walkingArrowOne,
        walkingArrowSeg,
      );
      const alpha = walkingArrowIndTransf(
        'lax',
        pathCat(G),
        groupoidifyRestrict(walkingArrowCat, G, m1),
        groupoidifyRestrict(walkingArrowCat, G, g),
        refl(G, a0),
        refl(G, a1),
        eqSym(
          eqG(G, a0, a1),
          eqAp(GrpWalkingArrow, G, m1, ptArrowZero, ptArrowOne, etaArrowSeg),
          p,
          betaFg,
        ),
      );
      const hom = homotopyFromLaxPathTransf(walkingArrowCat, G, hG, m1, g, alpha);
      return piFunext('u', GrpWalkingArrow, () => G, m1, g, hom);
    });
    return mkTypeEquiv(MapTy, TripleTy, toFn, fromFn, leftInv, rightInv);
  }),
);

// ============================================================================
// 6. Source Functoriality (`groupoidifyMap`, `map_id`, `map_comp`), 1-Groupoid
//    Reflection (`Groupoidify(Path G) ≃ G`), & `Groupoidify ⊣ Path` Naturality + Triangles
// ============================================================================

export function groupoidifyMapTerm(C: CatTerm, D: CatTerm, K: Term): Term {
  const GrpD = groupoidifyG(D);
  return groupoidifyExtend(
    C,
    GrpD,
    compFun(C, D, pathCat(GrpD), groupoidifyUnitFun(D), K),
  );
}

export const groupoidifyMapTy: Term = piG('C', strictCatU(0), (C) =>
  piG('D', strictCatU(0), (D) =>
    arrG(
      strictFunTypeG(termCat(C), termCat(D)),
      arrG(groupoidifyG(termCat(C)), groupoidifyG(termCat(D))),
    ),
  ),
);

export const groupoidifyMapDefFn: Term = lamG('C', strictCatU(0), (C) =>
  lamG('D', strictCatU(0), (D) =>
    lamG('K', strictFunTypeG(termCat(C), termCat(D)), (K) =>
      groupoidifyMapTerm(termCat(C), termCat(D), K),
    ),
  ),
);

export const groupoidifyMapIdTy: Term = piG('C', strictCatU(0), (C) => {
  const cCat = termCat(C);
  const GrpC = groupoidifyG(cCat);
  return eqG(
    arrG(GrpC, GrpC),
    appG(globalRef('Groupoidify.map'), C, C, idFun(cCat)),
    lamG('u', GrpC, (u) => u),
  );
});

export const groupoidifyMapIdProof: Term = lamG('C', strictCatU(0), (C) => {
  const cCat = termCat(C);
  const GrpC = groupoidifyG(cCat);
  const ObjC = objGrpd(cCat);
  const mapId = appG(globalRef('Groupoidify.map'), C, C, idFun(cCat));
  const idFn = lamG('u', GrpC, (u) => u);
  const ptEq = lamG('x', ObjC, (x) => refl(GrpC, groupoidifyPt(cCat, x)));
  const edgeNat = lamG('x', ObjC, (x) =>
    lamG('y', ObjC, (y) =>
      lamG('f', objGrpd(homCat(cCat, x, y)), (f) =>
        groupoidifyRecBeta(
          cCat,
          GrpC,
          compFun(cCat, cCat, pathCat(GrpC), groupoidifyUnitFun(cCat), idFun(cCat)),
          x,
          y,
          f,
        ),
      ),
    ),
  );
  return piFunext(
    'u',
    GrpC,
    () => GrpC,
    mapId,
    idFn,
    lamG('u', GrpC, (u) =>
      groupoidifyHomotopy(cCat, GrpC, groupoidifyIsGroupoid(cCat), mapId, idFn, ptEq, edgeNat, u),
    ),
  );
});

export const groupoidifyMapCompTy: Term = piG('C', strictCatU(0), (C) =>
  piG('D', strictCatU(0), (D) =>
    piG('E', strictCatU(0), (E) =>
      piG('L', strictFunTypeG(termCat(D), termCat(E)), (L) =>
        piG('K', strictFunTypeG(termCat(C), termCat(D)), (K) => {
          const cCat = termCat(C);
          const dCat = termCat(D);
          const eCat = termCat(E);
          const GrpC = groupoidifyG(cCat);
          const GrpE = groupoidifyG(eCat);
          const mapLK = appG(globalRef('Groupoidify.map'), C, E, compFun(cCat, dCat, eCat, L, K));
          const compMaps = lamG('u', GrpC, (u) =>
            appG(globalRef('Groupoidify.map'), D, E, L, appG(globalRef('Groupoidify.map'), C, D, K, u)),
          );
          return eqG(arrG(GrpC, GrpE), mapLK, compMaps);
        }),
      ),
    ),
  ),
);

export const groupoidifyMapCompProof: Term = lamG('C', strictCatU(0), (C) =>
  lamG('D', strictCatU(0), (D) =>
    lamG('E', strictCatU(0), (E) =>
      lamG('L', strictFunTypeG(termCat(D), termCat(E)), (L) =>
        lamG('K', strictFunTypeG(termCat(C), termCat(D)), (K) => {
          const cCat = termCat(C);
          const dCat = termCat(D);
          const eCat = termCat(E);
          const GrpC = groupoidifyG(cCat);
          const GrpD = groupoidifyG(dCat);
          const GrpE = groupoidifyG(eCat);
          const ObjC = objGrpd(cCat);
          const mapK = appG(globalRef('Groupoidify.map'), C, D, K);
          const mapL = appG(globalRef('Groupoidify.map'), D, E, L);
          const mapLK = appG(globalRef('Groupoidify.map'), C, E, compFun(cCat, dCat, eCat, L, K));
          const compMaps = lamG('u', GrpC, (u) => appG(mapL, appG(mapK, u)));
          const ptEq = lamG('x', ObjC, (x) =>
            refl(GrpE, groupoidifyPt(eCat, fapp0(dCat, eCat, L, fapp0(cCat, dCat, K, x)))),
          );
          const edgeNat = lamG('x', ObjC, (x) =>
            lamG('y', ObjC, (y) =>
              lamG('f', objGrpd(homCat(cCat, x, y)), (f) => {
                const kx = fapp0(cCat, dCat, K, x);
                const ky = fapp0(cCat, dCat, K, y);
                const kf = fappCell(cCat, dCat, K, x, y, f);
                const lkx = fapp0(dCat, eCat, L, kx);
                const lky = fapp0(dCat, eCat, L, ky);
                const lkf = fappCell(dCat, eCat, L, kx, ky, kf);
                const pkd = groupoidifyPt(dCat, kx);
                const pkdy = groupoidifyPt(dCat, ky);
                const pke = groupoidifyPt(eCat, lkx);
                const pkey = groupoidifyPt(eCat, lky);
                const eqD = eqG(GrpD, pkd, pkdy);
                const eqE = eqG(GrpE, pke, pkey);
                const ef = groupoidifyUnitEdge(cCat, x, y, f);

                const b1 = groupoidifyRecBeta(
                  cCat,
                  GrpE,
                  compFun(
                    cCat,
                    eCat,
                    pathCat(GrpE),
                    groupoidifyUnitFun(eCat),
                    compFun(cCat, dCat, eCat, L, K),
                  ),
                  x,
                  y,
                  f,
                );
                const bK = groupoidifyRecBeta(
                  cCat,
                  GrpD,
                  compFun(cCat, dCat, pathCat(GrpD), groupoidifyUnitFun(dCat), K),
                  x,
                  y,
                  f,
                );
                const b2 = eqAp(
                  eqD,
                  eqE,
                  lamG('q', eqD, (q) => eqAp(GrpD, GrpE, mapL, pkd, pkdy, q)),
                  eqAp(GrpC, GrpD, mapK, groupoidifyPt(cCat, x), groupoidifyPt(cCat, y), ef),
                  groupoidifyUnitEdge(dCat, kx, ky, kf),
                  bK,
                );
                const b3 = groupoidifyRecBeta(
                  dCat,
                  GrpE,
                  compFun(dCat, eCat, pathCat(GrpE), groupoidifyUnitFun(eCat), L),
                  kx,
                  ky,
                  kf,
                );
                const rhsEqTarget = eqTrans(
                  eqE,
                  eqAp(GrpC, GrpE, compMaps, groupoidifyPt(cCat, x), groupoidifyPt(cCat, y), ef),
                  eqAp(GrpD, GrpE, mapL, pkd, pkdy, groupoidifyUnitEdge(dCat, kx, ky, kf)),
                  groupoidifyUnitEdge(eCat, lkx, lky, lkf),
                  b3,
                  b2,
                );
                return eqTrans(
                  eqE,
                  eqAp(GrpC, GrpE, mapLK, groupoidifyPt(cCat, x), groupoidifyPt(cCat, y), ef),
                  groupoidifyUnitEdge(eCat, lkx, lky, lkf),
                  eqAp(GrpC, GrpE, compMaps, groupoidifyPt(cCat, x), groupoidifyPt(cCat, y), ef),
                  eqSym(
                    eqE,
                    eqAp(GrpC, GrpE, compMaps, groupoidifyPt(cCat, x), groupoidifyPt(cCat, y), ef),
                    groupoidifyUnitEdge(eCat, lkx, lky, lkf),
                    rhsEqTarget,
                  ),
                  b1,
                );
              }),
            ),
          );
          return piFunext(
            'u',
            GrpC,
            () => GrpE,
            mapLK,
            compMaps,
            lamG('u', GrpC, (u) =>
              groupoidifyHomotopy(
                cCat,
                GrpE,
                groupoidifyIsGroupoid(eCat),
                mapLK,
                compMaps,
                ptEq,
                edgeNat,
                u,
              ),
            ),
          );
        }),
      ),
    ),
  ),
);

/**
 * 1-Groupoid Reflection / Idempotence (`Groupoidify(Path G) ≃ G` for 1-groupoid `G`):
 */
export const groupoidifyPathReflectionEquivTy: Term = piG('G', grpdU(0), (G) =>
  arrG(isGroupoidGrpdG(G), typeEquivG(groupoidifyG(pathCat(G)), G)),
);

export const groupoidifyPathReflectionEquivProof: Term = lamG('G', grpdU(0), (G) =>
  lamG('hG', isGroupoidGrpdG(G), (hG) => {
    const pG = pathCat(G);
    const GrpPG = groupoidifyG(pG);
    const counit = groupoidifyExtend(pG, G, idFun(pG));
    const ptFn = lamG('x', G, (x) => groupoidifyPt(pG, x));
    const rightInv = lamG('x', G, (x) => refl(G, x));
    const compRound = lamG('u', GrpPG, (u) => appG(ptFn, appG(counit, u)));
    const idFn = lamG('u', GrpPG, (u) => u);
    const ptEq = lamG('x', G, (x) => refl(GrpPG, groupoidifyPt(pG, x)));
    const edgeNat = lamG('x', G, (x) =>
      lamG('y', G, (y) =>
        lamG('p', eqG(G, x, y), (p) =>
          refl(
            eqG(GrpPG, groupoidifyPt(pG, x), groupoidifyPt(pG, y)),
            groupoidifyUnitEdge(pG, x, y, p),
          ),
        ),
      ),
    );
    const leftInv = lamG('u', GrpPG, (u) =>
      groupoidifyHomotopy(
        pG,
        GrpPG,
        groupoidifyIsGroupoid(pG),
        compRound,
        idFn,
        ptEq,
        edgeNat,
        u,
      ),
    );
    void hG;
    return mkTypeEquiv(GrpPG, G, counit, ptFn, leftInv, rightInv);
  }),
);

/**
 * Naturality & Triangle Identities of the `Groupoidify ⊣ Path` Reflection:
 *   1. Two-sided naturality of `restrict`:
 *      `restrict(h ∘ g ∘ Groupoidify.map(K)) ≡ Path_map(h) ∘ restrict(g) ∘ K` (by `refl`!)
 *   2. Right triangle identity:
 *      `Path_map(counit_G) ∘ η_{Path G} ≡ id_{Path G}` (by `refl`!)
 *   3. Left triangle identity:
 *      `Π (C : StrictCat 0) (u : Groupoidify C), counit_{Groupoidify C}(Groupoidify.map(η_C)(u)) = u`!
 */
export const groupoidifyAdjunctionNaturalityTy: Term = piG('C0', strictCatU(0), (C0) =>
  piG('C', strictCatU(0), (C) =>
    piG('G', grpdU(0), (G) =>
      piG('G1', grpdU(0), (G1) =>
        piG('K', strictFunTypeG(termCat(C0), termCat(C)), (K) =>
          piG('h', arrG(G, G1), (h) =>
            piG('g', arrG(groupoidifyG(termCat(C)), G), (g) => {
              const c0Cat = termCat(C0);
              const cCat = termCat(C);
              const GrpC0 = groupoidifyG(c0Cat);
              const compG = lamG('u0', GrpC0, (u0) =>
                appG(h, appG(g, appG(globalRef('Groupoidify.map'), C0, C, K, u0))),
              );
              const lhs = groupoidifyRestrict(c0Cat, G1, compG);
              const rhs = compFun(
                c0Cat,
                pathCat(G),
                pathCat(G1),
                pathMapFun(G, G1, h),
                compFun(c0Cat, cCat, pathCat(G), groupoidifyRestrict(cCat, G, g), K),
              );
              return eqG(strictFunTypeG(c0Cat, pathCat(G1)), lhs, rhs);
            }),
          ),
        ),
      ),
    ),
  ),
);

export const groupoidifyAdjunctionNaturalityProof: Term = lamG('C0', strictCatU(0), (C0) =>
  lamG('C', strictCatU(0), (C) =>
    lamG('G', grpdU(0), (G) =>
      lamG('G1', grpdU(0), (G1) =>
        lamG('K', strictFunTypeG(termCat(C0), termCat(C)), (K) =>
          lamG('h', arrG(G, G1), (h) =>
            lamG('g', arrG(groupoidifyG(termCat(C)), G), (g) => {
              const c0Cat = termCat(C0);
              const cCat = termCat(C);
              const rhs = compFun(
                c0Cat,
                pathCat(G),
                pathCat(G1),
                pathMapFun(G, G1, h),
                compFun(c0Cat, cCat, pathCat(G), groupoidifyRestrict(cCat, G, g), K),
              );
              return refl(strictFunTypeG(c0Cat, pathCat(G1)), rhs);
            }),
          ),
        ),
      ),
    ),
  ),
);

export const groupoidifyRightTriangleTy: Term = piG('G', grpdU(0), (G) => {
  const pG = pathCat(G);
  const counit = groupoidifyExtend(pG, G, idFun(pG));
  return eqG(
    strictFunTypeG(pG, pG),
    compFun(
      pG,
      pathCat(groupoidifyG(pG)),
      pG,
      pathMapFun(groupoidifyG(pG), G, counit),
      groupoidifyUnitFun(pG),
    ),
    idFun(pG),
  );
});

export const groupoidifyRightTriangleProof: Term = lamG('G', grpdU(0), (G) =>
  refl(strictFunTypeG(pathCat(G), pathCat(G)), idFun(pathCat(G))),
);

export const groupoidifyLeftTriangleTy: Term = piG('C', strictCatU(0), (C) => {
  const cCat = termCat(C);
  const GrpC = groupoidifyG(cCat);
  const pGrpC = pathCat(GrpC);
  const counitGrpC = groupoidifyExtend(pGrpC, GrpC, idFun(pGrpC));
  const mapEta = groupoidifyMapTerm(cCat, pGrpC, groupoidifyUnitFun(cCat));
  return piG('u', GrpC, (u) => eqG(GrpC, appG(counitGrpC, appG(mapEta, u)), u));
});

export const groupoidifyLeftTriangleProof: Term = lamG('C', strictCatU(0), (C) => {
  const cCat = termCat(C);
  const GrpC = groupoidifyG(cCat);
  const ObjC = objGrpd(cCat);
  const pGrpC = pathCat(GrpC);
  const counitGrpC = groupoidifyExtend(pGrpC, GrpC, idFun(pGrpC));
  const mapEta = groupoidifyMapTerm(cCat, pGrpC, groupoidifyUnitFun(cCat));
  const lhsFn = lamG('u', GrpC, (u) => appG(counitGrpC, appG(mapEta, u)));
  const rhsFn = lamG('u', GrpC, (u) => u);
  const ptEq = lamG('x', ObjC, (x) => refl(GrpC, groupoidifyPt(cCat, x)));
  const edgeNat = lamG('x', ObjC, (x) =>
    lamG('y', ObjC, (y) =>
      lamG('f', objGrpd(homCat(cCat, x, y)), (f) => {
        const px = groupoidifyPt(cCat, x);
        const py = groupoidifyPt(cCat, y);
        const ef = groupoidifyUnitEdge(cCat, x, y, f);
        const GrpPGrpC = groupoidifyG(pGrpC);
        const ppx = groupoidifyPt(pGrpC, px);
        const ppy = groupoidifyPt(pGrpC, py);
        const betaMapEta = groupoidifyRecBeta(
          cCat,
          GrpPGrpC,
          compFun(
            cCat,
            pGrpC,
            pathCat(GrpPGrpC),
            groupoidifyUnitFun(pGrpC),
            groupoidifyUnitFun(cCat),
          ),
          x,
          y,
          f,
        );
        return eqAp(
          eqG(GrpPGrpC, ppx, ppy),
          eqG(GrpC, px, py),
          lamG('q', eqG(GrpPGrpC, ppx, ppy), (q) => eqAp(GrpPGrpC, GrpC, counitGrpC, ppx, ppy, q)),
          eqAp(GrpC, GrpPGrpC, mapEta, px, py, ef),
          groupoidifyUnitEdge(pGrpC, px, py, ef),
          betaMapEta,
        );
      }),
    ),
  );
  return lamG('u', GrpC, (u) =>
    groupoidifyHomotopy(
      cCat,
      GrpC,
      groupoidifyIsGroupoid(cCat),
      lhsFn,
      rhsFn,
      ptEq,
      edgeNat,
      u,
    ),
  );
});

// ============================================================================
// 7. Built-in Stdlib Installer (`HoTT.Groupoidify`) & Cached GlobalEnv
// ============================================================================

let _cachedGroupoidifyGlobals: GlobalEnv | null = null;

export function installGroupoidification(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('Not')) {
    installPrelude(env);
  }
  if (!env.tryGetDeclExact('Nat.add_comm')) {
    installNatLemmas(env);
  }
  if (!env.tryGetDeclExact('Circle.loopSpaceEquivInt')) {
    installHottCircle(env);
  }

  const defCore = (fullName: string, ty: Term, body: Term): void => {
    const nextG = declareDef(env.globals, fullName, ty, body);
    env.commitVerifiedDecl(nextG, {
      fullName,
      kind: 'def',
      binders: [],
      typeTerm: ty,
      valueTerm: body,
    });
  };
  const thmCore = (fullName: string, ty: Term, proof: Term): void => {
    const nextG = declareTheorem(env.globals, fullName, ty, proof);
    env.commitVerifiedDecl(nextG, {
      fullName,
      kind: 'theorem',
      binders: [],
      typeTerm: ty,
      valueTerm: proof,
    });
  };

  if (!env.tryGetDeclExact('Groupoidify.universal_equiv')) {
    defCore(
      'Groupoidify.IsSet',
      arrG(grpdU(0), grpdU(0)),
      lamG('A', grpdU(0), (A) => isSetGrpdG(A)),
    );
    thmCore('Groupoidify.__unitIsSet', unitIsSetTy, unitIsSetProof);
    defCore(
      'Groupoidify.IsGroupoidGrpd',
      arrG(grpdU(0), grpdU(0)),
      lamG('G', grpdU(0), (G) => isGroupoidGrpdG(G)),
    );
    defCore(
      'Groupoidify.Carrier',
      arrG(strictCatU(0), grpdU(0)),
      lamG('C', strictCatU(0), (C) => groupoidifyG(termCat(C))),
    );
    defCore(
      'Groupoidify.pt',
      piG('C', strictCatU(0), (C) => arrG(objGrpd(termCat(C)), groupoidifyG(termCat(C)))),
      lamG('C', strictCatU(0), (C) =>
        lamG('x', objGrpd(termCat(C)), (x) => groupoidifyPt(termCat(C), x)),
      ),
    );
    defCore(
      'Groupoidify.unitFun',
      piG('C', strictCatU(0), (C) =>
        strictFunTypeG(termCat(C), pathCat(groupoidifyG(termCat(C)))),
      ),
      lamG('C', strictCatU(0), (C) => groupoidifyUnitFun(termCat(C))),
    );
    thmCore(
      'Groupoidify.isGroupoid',
      piG('C', strictCatU(0), (C) => isGroupoidGrpdG(groupoidifyG(termCat(C)))),
      lamG('C', strictCatU(0), (C) => groupoidifyIsGroupoid(termCat(C))),
    );
    defCore('Groupoidify.universal_equiv', groupoidifyUniversalEquivTy, groupoidifyUniversalEquivDefFn);
    thmCore('Groupoidify.unit_edge_is_iso', groupoidifyUnitEdgeIsIsoTy, groupoidifyUnitEdgeIsIsoProof);

    defCore(
      'Groupoidify.walkingEndToCircle',
      arrG(GrpWalkingEnd, circleG),
      groupoidifyWalkingEndToCircleFn,
    );
    defCore(
      'Groupoidify.walkingEndFromCircle',
      arrG(circleG, GrpWalkingEnd),
      groupoidifyWalkingEndFromCircleFn,
    );
    thmCore(
      'Groupoidify.walking_end_not_set',
      groupoidifyWalkingEndNotSetTy,
      groupoidifyWalkingEndNotSetProof,
    );
    thmCore('Groupoidify.__coeHomotopyEq', coeHomotopyEqTy, coeHomotopyEqProof);
    thmCore('Groupoidify.__conjEqToSquare', conjEqToSquareTy, conjEqToSquareProof);
    thmCore('Groupoidify.__fromCircleLoopBeta', fromCircleLoopBetaTy, fromCircleLoopBetaProof);
    defCore(
      'Groupoidify.walking_end_equiv_circle',
      groupoidifyWalkingEndEquivCircleTy,
      groupoidifyWalkingEndEquivCircleProof,
    );

    defCore(
      'Groupoidify.walking_arrow_equiv_unit',
      groupoidifyWalkingArrowEquivUnitTy,
      groupoidifyWalkingArrowEquivUnitProof,
    );
    defCore(
      'Groupoidify.walking_arrow_map_equiv',
      groupoidifyWalkingArrowMapEquivTy,
      groupoidifyWalkingArrowMapEquivProof,
    );

    defCore('Groupoidify.map', groupoidifyMapTy, groupoidifyMapDefFn);
    thmCore('Groupoidify.map_id', groupoidifyMapIdTy, groupoidifyMapIdProof);
    thmCore('Groupoidify.map_comp', groupoidifyMapCompTy, groupoidifyMapCompProof);
    defCore(
      'Groupoidify.path_reflection_equiv',
      groupoidifyPathReflectionEquivTy,
      groupoidifyPathReflectionEquivProof,
    );
    thmCore(
      'Groupoidify.adjunction_naturality',
      groupoidifyAdjunctionNaturalityTy,
      groupoidifyAdjunctionNaturalityProof,
    );
    thmCore(
      'Groupoidify.right_triangle',
      groupoidifyRightTriangleTy,
      groupoidifyRightTriangleProof,
    );
    thmCore(
      'Groupoidify.left_triangle',
      groupoidifyLeftTriangleTy,
      groupoidifyLeftTriangleProof,
    );
  }

  void circleIsGroupoid;
  return env;
}

export function ensureGroupoidifyGlobals(): GlobalEnv {
  if (_cachedGroupoidifyGlobals !== null) return _cachedGroupoidifyGlobals;
  const env = installGroupoidification(ElabEnv.empty());
  _cachedGroupoidifyGlobals = env.globals;
  return _cachedGroupoidifyGlobals;
}
