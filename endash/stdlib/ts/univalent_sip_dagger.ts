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

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolElim,
  boolFalse,
  boolG,
  boolTrue,
  circleBase,
  circleG,
  circleIsGroupoid,
  circleLoop,
  emptyExFalso,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  fstG,
  globalRef,
  grpdU,
  lamG,
  natG,
  pairG,
  pairNonDepG,
  piFunext,
  piG,
  prodG,
  refl,
  sigmaG,
  sndG,
  tt,
  unitG,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  cat1Assoc,
  cat1Comp,
  cat1G,
  cat1Hom,
  cat1Id,
  cat1IdLeft,
  cat1IdRight,
  cat1LawsTy,
  cat1Obj,
  functor1G,
  functor1Map0,
  functor1Map1,
  iso1G,
  mkCat1,
  projAt,
} from './cat1_additive';
import { quasiInverseG, isSetGrpdG, mkInverseData, pathRightInvCancel, inverseDataG } from './equiv';
import { pathLeftInvCancel } from './hott_circle';
import { natIsSetProof } from './nat_set';
import {
  boolIsSetProof,
  commRing1G,
  commRing1InlineG,
  commRingAdd,
  commRingCarrier,
  commRingHSet,
  commRingLaws,
  commRingLawsTy,
  commRingMul,
  commRingOne,
  commRingOps,
  commRingOpsTy,
  commRingZero,
  ensureGeometryGlobals,
  isUnitElemG,
  prodEq,
  prodOfPropIsProp,
  ringAddOp,
  ringHom1G,
  ringHomPreservesUnitProof,
  ringMulOp,
  ringNegOp,
  ringOneOp,
  ringZeroOp,
} from './schemes_projective_line';
import { isPropFromRetract } from './sites_and_sheafification';
import {
  eqInSetIsProp,
  isPropGrpdG,
  isSetCat1G,
  piOfPropIsProp,
  sigmaSubtypeEq,
} from './weighted_limits';

/**
 * Locally-small 1-category `LargeCat1 : Grpd 2` (`Obj : Grpd 1`, `Hom : Obj -> Obj -> Grpd 0`).
 * Supports both small categories (via cumulativity `Grpd 0 <= Grpd 1`) and concrete categories of
 * structured sets (`SetCat1`, `CommRingCat1`, where `Obj = Set_0 : Grpd 1`)!
 */
export const cat1LargeG: Term = sigmaG('Obj', grpdU(1), (Obj) =>
  sigmaG('Hom', arrG(Obj, arrG(Obj, grpdU(0))), (Hom) =>
    sigmaG(
      'id',
      piG('x', Obj, (x) => appG(Hom, x, x)),
      (id) =>
        sigmaG(
          'comp',
          piG('x', Obj, (x) =>
            piG('y', Obj, (y) =>
              piG('z', Obj, (z) =>
                arrG(appG(Hom, y, z), arrG(appG(Hom, x, y), appG(Hom, x, z))),
              ),
            ),
          ),
          (comp) => cat1LawsTy(Obj, Hom, id, comp),
        ),
    ),
  ),
);

export function mkCat1Large(
  Obj: Term,
  Hom: Term,
  id: Term,
  comp: Term,
  idLeft: Term,
  idRight: Term,
  assoc: Term,
): Term {
  const homFieldTy = (O: Term): Term => arrG(O, arrG(O, grpdU(0)));
  const idFieldTy = (O: Term, H: Term): Term => piG('x', O, (x) => appG(H, x, x));
  const compFieldTy = (O: Term, H: Term): Term =>
    piG('x', O, (x) =>
      piG('y', O, (y) =>
        piG('z', O, (z) => arrG(appG(H, y, z), arrG(appG(H, x, y), appG(Hom === H ? H : H, x, z)))),
      ),
    );
  const laws = pairNonDepG(
    piG('x', Obj, (x) =>
      piG('y', Obj, (y) =>
        piG('f', appG(Hom, x, y), (f) =>
          eqG(appG(Hom, x, y), appG(comp, x, y, y, appG(id, y), f), f),
        ),
      ),
    ),
    prodG(
      piG('x', Obj, (x) =>
        piG('y', Obj, (y) =>
          piG('f', appG(Hom, x, y), (f) =>
            eqG(appG(Hom, x, y), appG(comp, x, x, y, f, appG(id, x)), f),
          ),
        ),
      ),
      piG('w', Obj, (w) =>
        piG('x', Obj, (x) =>
          piG('y', Obj, (y) =>
            piG('z', Obj, (z) =>
              piG('h', appG(Hom, y, z), (h) =>
                piG('g', appG(Hom, x, y), (g) =>
                  piG('f', appG(Hom, w, x), (f) =>
                    eqG(
                      appG(Hom, w, z),
                      appG(comp, w, y, z, h, appG(comp, w, x, y, g, f)),
                      appG(comp, w, x, z, appG(comp, x, y, z, h, g), f),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
    idLeft,
    pairNonDepG(
      piG('x', Obj, (x) =>
        piG('y', Obj, (y) =>
          piG('f', appG(Hom, x, y), (f) =>
            eqG(appG(Hom, x, y), appG(comp, x, x, y, f, appG(id, x)), f),
          ),
        ),
      ),
      piG('w', Obj, (w) =>
        piG('x', Obj, (x) =>
          piG('y', Obj, (y) =>
            piG('z', Obj, (z) =>
              piG('h', appG(Hom, y, z), (h) =>
                piG('g', appG(Hom, x, y), (g) =>
                  piG('f', appG(Hom, w, x), (f) =>
                    eqG(
                      appG(Hom, w, z),
                      appG(comp, w, y, z, h, appG(comp, w, x, y, g, f)),
                      appG(comp, w, x, z, appG(comp, x, y, z, h, g), f),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
      idRight,
      assoc,
    ),
  );
  return pairG(
    'Obj',
    grpdU(1),
    (O) =>
      sigmaG('Hom', homFieldTy(O), (H) =>
        sigmaG('id', idFieldTy(O, H), (i) =>
          sigmaG('comp', compFieldTy(O, H), (c) => cat1LawsTy(O, H, i, c)),
        ),
      ),
    Obj,
    pairG(
      'Hom',
      homFieldTy(Obj),
      (H) =>
        sigmaG('id', idFieldTy(Obj, H), (i) =>
          sigmaG('comp', compFieldTy(Obj, H), (c) => cat1LawsTy(Obj, H, i, c)),
        ),
      Hom,
      pairG(
        'id',
        idFieldTy(Obj, Hom),
        (i) => sigmaG('comp', compFieldTy(Obj, Hom), (c) => cat1LawsTy(Obj, Hom, i, c)),
        id,
        pairG('comp', compFieldTy(Obj, Hom), (c) => cat1LawsTy(Obj, Hom, id, c), comp, laws),
      ),
    ),
  );
}

/** Lift a small `C : Cat1` (`Obj : Grpd 0`) into `LargeCat1` (`Obj : Grpd 1`) with identical fields. */
export function cat1ToLarge(C: Term): Term {
  return pairG(
    'Obj',
    grpdU(1),
    (O) =>
      sigmaG('Hom', arrG(O, arrG(O, grpdU(0))), (H) =>
        sigmaG(
          'id',
          piG('x', O, (x) => appG(H, x, x)),
          (i) =>
            sigmaG(
              'comp',
              piG('x', O, (x) =>
                piG('y', O, (y) =>
                  piG('z', O, (z) => arrG(appG(H, y, z), arrG(appG(H, x, y), appG(H, x, z)))),
                ),
              ),
              (c) => cat1LawsTy(O, H, i, c),
            ),
        ),
      ),
    cat1Obj(C),
    sndG(C),
  );
}

// ============================================================================
// 0. Fast Opaque HoTT Equivalence & Truncation Combinators (`SIP.__*`)
// ============================================================================

/** Opaque binary product proposition closure (`SIP.__prodOfPropIsProp`). */
export const prodOfPropIsPropGlobalTy: Term = piG('P', grpdU(0), (P) =>
  piG('Q', grpdU(0), (Q) =>
    arrG(isPropGrpdG(P), arrG(isPropGrpdG(Q), isPropGrpdG(prodG(P, Q)))),
  ),
);

export const prodOfPropIsPropGlobalProof: Term = lamG('P', grpdU(0), (P) =>
  lamG('Q', grpdU(0), (Q) =>
    lamG('hp', isPropGrpdG(P), (hp) =>
      lamG('hq', isPropGrpdG(Q), (hq) => prodOfPropIsProp(P, Q, hp, hq)),
    ),
  ),
);

function sharedProdOfPropIsProp(P: Term, Q: Term, hp: Term, hq: Term): Term {
  return appG(globalRef('SIP.__prodOfPropIsProp'), P, Q, hp, hq);
}

/** `unitIsSetProof : IsSetGrpd(Unit)` (proved via `eqJ` + judgmental `Unit` η!). */
export const unitIsSetTy: Term = isSetGrpdG(unitG);

export const unitIsSetProof: Term = lamG('x', unitG, (x) =>
  lamG('y', unitG, (y) =>
    lamG('p', eqG(unitG, x, y), (p) =>
      lamG('q', eqG(unitG, x, y), (q) => {
        const eqToRefl = (r: Term): Term =>
          eqJ(
            unitG,
            x,
            ['z', 'rz'],
            (z, rz) => eqG(eqG(unitG, x, z), rz, refl(unitG, x)),
            refl(eqG(unitG, x, x), refl(unitG, x)),
            y,
            r,
          );
        return eqTrans(
          eqG(unitG, x, y),
          p,
          refl(unitG, x),
          q,
          eqSym(eqG(unitG, x, y), q, refl(unitG, x), eqToRefl(q)),
          eqToRefl(p),
        );
      }),
    ),
  ),
);

/** Invert `e : InverseData(A, B)` to `InverseData(B, A)` (cumulative at `Grpd 1`). */
export const symTypeEquivTy: Term = piG('A', grpdU(1), (A) =>
  piG('B', grpdU(1), (B) => arrG(inverseDataG(A, B), inverseDataG(B, A))),
);

export const symTypeEquivDefFn: Term = lamG('A', grpdU(1), (A) =>
  lamG('B', grpdU(1), (B) =>
    lamG('e', inverseDataG(A, B), (e) =>
      mkInverseData(
        B,
        A,
        fstG(sndG(e)),
        fstG(e),
        sndG(sndG(sndG(e))),
        fstG(sndG(sndG(e))),
      ),
    ),
  ),
);

const compTypeEquivTy: Term = piG('A', grpdU(1), (A) =>
  piG('B', grpdU(1), (B) =>
    piG('C', grpdU(1), (C) =>
      arrG(inverseDataG(A, B), arrG(inverseDataG(B, C), inverseDataG(A, C))),
    ),
  ),
);

const compTypeEquivDefFn: Term = lamG('A', grpdU(1), (A) =>
  lamG('B', grpdU(1), (B) =>
    lamG('C', grpdU(1), (C) =>
      lamG('e1', inverseDataG(A, B), (e1) =>
        lamG('e2', inverseDataG(B, C), (e2) => {
          const to1 = fstG(e1);
          const from1 = fstG(sndG(e1));
          const left1 = fstG(sndG(sndG(e1)));
          const right1 = sndG(sndG(sndG(e1)));
          const to2 = fstG(e2);
          const from2 = fstG(sndG(e2));
          const left2 = fstG(sndG(sndG(e2)));
          const right2 = sndG(sndG(sndG(e2)));
          const to = lamG('a', A, (a) => appG(to2, appG(to1, a)));
          const from = lamG('c', C, (c) => appG(from1, appG(from2, c)));
          const leftInv = lamG('a', A, (a) => {
            const stepOuter = eqAp(B, A, from1, appG(from2, appG(to2, appG(to1, a))), appG(to1, a), appG(left2, appG(to1, a)));
            return eqTrans(A, appG(from1, appG(from2, appG(to2, appG(to1, a)))), appG(from1, appG(to1, a)), a, appG(left1, a), stepOuter);
          });
          const rightInv = lamG('c', C, (c) => {
            const stepOuter = eqAp(B, C, to2, appG(to1, appG(from1, appG(from2, c))), appG(from2, c), appG(right1, appG(from2, c)));
            return eqTrans(C, appG(to2, appG(to1, appG(from1, appG(from2, c)))), appG(to2, appG(from2, c)), c, appG(right2, c), stepOuter);
          });
          return mkInverseData(A, C, to, from, leftInv, rightInv);
        }),
      ),
    ),
  ),
);

function sharedSymEquiv(A: Term, B: Term, e: Term): Term {
  return appG(globalRef('SIP.__symEquiv'), A, B, e);
}

function sharedCompEquiv(A: Term, B: Term, C: Term, e1: Term, e2: Term): Term {
  return appG(globalRef('SIP.__compEquiv'), A, B, C, e1, e2);
}

/** Transfer `QuasiInverse(A, B, f)` along pointwise homotopy `htpy : Π a, f a = g a` to `QuasiInverse(A, B, g)`. */
const isEquivHomotopyTransferLeftTy: Term = piG('A', grpdU(1), (A) =>
  piG('B', grpdU(1), (B) =>
    piG('f', arrG(A, B), (f) =>
      piG('g', arrG(A, B), (g) =>
        piG('_htpy', piG('a', A, (a) => eqG(B, appG(f, a), appG(g, a))), () =>
          piG('eqvF', quasiInverseG(A, B, f), (eqvF) =>
            piG('a', A, (a) => eqG(A, appG(fstG(eqvF), appG(g, a)), a)),
          ),
        ),
      ),
    ),
  ),
);

const isEquivHomotopyTransferLeftProof: Term = lamG('A', grpdU(1), (A) =>
  lamG('B', grpdU(1), (B) =>
    lamG('f', arrG(A, B), (f) =>
      lamG('g', arrG(A, B), (g) =>
        lamG('htpy', piG('a', A, (a) => eqG(B, appG(f, a), appG(g, a))), (htpy) =>
          lamG('eqvF', quasiInverseG(A, B, f), (eqvF) => {
            const inv = fstG(eqvF);
            const leftF = fstG(sndG(eqvF));
            return lamG('a', A, (a) =>
              eqTrans(
                A,
                appG(inv, appG(g, a)),
                appG(inv, appG(f, a)),
                a,
                appG(leftF, a),
                eqAp(B, A, inv, appG(g, a), appG(f, a), eqSym(B, appG(f, a), appG(g, a), appG(htpy, a))),
              ),
            );
          }),
        ),
      ),
    ),
  ),
);

const isEquivHomotopyTransferRightTy: Term = piG('A', grpdU(1), (A) =>
  piG('B', grpdU(1), (B) =>
    piG('f', arrG(A, B), (f) =>
      piG('g', arrG(A, B), (g) =>
        piG('_htpy', piG('a', A, (a) => eqG(B, appG(f, a), appG(g, a))), () =>
          piG('eqvF', quasiInverseG(A, B, f), (eqvF) =>
            piG('b', B, (b) => eqG(B, appG(g, appG(fstG(eqvF), b)), b)),
          ),
        ),
      ),
    ),
  ),
);

const isEquivHomotopyTransferRightProof: Term = lamG('A', grpdU(1), (A) =>
  lamG('B', grpdU(1), (B) =>
    lamG('f', arrG(A, B), (f) =>
      lamG('g', arrG(A, B), (g) =>
        lamG('htpy', piG('a', A, (a) => eqG(B, appG(f, a), appG(g, a))), (htpy) =>
          lamG('eqvF', quasiInverseG(A, B, f), (eqvF) => {
            const inv = fstG(eqvF);
            const rightF = sndG(sndG(eqvF));
            return lamG('b', B, (b) => {
              const ib = appG(inv, b);
              return eqTrans(
                B,
                appG(g, ib),
                appG(f, ib),
                b,
                appG(rightF, b),
                eqSym(B, appG(f, ib), appG(g, ib), appG(htpy, ib)),
              );
            });
          }),
        ),
      ),
    ),
  ),
);

function transferIsEquivAlongHomotopy(
  A: Term,
  B: Term,
  f: Term,
  g: Term,
  htpy: Term,
  eqvF: Term,
): Term {
  const inv = fstG(eqvF);
  const leftLawTy = (h: Term): Term => piG('a', A, (a) => eqG(A, appG(h, appG(g, a)), a));
  const rightLawTy = (h: Term): Term => piG('b', B, (b) => eqG(B, appG(g, appG(h, b)), b));
  return pairG(
    'inv',
    arrG(B, A),
    (h) => prodG(leftLawTy(h), rightLawTy(h)),
    inv,
    pairNonDepG(
      leftLawTy(inv),
      rightLawTy(inv),
      appG(globalRef('SIP.__homotopyLeft'), A, B, f, g, htpy, eqvF),
      appG(globalRef('SIP.__homotopyRight'), A, B, f, g, htpy, eqvF),
    ),
  );
}

/**
 * Dependent Sigma Path Characterization (`SIP.__sigmaEqEquiv`, `0` axioms!):
 *   `((x1, y1) =_{Σ x:A, P x} (x2, y2)) ≃ Σ (p : x1 =_A x2), (tr_P(p, y1) =_{P x2} y2)`
 */
function trFam(A: Term, P: Term, x1: Term, y1: Term, x2: Term, p: Term): Term {
  return eqJ(A, x1, ['z', '_p'], (z) => appG(P, z), y1, x2, p);
}

const sigmaEqEquivTy: Term = piG('A', grpdU(1), (A) =>
  piG('P', arrG(A, grpdU(1)), (P) => {
    const S = sigmaG('x', A, (x) => appG(P, x));
    return piG('u', S, (u) =>
      piG('v', S, (v) =>
        inverseDataG(
          eqG(S, u, v),
          sigmaG('p', eqG(A, fstG(u), fstG(v)), (p) =>
            eqG(appG(P, fstG(v)), trFam(A, P, fstG(u), sndG(u), fstG(v), p), sndG(v)),
          ),
        ),
      ),
    );
  }),
);

const sigmaEqEquivDefFn: Term = lamG('A', grpdU(1), (A) =>
  lamG('P', arrG(A, grpdU(1)), (P) => {
    const S = sigmaG('x', A, (x) => appG(P, x));
    return lamG('u', S, (u) =>
      lamG('v', S, (v) => {
        const x1 = fstG(u);
        const y1 = sndG(u);
        const x2 = fstG(v);
        const y2 = sndG(v);
        const eqSTy = eqG(S, u, v);
        const pathDataAt = (w: Term): Term =>
          sigmaG('p', eqG(A, x1, fstG(w)), (p) =>
            eqG(appG(P, fstG(w)), trFam(A, P, x1, y1, fstG(w), p), sndG(w)),
          );
        const PD = pathDataAt(v);

        const toFn = lamG('q', eqSTy, (q) =>
          eqJ(
            S,
            u,
            ['w', '_q'],
            (w) => pathDataAt(w),
            pairG(
              'p',
              eqG(A, x1, x1),
              (p) => eqG(appG(P, x1), trFam(A, P, x1, y1, x1, p), y1),
              refl(A, x1),
              refl(appG(P, x1), y1),
            ),
            v,
            q,
          ),
        );

        const buildFrom = (z: Term, yz: Term, p0: Term, r0: Term): Term =>
          appG(
            eqJ(
              A,
              x1,
              ['z0', 'pz'],
              (z0, pz) =>
                piG('yz0', appG(P, z0), (yz0) =>
                  arrG(
                    eqG(appG(P, z0), trFam(A, P, x1, y1, z0, pz), yz0),
                    eqG(
                      S,
                      pairG('x', A, (x) => appG(P, x), x1, y1),
                      pairG('x', A, (x) => appG(P, x), z0, yz0),
                    ),
                  ),
                ),
              lamG('yz0', appG(P, x1), (yz0) =>
                lamG('ry', eqG(appG(P, x1), y1, yz0), (ry) =>
                  eqAp(
                    appG(P, x1),
                    S,
                    lamG('y0', appG(P, x1), (y0) => pairG('x', A, (x) => appG(P, x), x1, y0)),
                    y1,
                    yz0,
                    ry,
                  ),
                ),
              ),
              z,
              p0,
            ),
            yz,
            r0,
          );

        const fromFn = lamG('pd', PD, (pd) => buildFrom(x2, y2, fstG(pd), sndG(pd)));

        const leftInv = lamG('q', eqSTy, (q) =>
          eqJ(
            S,
            u,
            ['w', 'qw'],
            (w, qw) => {
              const pdW = eqJ(
                S,
                u,
                ['w0', '_q0'],
                (w0) => pathDataAt(w0),
                pairG(
                  'p',
                  eqG(A, x1, x1),
                  (p) => eqG(appG(P, x1), trFam(A, P, x1, y1, x1, p), y1),
                  refl(A, x1),
                  refl(appG(P, x1), y1),
                ),
                w,
                qw,
              );
              return eqG(eqG(S, u, w), buildFrom(fstG(w), sndG(w), fstG(pdW), sndG(pdW)), qw);
            },
            refl(eqG(S, u, u), refl(S, u)),
            v,
            q,
          ),
        );

        const rightInv = lamG('pd', PD, (pd) =>
          appG(
            eqJ(
              A,
              x1,
              ['z', 'pz'],
              (z, pz) =>
                piG('yz', appG(P, z), (yz) =>
                  piG('rz', eqG(appG(P, z), trFam(A, P, x1, y1, z, pz), yz), (rz) => {
                    const wPair = pairG('x', A, (x) => appG(P, x), z, yz);
                    const qBuilt = buildFrom(z, yz, pz, rz);
                    const roundtrip = eqJ(
                      S,
                      u,
                      ['w0', '_q0'],
                      (w0) => pathDataAt(w0),
                      pairG(
                        'p',
                        eqG(A, x1, x1),
                        (p) => eqG(appG(P, x1), trFam(A, P, x1, y1, x1, p), y1),
                        refl(A, x1),
                        refl(appG(P, x1), y1),
                      ),
                      wPair,
                      qBuilt,
                    );
                    return eqG(
                      pathDataAt(wPair),
                      roundtrip,
                      pairG(
                        'p',
                        eqG(A, x1, z),
                        (p) => eqG(appG(P, z), trFam(A, P, x1, y1, z, p), yz),
                        pz,
                        rz,
                      ),
                    );
                  }),
                ),
              lamG('yz0', appG(P, x1), (yz0) =>
                lamG('rz0', eqG(appG(P, x1), y1, yz0), (rz0) =>
                  eqJ(
                    appG(P, x1),
                    y1,
                    ['yEnd', 'rEnd'],
                    (yEnd, rEnd) => {
                      const wEnd = pairG('x', A, (x) => appG(P, x), x1, yEnd);
                      const qEnd = buildFrom(x1, yEnd, refl(A, x1), rEnd);
                      const rtEnd = eqJ(
                        S,
                        u,
                        ['w0', '_q0'],
                        (w0) => pathDataAt(w0),
                        pairG(
                          'p',
                          eqG(A, x1, x1),
                          (p) => eqG(appG(P, x1), trFam(A, P, x1, y1, x1, p), y1),
                          refl(A, x1),
                          refl(appG(P, x1), y1),
                        ),
                        wEnd,
                        qEnd,
                      );
                      return eqG(
                        pathDataAt(wEnd),
                        rtEnd,
                        pairG(
                          'p',
                          eqG(A, x1, x1),
                          (p) => eqG(appG(P, x1), trFam(A, P, x1, y1, x1, p), yEnd),
                          refl(A, x1),
                          rEnd,
                        ),
                      );
                    },
                    refl(
                      PD.tag === 'sigma-grpd'
                        ? pathDataAt(pairG('x', A, (x) => appG(P, x), x1, y1))
                        : pathDataAt(u),
                      pairG(
                        'p',
                        eqG(A, x1, x1),
                        (p) => eqG(appG(P, x1), trFam(A, P, x1, y1, x1, p), y1),
                        refl(A, x1),
                        refl(appG(P, x1), y1),
                      ),
                    ),
                    yz0,
                    rz0,
                  ),
                ),
              ),
              x2,
              fstG(pd),
            ),
            y2,
            sndG(pd),
          ),
        );

        return mkInverseData(eqSTy, PD, toFn, fromFn, leftInv, rightInv);
      }),
    );
  }),
);

/**
 * Fiberwise Sigma Equivalence (`SIP.__sigmaFibEquiv`):
 * `(Π a : A, InverseData(Q a, R a)) -> InverseData(Σ a:A, Q a, Σ a:A, R a)`.
 */
const sigmaFibEquivTy: Term = piG('A', grpdU(1), (A) =>
  piG('Q', arrG(A, grpdU(1)), (Q) =>
    piG('R', arrG(A, grpdU(1)), (R) =>
      arrG(
        piG('a', A, (a) => inverseDataG(appG(Q, a), appG(R, a))),
        inverseDataG(
          sigmaG('a', A, (a) => appG(Q, a)),
          sigmaG('a', A, (a) => appG(R, a)),
        ),
      ),
    ),
  ),
);

const sigmaFibEquivDefFn: Term = lamG('A', grpdU(1), (A) =>
  lamG('Q', arrG(A, grpdU(1)), (Q) =>
    lamG('R', arrG(A, grpdU(1)), (R) =>
      lamG('eFib', piG('a', A, (a) => inverseDataG(appG(Q, a), appG(R, a))), (eFib) => {
        const SQ = sigmaG('a', A, (a) => appG(Q, a));
        const SR = sigmaG('a', A, (a) => appG(R, a));
        const toFn = lamG('s', SQ, (s) =>
          pairG(
            'a',
            A,
            (a) => appG(R, a),
            fstG(s),
            appG(fstG(appG(eFib, fstG(s))), sndG(s)),
          ),
        );
        const fromFn = lamG('t', SR, (t) =>
          pairG(
            'a',
            A,
            (a) => appG(Q, a),
            fstG(t),
            appG(fstG(sndG(appG(eFib, fstG(t)))), sndG(t)),
          ),
        );
        const leftInv = lamG('s', SQ, (s) => {
          const a = fstG(s);
          const q = sndG(s);
          const ea = appG(eFib, a);
          return eqAp(
            appG(Q, a),
            SQ,
            lamG('q0', appG(Q, a), (q0) => pairG('a', A, (x) => appG(Q, x), a, q0)),
            appG(fstG(sndG(ea)), appG(fstG(ea), q)),
            q,
            appG(fstG(sndG(sndG(ea))), q),
          );
        });
        const rightInv = lamG('t', SR, (t) => {
          const a = fstG(t);
          const r = sndG(t);
          const ea = appG(eFib, a);
          return eqAp(
            appG(R, a),
            SR,
            lamG('r0', appG(R, a), (r0) => pairG('a', A, (x) => appG(R, x), a, r0)),
            appG(fstG(ea), appG(fstG(sndG(ea)), r)),
            r,
            appG(sndG(sndG(sndG(ea))), r),
          );
        });
        return mkInverseData(SQ, SR, toFn, fromFn, leftInv, rightInv);
      }),
    ),
  ),
);

/**
 * Subtype Base Equivalence (`SIP.__sigmaSubtypeBaseEquiv`):
 * When `P : B -> Grpd 0` is `IsPropGrpd(P b)` for every `b : B`, any equivalence
 * `eBase : InverseData(A, B)` induces `InverseData(Σ a:A, P(eBase.to a), Σ b:B, P b)`
 * with ZERO half-adjoint coherence required (so `A, B` can be arbitrary 1-groupoids!).
 */
const sigmaSubtypeBaseEquivTy: Term = piG('A', grpdU(1), (A) =>
  piG('B', grpdU(1), (B) =>
    piG('P', arrG(B, grpdU(1)), (P) =>
      piG('_hPropP', piG('b', B, (b) => isPropGrpdG(appG(P, b))), () =>
        piG('eBase', inverseDataG(A, B), (eBase) =>
          inverseDataG(
            sigmaG('a', A, (a) => appG(P, appG(fstG(eBase), a))),
            sigmaG('b', B, (b) => appG(P, b)),
          ),
        ),
      ),
    ),
  ),
);

const sigmaSubtypeBaseEquivDefFn: Term = lamG('A', grpdU(1), (A) =>
  lamG('B', grpdU(1), (B) =>
    lamG('P', arrG(B, grpdU(1)), (P) =>
      lamG('hPropP', piG('b', B, (b) => isPropGrpdG(appG(P, b))), (hPropP) =>
        lamG('eBase', inverseDataG(A, B), (eBase) => {
          const f = fstG(eBase);
          const g = fstG(sndG(eBase));
          const leftE = fstG(sndG(sndG(eBase)));
          const rightE = sndG(sndG(sndG(eBase)));
          const SA = sigmaG('a', A, (a) => appG(P, appG(f, a)));
          const SB = sigmaG('b', B, (b) => appG(P, b));

          const toFn = lamG('s', SA, (s) =>
            pairG('b', B, (b) => appG(P, b), appG(f, fstG(s)), sndG(s)),
          );
          const fromFn = lamG('t', SB, (t) => {
            const b = fstG(t);
            const pb = sndG(t);
            const symRight = eqSym(B, appG(f, appG(g, b)), b, appG(rightE, b));
            const trPb = trFam(B, P, b, pb, appG(f, appG(g, b)), symRight);
            return pairG('a', A, (a) => appG(P, appG(f, a)), appG(g, b), trPb);
          });
          const leftInv = lamG('s', SA, (s) =>
            sigmaSubtypeEq(
              'a',
              A,
              (a) => appG(P, appG(f, a)),
              (a) => appG(hPropP, appG(f, a)),
              appG(fromFn, appG(toFn, s)),
              s,
              appG(leftE, fstG(s)),
            ),
          );
          const rightInv = lamG('t', SB, (t) =>
            sigmaSubtypeEq(
              'b',
              B,
              (b) => appG(P, b),
              (b) => appG(hPropP, b),
              appG(toFn, appG(fromFn, t)),
              t,
              appG(rightE, fstG(t)),
            ),
          );
          return mkInverseData(SA, SB, toFn, fromFn, leftInv, rightInv);
        }),
      ),
    ),
  ),
);

// ============================================================================
// 1. Chapter 14 — HoTT-Strict, Univalent, Gaunt, & Dagger Categories + `BZ2`
// ============================================================================

/** `IsStrictObjCat1(C)` := `IsSetGrpd(Obj C)` (`Ch. 14.1`). */
export function isStrictObjCat1G(C: Term): Term {
  return isSetGrpdG(cat1Obj(C));
}

export const isStrictObjCat1DefFn: Term = lamG('C', cat1G, (C) => isStrictObjCat1G(C));

/** Identity isomorphism `idIso1(C, x) : Iso1(C, x, x)`. */
export function idIso1(C: Term, x: Term): Term {
  const homXX = cat1Hom(C, x, x);
  const idX = cat1Id(C, x);
  const idIdEq = cat1IdLeft(C, x, x, idX);
  const lawsTy = (inv: Term): Term =>
    prodG(
      eqG(homXX, cat1Comp(C, x, x, x, inv, idX), idX),
      eqG(homXX, cat1Comp(C, x, x, x, idX, inv), idX),
    );
  return pairG(
    'to',
    homXX,
    (to) =>
      sigmaG('inv', homXX, (inv) =>
        prodG(
          eqG(homXX, cat1Comp(C, x, x, x, inv, to), idX),
          eqG(homXX, cat1Comp(C, x, x, x, to, inv), idX),
        ),
      ),
    idX,
    pairG(
      'inv',
      homXX,
      lawsTy,
      idX,
      pairNonDepG(
        eqG(homXX, cat1Comp(C, x, x, x, idX, idX), idX),
        eqG(homXX, cat1Comp(C, x, x, x, idX, idX), idX),
        idIdEq,
        idIdEq,
      ),
    ),
  );
}

/** Canonical map `idToIso1(C, x, y, p : x =_{Obj C} y) : Iso1(C, x, y)` (`Ch. 14.2`). */
export function idToIso1(C: Term, x: Term, y: Term, p: Term): Term {
  return eqJ(cat1Obj(C), x, ['y0', '_p'], (y0) => iso1G(C, x, y0), idIso1(C, x), y, p);
}

export const idToIso1DefFn: Term = lamG('C', cat1G, (C) =>
  lamG('x', cat1Obj(C), (x) =>
    lamG('y', cat1Obj(C), (y) =>
      lamG('p', eqG(cat1Obj(C), x, y), (p) => idToIso1(C, x, y, p)),
    ),
  ),
);

/** `IsUnivalentCat1(C)` := `Π (x y : Obj C), QuasiInverse(x = y, Iso1(C, x, y), idToIso1)` (`Ch. 14.2`). */
export function isUnivalentCat1G(C: Term): Term {
  const Obj = cat1Obj(C);
  return piG('x', Obj, (x) =>
    piG('y', Obj, (y) =>
      quasiInverseG(
        eqG(Obj, x, y),
        iso1G(C, x, y),
        lamG('p', eqG(Obj, x, y), (p) => idToIso1(C, x, y, p)),
      ),
    ),
  );
}

export const isUnivalentCat1DefFn: Term = lamG('C', cat1G, (C) => isUnivalentCat1G(C));

/** `IsGauntCat1(C)` := `IsStrictObjCat1(C) × IsUnivalentCat1(C)` (`Ch. 14.3`). */
export function isGauntCat1G(C: Term): Term {
  return prodG(isStrictObjCat1G(C), isUnivalentCat1G(C));
}

export const isGauntCat1DefFn: Term = lamG('C', cat1G, (C) => isGauntCat1G(C));

/**
 * Uniqueness of Two-Sided Inverses in any `IsSetCat1(C)` (`SIP.__iso1InvIsProp`):
 * For any `f : Hom_C(x, y)`, `Σ (g : Hom_C(y, x)), (g ∘ f = id_x) × (f ∘ g = id_y)` is `IsPropGrpd`,
 * and hence two `Iso1(C, x, y)` witnesses are equal iff their forward morphisms are equal!
 */
export function iso1InvWitnessTy(C: Term, x: Term, y: Term, f: Term): Term {
  const homYX = cat1Hom(C, y, x);
  const homXX = cat1Hom(C, x, x);
  const homYY = cat1Hom(C, y, y);
  return sigmaG('inv', homYX, (inv) =>
    prodG(
      eqG(homXX, cat1Comp(C, x, y, x, inv, f), cat1Id(C, x)),
      eqG(homYY, cat1Comp(C, y, x, y, f, inv), cat1Id(C, y)),
    ),
  );
}

export const iso1InvIsPropTy: Term = piG('C', cat1LargeG, (C) =>
  piG('_hSetHom', isSetCat1G(C), () =>
    piG('x', cat1Obj(C), (x) =>
      piG('y', cat1Obj(C), (y) =>
        piG('f', cat1Hom(C, x, y), (f) => isPropGrpdG(iso1InvWitnessTy(C, x, y, f))),
      ),
    ),
  ),
);

export const iso1InvIsPropProof: Term = lamG('C', cat1LargeG, (C) =>
  lamG('hSetHom', isSetCat1G(C), (hSetHom) =>
    lamG('x', cat1Obj(C), (x) =>
      lamG('y', cat1Obj(C), (y) =>
        lamG('f', cat1Hom(C, x, y), (f) => {
          const homYX = cat1Hom(C, y, x);
          const homXX = cat1Hom(C, x, x);
          const homYY = cat1Hom(C, y, y);
          const idX = cat1Id(C, x);
          const idY = cat1Id(C, y);
          const invTy = iso1InvWitnessTy(C, x, y, f);
          return lamG('w1', invTy, (w1) =>
            lamG('w2', invTy, (w2) => {
              const g1 = fstG(w1);
              const l1 = fstG(sndG(w1)); // g1 ∘ f = id_x
              const g2 = fstG(w2);
              const r2 = sndG(sndG(w2)); // f ∘ g2 = id_y
              // Chain: `g1 = g1 ∘ id_y = g1 ∘ (f ∘ g2) = (g1 ∘ f) ∘ g2 = id_x ∘ g2 = g2`
              const s1 = eqSym(homYX, cat1Comp(C, y, y, x, g1, idY), g1, cat1IdRight(C, y, x, g1));
              const s2 = eqAp(
                homYY,
                homYX,
                lamG('u', homYY, (u) => cat1Comp(C, y, y, x, g1, u)),
                idY,
                cat1Comp(C, y, x, y, f, g2),
                eqSym(homYY, cat1Comp(C, y, x, y, f, g2), idY, r2),
              );
              const s3 = cat1Assoc(C, y, x, y, x, g1, f, g2);
              const s4 = eqAp(
                homXX,
                homYX,
                lamG('u', homXX, (u) => cat1Comp(C, y, x, x, u, g2)),
                cat1Comp(C, x, y, x, g1, f),
                idX,
                l1,
              );
              const s5 = cat1IdLeft(C, y, x, g2);
              const c12 = eqTrans(homYX, g1, cat1Comp(C, y, y, x, g1, idY), cat1Comp(C, y, y, x, g1, cat1Comp(C, y, x, y, f, g2)), s2, s1);
              const c13 = eqTrans(homYX, g1, cat1Comp(C, y, y, x, g1, cat1Comp(C, y, x, y, f, g2)), cat1Comp(C, y, x, x, cat1Comp(C, x, y, x, g1, f), g2), s3, c12);
              const c14 = eqTrans(homYX, g1, cat1Comp(C, y, x, x, cat1Comp(C, x, y, x, g1, f), g2), cat1Comp(C, y, x, x, idX, g2), s4, c13);
              const g1EqG2 = eqTrans(homYX, g1, cat1Comp(C, y, x, x, idX, g2), g2, s5, c14);
              return sigmaSubtypeEq(
                'inv',
                homYX,
                (inv) =>
                  prodG(
                    eqG(homXX, cat1Comp(C, x, y, x, inv, f), idX),
                    eqG(homYY, cat1Comp(C, y, x, y, f, inv), idY),
                  ),
                (inv) =>
                  prodOfPropIsProp(
                    eqG(homXX, cat1Comp(C, x, y, x, inv, f), idX),
                    eqG(homYY, cat1Comp(C, y, x, y, f, inv), idY),
                    eqInSetIsProp(homXX, appG(hSetHom, x, x), cat1Comp(C, x, y, x, inv, f), idX),
                    eqInSetIsProp(homYY, appG(hSetHom, y, y), cat1Comp(C, y, x, y, f, inv), idY),
                  ),
                w1,
                w2,
                g1EqG2,
              );
            }),
          );
        }),
      ),
    ),
  ),
);

/** Lift `fst(e1) = fst(e2)` to `e1 =_{Iso1(C, x, y)} e2` whenever `IsSetCat1(C)`. */
export const iso1EqByToTy: Term = piG('C', cat1LargeG, (C) =>
  piG('_hSetHom', isSetCat1G(C), () =>
    piG('x', cat1Obj(C), (x) =>
      piG('y', cat1Obj(C), (y) =>
        piG('e1', iso1G(C, x, y), (e1) =>
          piG('e2', iso1G(C, x, y), (e2) =>
            arrG(eqG(cat1Hom(C, x, y), fstG(e1), fstG(e2)), eqG(iso1G(C, x, y), e1, e2)),
          ),
        ),
      ),
    ),
  ),
);

export const iso1EqByToProof: Term = lamG('C', cat1LargeG, (C) =>
  lamG('hSetHom', isSetCat1G(C), (hSetHom) =>
    lamG('x', cat1Obj(C), (x) =>
      lamG('y', cat1Obj(C), (y) =>
        lamG('e1', iso1G(C, x, y), (e1) =>
          lamG('e2', iso1G(C, x, y), (e2) =>
            lamG('eqTo', eqG(cat1Hom(C, x, y), fstG(e1), fstG(e2)), (eqTo) =>
              sigmaSubtypeEq(
                'to',
                cat1Hom(C, x, y),
                (to) => iso1InvWitnessTy(C, x, y, to),
                (to) => appG(globalRef('SIP.__iso1InvIsProp'), C, hSetHom, x, y, to),
                e1,
                e2,
                eqTo,
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

/**
 * **Ch. 14.3 — Gaunt Categories Have Propositional Isomorphism Spaces (`gauntCat1IsoIsPropProof`)**:
 * `IsGauntCat1(C) -> Π x y, IsPropGrpd(Iso1(C, x, y))` (`0` axioms!).
 */
export const gauntCat1IsoIsPropTy: Term = piG('C', cat1G, (C) =>
  arrG(
    isGauntCat1G(C),
    piG('x', cat1Obj(C), (x) => piG('y', cat1Obj(C), (y) => isPropGrpdG(iso1G(C, x, y)))),
  ),
);

export const gauntCat1IsoIsPropProof: Term = lamG('C', cat1G, (C) =>
  lamG('gaunt', isGauntCat1G(C), (gaunt) => {
    const Obj = cat1Obj(C);
    const hSetObj = fstG(gaunt);
    const univ = sndG(gaunt);
    return lamG('x', Obj, (x) =>
      lamG('y', Obj, (y) => {
        const eqXY = eqG(Obj, x, y);
        const isoXY = iso1G(C, x, y);
        const eqvAt = appG(univ, x, y);
        return isPropFromRetract(
          isoXY,
          eqXY,
          fstG(eqvAt),
          lamG('p', eqXY, (p) => idToIso1(C, x, y, p)),
          sndG(sndG(eqvAt)),
          eqInSetIsProp(Obj, hSetObj, x, y),
        );
      }),
    );
  }),
);

/**
 * `Poset1 : Grpd 1` (`Ch. 14.3`):
 * Antisymmetric preorder `(Obj, hSetObj, Leq, isPropLeq, reflLeq, transLeq, antisym)`.
 */
export const poset1G: Term = sigmaG('Obj', grpdU(0), (Obj) =>
  sigmaG('Leq', arrG(Obj, arrG(Obj, grpdU(0))), (Leq) =>
    prodG(
      isSetGrpdG(Obj),
      prodG(
        piG('x', Obj, (x) => piG('y', Obj, (y) => isPropGrpdG(appG(Leq, x, y)))),
        prodG(
          piG('x', Obj, (x) => appG(Leq, x, x)),
          prodG(
            piG('x', Obj, (x) =>
              piG('y', Obj, (y) =>
                piG('z', Obj, (z) =>
                  arrG(appG(Leq, y, z), arrG(appG(Leq, x, y), appG(Leq, x, z))),
                ),
              ),
            ),
            piG('x', Obj, (x) =>
              piG('y', Obj, (y) =>
                arrG(appG(Leq, x, y), arrG(appG(Leq, y, x), eqG(Obj, x, y))),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

export function posetToCat1(P: Term): Term {
  const Obj = projAt(P, 0, 7);
  const Leq = projAt(P, 1, 7);
  const isPropLeq = projAt(P, 3, 7);
  const reflLeq = projAt(P, 4, 7);
  const transLeq = projAt(P, 5, 7);
  const idLeft = lamG('x', Obj, (x) =>
    lamG('y', Obj, (y) =>
      lamG('f', appG(Leq, x, y), (f) =>
        appG(isPropLeq, x, y, appG(transLeq, x, y, y, appG(reflLeq, y), f), f),
      ),
    ),
  );
  const idRight = lamG('x', Obj, (x) =>
    lamG('y', Obj, (y) =>
      lamG('f', appG(Leq, x, y), (f) =>
        appG(isPropLeq, x, y, appG(transLeq, x, x, y, f, appG(reflLeq, x)), f),
      ),
    ),
  );
  const assoc = lamG('w', Obj, (w) =>
    lamG('x', Obj, (x) =>
      lamG('y', Obj, (y) =>
        lamG('z', Obj, (z) =>
          lamG('h', appG(Leq, y, z), (h) =>
            lamG('g', appG(Leq, x, y), (g) =>
              lamG('f', appG(Leq, w, x), (f) =>
                appG(
                  isPropLeq,
                  w,
                  z,
                  appG(transLeq, w, y, z, h, appG(transLeq, w, x, y, g, f)),
                  appG(transLeq, w, x, z, appG(transLeq, x, y, z, h, g), f),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  return mkCat1(Obj, Leq, reflLeq, transLeq, idLeft, idRight, assoc);
}

export const posetToCat1DefFn: Term = lamG('P', poset1G, (P) => posetToCat1(P));

/**
 * **Ch. 14.3 — Every Poset Is a Gaunt (Strict + Univalent) Category (`discretePosetIsGauntProof`, `0` axioms!)**.
 */
export const discretePosetIsGauntTy: Term = piG('P', poset1G, (P) =>
  isGauntCat1G(appG(globalRef('SIP.posetToCat1'), P)),
);

export const discretePosetIsGauntProof: Term = lamG('P', poset1G, (P) => {
  const C = appG(globalRef('SIP.posetToCat1'), P);
  const Obj = projAt(P, 0, 7);
  const Leq = projAt(P, 1, 7);
  const hSetObj = projAt(P, 2, 7);
  const isPropLeq = projAt(P, 3, 7);
  const antisym = projAt(P, 6, 7);
  const hSetHomC = lamG('x', Obj, (x) =>
    lamG('y', Obj, (y) =>
      appG(globalRef('Sheaf.__isPropIsSet'), appG(Leq, x, y), appG(isPropLeq, x, y)),
    ),
  );

  const univProof = lamG('x', Obj, (x) =>
    lamG('y', Obj, (y) => {
      const eqXY = eqG(Obj, x, y);
      const isoXY = iso1G(C, x, y);
      const toFn = lamG('p', eqXY, (p) => idToIso1(C, x, y, p));
      const invFn = lamG('e', isoXY, (e) => appG(antisym, x, y, fstG(e), fstG(sndG(e))));
      const leftLawTy = (g: Term): Term => piG('p', eqXY, (p) => eqG(eqXY, appG(g, appG(toFn, p)), p));
      const rightLawTy = (g: Term): Term => piG('e', isoXY, (e) => eqG(isoXY, appG(toFn, appG(g, e)), e));
      const leftInv = lamG('p', eqXY, (p) =>
        appG(eqInSetIsProp(Obj, hSetObj, x, y), appG(invFn, appG(toFn, p)), p),
      );
      const rightInv = lamG('e', isoXY, (e) => {
        const roundtripE = appG(toFn, appG(invFn, e));
        return appG(
          globalRef('SIP.__iso1EqByTo'),
          cat1ToLarge(C),
          hSetHomC,
          x,
          y,
          roundtripE,
          e,
          appG(isPropLeq, x, y, fstG(roundtripE), fstG(e)),
        );
      });
      return pairG(
        'inv',
        arrG(isoXY, eqXY),
        (g) => prodG(leftLawTy(g), rightLawTy(g)),
        invFn,
        pairNonDepG(leftLawTy(invFn), rightLawTy(invFn), leftInv, rightInv),
      );
    }),
  );

  return pairNonDepG(isStrictObjCat1G(C), isUnivalentCat1G(C), hSetObj, univProof);
});

/**
 * **Ch. 14.2 & `NC-12a` — Delooping `BZ2 : Cat1` of `Z/2Z`**:
 *   - `Obj = Unit` (so `IsStrictObjCat1(BZ2)` holds via `unitIsSetProof`!),
 *   - `Hom(u, v) = Bool` with XOR composition (`false` = 0, `true` = 1),
 *   - **Refutes `IsUnivalentCat1(BZ2) -> Empty`** because `flip = true` is a nontrivial
 *     automorphism while `tt =_{Unit} tt` is contractible!
 */
function boolXor(a: Term, b: Term): Term {
  return boolElim(
    '_a',
    () => boolG,
    b,
    boolElim('_b', () => boolG, boolTrue, boolFalse, b),
    a,
  );
}

const boolXorFalseL = (b: Term): Term => refl(boolG, b);

const boolXorFalseR = (a: Term): Term =>
  boolElim(
    'a0',
    (a0) => eqG(boolG, boolXor(a0, boolFalse), a0),
    refl(boolG, boolFalse),
    refl(boolG, boolTrue),
    a,
  );

const boolXorAssoc = (c: Term, b: Term, a: Term): Term =>
  appG(
    boolElim(
      'c0',
      (c0) =>
        piG('b0', boolG, (b0) =>
          piG('a0', boolG, (a0) =>
            eqG(boolG, boolXor(c0, boolXor(b0, a0)), boolXor(boolXor(c0, b0), a0)),
          ),
        ),
      lamG('b0', boolG, (b0) =>
        lamG('a0', boolG, (a0) => refl(boolG, boolXor(b0, a0))),
      ),
      lamG('b0', boolG, (b0) =>
        boolElim(
          'b1',
          (b1) =>
            piG('a0', boolG, (a0) =>
              eqG(boolG, boolXor(boolTrue, boolXor(b1, a0)), boolXor(boolXor(boolTrue, b1), a0)),
            ),
          lamG('a0', boolG, (a0) => refl(boolG, boolXor(boolTrue, a0))),
          lamG('a0', boolG, (a0) =>
            boolElim(
              'a1',
              (a1) =>
                eqG(
                  boolG,
                  boolXor(boolTrue, boolXor(boolTrue, a1)),
                  boolXor(boolXor(boolTrue, boolTrue), a1),
                ),
              refl(boolG, boolFalse),
              refl(boolG, boolTrue),
              a0,
            ),
          ),
          b0,
        ),
      ),
      c,
    ),
    b,
    a,
  );

export const bz2Cat1Def: Term = mkCat1(
  unitG,
  lamG('_x', unitG, () => lamG('_y', unitG, () => boolG)),
  lamG('_x', unitG, () => boolFalse),
  lamG('_x', unitG, () =>
    lamG('_y', unitG, () =>
      lamG('_z', unitG, () => lamG('g', boolG, (g) => lamG('f', boolG, (f) => boolXor(g, f)))),
    ),
  ),
  lamG('_x', unitG, () => lamG('_y', unitG, () => lamG('f', boolG, (f) => boolXorFalseL(f)))),
  lamG('_x', unitG, () => lamG('_y', unitG, () => lamG('f', boolG, (f) => boolXorFalseR(f)))),
  lamG('_w', unitG, () =>
    lamG('_x', unitG, () =>
      lamG('_y', unitG, () =>
        lamG('_z', unitG, () =>
          lamG('h', boolG, (h) =>
            lamG('g', boolG, (g) => lamG('f', boolG, (f) => boolXorAssoc(h, g, f))),
          ),
        ),
      ),
    ),
  ),
);

export const bz2StrictObjTy: Term = isStrictObjCat1G(globalRef('SIP.BZ2'));
export const bz2StrictObjProof: Term = unitIsSetProof;

/** Nontrivial involutive automorphism `flipIsoBZ2 : Iso1(BZ2, tt, tt)` (`true ⊕ true ≡ false`). */
export const bz2FlipIsoDef: Term = pairG(
  'to',
  boolG,
  (to) =>
    sigmaG('inv', boolG, (inv) =>
      prodG(eqG(boolG, boolXor(inv, to), boolFalse), eqG(boolG, boolXor(to, inv), boolFalse)),
    ),
  boolTrue,
  pairG(
    'inv',
    boolG,
    (inv) =>
      prodG(
        eqG(boolG, boolXor(inv, boolTrue), boolFalse),
        eqG(boolG, boolXor(boolTrue, inv), boolFalse),
      ),
    boolTrue,
    pairNonDepG(
      eqG(boolG, boolFalse, boolFalse),
      eqG(boolG, boolFalse, boolFalse),
      refl(boolG, boolFalse),
      refl(boolG, boolFalse),
    ),
  ),
);

export const bz2NotUnivalentCat1Ty: Term = arrG(isUnivalentCat1G(globalRef('SIP.BZ2')), emptyG);

export const bz2NotUnivalentCat1Proof: Term = lamG(
  'univ',
  isUnivalentCat1G(globalRef('SIP.BZ2')),
  (univ) => {
    const BZ2 = globalRef('SIP.BZ2');
    const flipIso = globalRef('SIP.bz2FlipIso');
    const eqTT = eqG(unitG, tt, tt);
    const isoTT = iso1G(BZ2, tt, tt);
    const eqvTT = appG(univ, tt, tt);
    const invFn = fstG(eqvTT);
    const sectFn = sndG(sndG(eqvTT));
    const pFlip = appG(invFn, flipIso);
    const pEqRefl = appG(
      eqInSetIsProp(unitG, globalRef('SIP.unit_is_set'), tt, tt),
      pFlip,
      refl(unitG, tt),
    );
    const idToPFlipEqId = eqAp(
      eqTT,
      isoTT,
      lamG('p', eqTT, (p) => idToIso1(BZ2, tt, tt, p)),
      pFlip,
      refl(unitG, tt),
      pEqRefl,
    );
    // `idIso1(BZ2, tt) = idToIso1(pFlip) = flipIso`
    const idEqFlip = eqTrans(
      isoTT,
      idIso1(BZ2, tt),
      idToIso1(BZ2, tt, tt, pFlip),
      flipIso,
      appG(sectFn, flipIso),
      eqSym(isoTT, idToIso1(BZ2, tt, tt, pFlip), idIso1(BZ2, tt), idToPFlipEqId),
    );
    const falseEqTrue = eqAp(isoTT, boolG, lamG('e', isoTT, (e) => fstG(e)), idIso1(BZ2, tt), flipIso, idEqFlip);
    return eqJ(
      boolG,
      boolFalse,
      ['b', '_q'],
      (b) => boolElim('_b0', () => grpdU(0), unitG, emptyG, b),
      tt,
      boolTrue,
      falseEqTrue,
    );
  },
);

/**
 * **Ch. 14.2 — Univalent Non-Strict 1-Groupoid Category `PathCat1(G, is1GrpdG)`**:
 * For ANY 1-groupoid `G` (`is1GrpdG : Π x y : G, IsSetGrpd(x =_G y)`), `PathCat1(G)` has
 * `Obj = G`, `Hom(x, y) = (x =_G y)`, and is **unconditionally `IsUnivalentCat1`**!
 * On `G = Circle`, `PathCat1(Circle)` is **univalent** while **refuting `IsStrictObjCat1`**!
 */
export function is1GrpdG(G: Term): Term {
  return piG('x', G, (x) => piG('y', G, (y) => isSetGrpdG(eqG(G, x, y))));
}

export function pathCat1(G: Term): Term {
  return mkCat1(
    G,
    lamG('x', G, (x) => lamG('y', G, (y) => eqG(G, x, y))),
    lamG('x', G, (x) => refl(G, x)),
    lamG('x', G, (x) =>
      lamG('y', G, (y) =>
        lamG('z', G, (z) =>
          lamG('g', eqG(G, y, z), (g) =>
            lamG('f', eqG(G, x, y), (f) => eqTrans(G, x, y, z, g, f)),
          ),
        ),
      ),
    ),
    lamG('x', G, (x) =>
      lamG('y', G, (y) => lamG('f', eqG(G, x, y), (f) => refl(eqG(G, x, y), f))),
    ),
    lamG('x', G, (x) =>
      lamG('y', G, (y) => lamG('f', eqG(G, x, y), (f) => refl(eqG(G, x, y), f))),
    ),
    lamG('w', G, (w) =>
      lamG('x', G, (x) =>
        lamG('y', G, (y) =>
          lamG('z', G, (z) =>
            lamG('h', eqG(G, y, z), (h) =>
              lamG('g', eqG(G, x, y), (g) =>
                lamG('f', eqG(G, w, x), (f) =>
                  refl(eqG(G, w, z), eqTrans(G, w, y, z, h, eqTrans(G, w, x, y, g, f))),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

export const pathCat1DefFn: Term = lamG('G', grpdU(0), (G) => pathCat1(G));

export const pathCat1IsUnivalentTy: Term = piG('G', grpdU(0), (G) =>
  arrG(is1GrpdG(G), isUnivalentCat1G(appG(globalRef('SIP.PathCat1'), G))),
);

export const pathCat1IsUnivalentProof: Term = lamG('G', grpdU(0), (G) =>
  lamG('is1G', is1GrpdG(G), (is1G) => {
    const C = appG(globalRef('SIP.PathCat1'), G);
    return lamG('x', G, (x) =>
      lamG('y', G, (y) => {
        const eqXY = eqG(G, x, y);
        const isoXY = iso1G(C, x, y);
        const toFn = lamG('p', eqXY, (p) => idToIso1(C, x, y, p));
        const invFn = lamG('e', isoXY, (e) => fstG(e));
        const leftLawTy = (h: Term): Term => piG('p', eqXY, (p) => eqG(eqXY, appG(h, appG(toFn, p)), p));
        const rightLawTy = (h: Term): Term => piG('e', isoXY, (e) => eqG(isoXY, appG(toFn, appG(h, e)), e));
        const leftInv = lamG('p', eqXY, (p) =>
          eqJ(
            G,
            x,
            ['y0', 'p0'],
            (y0, p0) => eqG(eqG(G, x, y0), fstG(idToIso1(C, x, y0, p0)), p0),
            refl(eqG(G, x, x), refl(G, x)),
            y,
            p,
          ),
        );
        const rightInv = lamG('e', isoXY, (e) => {
          const p = fstG(e);
          const toEq = eqJ(
            G,
            x,
            ['y0', 'p0'],
            (y0, p0) => eqG(eqG(G, x, y0), fstG(idToIso1(C, x, y0, p0)), p0),
            refl(eqG(G, x, x), refl(G, x)),
            y,
            p,
          );
          return appG(globalRef('SIP.__iso1EqByTo'), cat1ToLarge(C), is1G, x, y, idToIso1(C, x, y, p), e, toEq);
        });
        return pairG(
          'inv',
          arrG(isoXY, eqXY),
          (h) => prodG(leftLawTy(h), rightLawTy(h)),
          invFn,
          pairNonDepG(leftLawTy(invFn), rightLawTy(invFn), leftInv, rightInv),
        );
      }),
    );
  }),
);

/**
 * **Ch. 14.4–14.6 — Dagger Categories (`DaggerCat1`), `UnitaryIso1`, & Univalent Dagger Categories**:
 */
export function daggerData1Ty(C: Term): Term {
  const Obj = cat1Obj(C);
  const dagTy = piG('x', Obj, (x) =>
    piG('y', Obj, (y) => arrG(cat1Hom(C, x, y), cat1Hom(C, y, x))),
  );
  return sigmaG('dag', dagTy, (dag) =>
    prodG(
      piG('x', Obj, (x) => eqG(cat1Hom(C, x, x), appG(dag, x, x, cat1Id(C, x)), cat1Id(C, x))),
      prodG(
        piG('x', Obj, (x) =>
          piG('y', Obj, (y) =>
            piG('z', Obj, (z) =>
              piG('g', cat1Hom(C, y, z), (g) =>
                piG('f', cat1Hom(C, x, y), (f) =>
                  eqG(
                    cat1Hom(C, z, x),
                    appG(dag, x, z, cat1Comp(C, x, y, z, g, f)),
                    cat1Comp(C, z, y, x, appG(dag, x, y, f), appG(dag, y, z, g)),
                  ),
                ),
              ),
            ),
          ),
        ),
        piG('x', Obj, (x) =>
          piG('y', Obj, (y) =>
            piG('f', cat1Hom(C, x, y), (f) =>
              eqG(cat1Hom(C, x, y), appG(dag, y, x, appG(dag, x, y, f)), f),
            ),
          ),
        ),
      ),
    ),
  );
}

export const daggerCat1G: Term = sigmaG('C', cat1G, (C) => daggerData1Ty(C));

export const daggerBaseCat1 = (D: Term): Term => fstG(D);
export const daggerOp = (D: Term, x: Term, y: Term, f: Term): Term =>
  appG(fstG(sndG(D)), x, y, f);
export const daggerIdLaw = (D: Term, x: Term): Term => appG(fstG(sndG(sndG(D))), x);

/** `UnitaryIso1(D, x, y)` := `Σ (u : Hom(x, y)), (u† ∘ u = id_x) × (u ∘ u† = id_y)` (`Ch. 14.5`). */
export function unitaryIso1G(D: Term, x: Term, y: Term): Term {
  const C = daggerBaseCat1(D);
  const homXY = cat1Hom(C, x, y);
  const homXX = cat1Hom(C, x, x);
  const homYY = cat1Hom(C, y, y);
  return sigmaG('u', homXY, (u) => {
    const uDag = daggerOp(D, x, y, u);
    return prodG(
      eqG(homXX, cat1Comp(C, x, y, x, uDag, u), cat1Id(C, x)),
      eqG(homYY, cat1Comp(C, y, x, y, u, uDag), cat1Id(C, y)),
    );
  });
}

export const unitaryToIso1Ty: Term = piG('D', daggerCat1G, (D) =>
  piG('x', cat1Obj(daggerBaseCat1(D)), (x) =>
    piG('y', cat1Obj(daggerBaseCat1(D)), (y) =>
      arrG(unitaryIso1G(D, x, y), iso1G(daggerBaseCat1(D), x, y)),
    ),
  ),
);

export const unitaryToIso1DefFn: Term = lamG('D', daggerCat1G, (D) => {
  const C = daggerBaseCat1(D);
  return lamG('x', cat1Obj(C), (x) =>
    lamG('y', cat1Obj(C), (y) =>
      lamG('uIso', unitaryIso1G(D, x, y), (uIso) => {
        const u = fstG(uIso);
        const uDag = daggerOp(D, x, y, u);
        const homXY = cat1Hom(C, x, y);
        const homYX = cat1Hom(C, y, x);
        const homXX = cat1Hom(C, x, x);
        const homYY = cat1Hom(C, y, y);
        return pairG(
          'to',
          homXY,
          (to) => iso1InvWitnessTy(C, x, y, to),
          u,
          pairG(
            'inv',
            homYX,
            (inv) =>
              prodG(
                eqG(homXX, cat1Comp(C, x, y, x, inv, u), cat1Id(C, x)),
                eqG(homYY, cat1Comp(C, y, x, y, u, inv), cat1Id(C, y)),
              ),
            uDag,
            sndG(uIso),
          ),
        );
      }),
    ),
  );
});

export function idUnitaryIso1(D: Term, x: Term): Term {
  const C = daggerBaseCat1(D);
  const homXX = cat1Hom(C, x, x);
  const idX = cat1Id(C, x);
  const dagIdEq = daggerIdLaw(D, x);
  const leftEq = eqTrans(
    homXX,
    cat1Comp(C, x, x, x, daggerOp(D, x, x, idX), idX),
    cat1Comp(C, x, x, x, idX, idX),
    idX,
    cat1IdLeft(C, x, x, idX),
    eqAp(homXX, homXX, lamG('w', homXX, (w) => cat1Comp(C, x, x, x, w, idX)), daggerOp(D, x, x, idX), idX, dagIdEq),
  );
  const rightEq = eqTrans(
    homXX,
    cat1Comp(C, x, x, x, idX, daggerOp(D, x, x, idX)),
    cat1Comp(C, x, x, x, idX, idX),
    idX,
    cat1IdLeft(C, x, x, idX),
    eqAp(homXX, homXX, lamG('w', homXX, (w) => cat1Comp(C, x, x, x, idX, w)), daggerOp(D, x, x, idX), idX, dagIdEq),
  );
  return pairG(
    'u',
    homXX,
    (u) => {
      const uDag = daggerOp(D, x, x, u);
      return prodG(
        eqG(homXX, cat1Comp(C, x, x, x, uDag, u), idX),
        eqG(homXX, cat1Comp(C, x, x, x, u, uDag), idX),
      );
    },
    idX,
    pairNonDepG(
      eqG(homXX, cat1Comp(C, x, x, x, daggerOp(D, x, x, idX), idX), idX),
      eqG(homXX, cat1Comp(C, x, x, x, idX, daggerOp(D, x, x, idX)), idX),
      leftEq,
      rightEq,
    ),
  );
}

export function idToUnitaryIso1(D: Term, x: Term, y: Term, p: Term): Term {
  return eqJ(
    cat1Obj(daggerBaseCat1(D)),
    x,
    ['y0', '_p'],
    (y0) => unitaryIso1G(D, x, y0),
    idUnitaryIso1(D, x),
    y,
    p,
  );
}

export function isUnivalentDaggerCat1G(D: Term): Term {
  const Obj = cat1Obj(daggerBaseCat1(D));
  return piG('x', Obj, (x) =>
    piG('y', Obj, (y) =>
      quasiInverseG(
        eqG(Obj, x, y),
        unitaryIso1G(D, x, y),
        lamG('p', eqG(Obj, x, y), (p) => idToUnitaryIso1(D, x, y, p)),
      ),
    ),
  );
}

/**
 * Concrete Univalent Dagger Category `pathDaggerCat1(G)` (`Ch. 14.5`):
 * For any 1-groupoid `G`, `PathCat1(G)` equipped with `dag := eqSym` is a **Univalent Dagger Category**!
 */
export const pathDaggerCat1DefFn: Term = lamG('G', grpdU(0), (G) => {
  const C = appG(globalRef('SIP.PathCat1'), G);
  const dagTy = piG('x', G, (x) => piG('y', G, (y) => arrG(eqG(G, x, y), eqG(G, y, x))));
  const dagFn = lamG('x', G, (x) =>
    lamG('y', G, (y) => lamG('p', eqG(G, x, y), (p) => eqSym(G, x, y, p))),
  );
  const dagId = lamG('x', G, (x) => refl(eqG(G, x, x), refl(G, x)));
  const dagComp = lamG('x', G, (x) =>
    lamG('y', G, (y) =>
      lamG('z', G, (z) =>
        lamG('g', eqG(G, y, z), (g) =>
          lamG('f', eqG(G, x, y), (f) =>
            refl(eqG(G, z, x), eqSym(G, x, z, eqTrans(G, x, y, z, g, f))),
          ),
        ),
      ),
    ),
  );
  const dagInvol = lamG('x', G, (x) =>
    lamG('y', G, (y) => lamG('f', eqG(G, x, y), (f) => refl(eqG(G, x, y), f))),
  );
  return pairG(
    'C',
    cat1G,
    (C0) => daggerData1Ty(C0),
    C,
    pairG(
      'dag',
      dagTy,
      (dag) =>
        prodG(
          piG('x', G, (x) => eqG(eqG(G, x, x), appG(dag, x, x, refl(G, x)), refl(G, x))),
          prodG(
            piG('x', G, (x) =>
              piG('y', G, (y) =>
                piG('z', G, (z) =>
                  piG('g', eqG(G, y, z), (g) =>
                    piG('f', eqG(G, x, y), (f) =>
                      eqG(
                        eqG(G, z, x),
                        appG(dag, x, z, eqTrans(G, x, y, z, g, f)),
                        eqTrans(G, z, y, x, appG(dag, x, y, f), appG(dag, y, z, g)),
                      ),
                    ),
                  ),
                ),
              ),
            ),
            piG('x', G, (x) =>
              piG('y', G, (y) =>
                piG('f', eqG(G, x, y), (f) => eqG(eqG(G, x, y), appG(dag, y, x, appG(dag, x, y, f)), f)),
              ),
            ),
          ),
        ),
      dagFn,
      pairNonDepG(
        piG('x', G, (x) => eqG(eqG(G, x, x), refl(G, x), refl(G, x))),
        prodG(
          piG('x', G, (x) =>
            piG('y', G, (y) =>
              piG('z', G, (z) =>
                piG('g', eqG(G, y, z), (g) =>
                  piG('f', eqG(G, x, y), (f) =>
                    eqG(
                      eqG(G, z, x),
                      eqSym(G, x, z, eqTrans(G, x, y, z, g, f)),
                      eqTrans(G, z, y, x, eqSym(G, x, y, f), eqSym(G, y, z, g)),
                    ),
                  ),
                ),
              ),
            ),
          ),
          piG('x', G, (x) => piG('y', G, (y) => piG('f', eqG(G, x, y), (f) => eqG(eqG(G, x, y), f, f)))),
        ),
        dagId,
        pairNonDepG(
          piG('x', G, (x) =>
            piG('y', G, (y) =>
              piG('z', G, (z) =>
                piG('g', eqG(G, y, z), (g) =>
                  piG('f', eqG(G, x, y), (f) =>
                    eqG(
                      eqG(G, z, x),
                      eqSym(G, x, z, eqTrans(G, x, y, z, g, f)),
                      eqTrans(G, z, y, x, eqSym(G, x, y, f), eqSym(G, y, z, g)),
                    ),
                  ),
                ),
              ),
            ),
          ),
          piG('x', G, (x) => piG('y', G, (y) => piG('f', eqG(G, x, y), (f) => eqG(eqG(G, x, y), f, f)))),
          dagComp,
          dagInvol,
        ),
      ),
    ),
  );
});

export const pathDaggerCat1IsUnivalentTy: Term = piG('G', grpdU(0), (G) =>
  arrG(is1GrpdG(G), isUnivalentDaggerCat1G(appG(globalRef('SIP.PathDaggerCat1'), G))),
);

export const pathDaggerCat1IsUnivalentProof: Term = lamG('G', grpdU(0), (G) =>
  lamG('is1G', is1GrpdG(G), (is1G) => {
    const D = appG(globalRef('SIP.PathDaggerCat1'), G);
    return lamG('x', G, (x) =>
      lamG('y', G, (y) => {
        const eqXY = eqG(G, x, y);
        const unitXY = unitaryIso1G(D, x, y);
        const toFn = lamG('p', eqXY, (p) => idToUnitaryIso1(D, x, y, p));
        const invFn = lamG('uIso', unitXY, (uIso) => fstG(uIso));
        const leftLawTy = (h: Term): Term => piG('p', eqXY, (p) => eqG(eqXY, appG(h, appG(toFn, p)), p));
        const rightLawTy = (h: Term): Term => piG('uIso', unitXY, (uIso) => eqG(unitXY, appG(toFn, appG(h, uIso)), uIso));
        const leftInv = lamG('p', eqXY, (p) =>
          eqJ(
            G,
            x,
            ['y0', 'p0'],
            (y0, p0) => eqG(eqG(G, x, y0), fstG(idToUnitaryIso1(D, x, y0, p0)), p0),
            refl(eqG(G, x, x), refl(G, x)),
            y,
            p,
          ),
        );
        const rightInv = lamG('uIso', unitXY, (uIso) => {
          const u = fstG(uIso);
          const toEq = eqJ(
            G,
            x,
            ['y0', 'p0'],
            (y0, p0) => eqG(eqG(G, x, y0), fstG(idToUnitaryIso1(D, x, y0, p0)), p0),
            refl(eqG(G, x, x), refl(G, x)),
            y,
            u,
          );
          return sigmaSubtypeEq(
            'u0',
            eqXY,
            (u0) =>
              prodG(
                eqG(eqG(G, x, x), eqTrans(G, x, y, x, eqSym(G, x, y, u0), u0), refl(G, x)),
                eqG(eqG(G, y, y), eqTrans(G, y, x, y, u0, eqSym(G, x, y, u0)), refl(G, y)),
              ),
            (u0) =>
              prodOfPropIsProp(
                eqG(eqG(G, x, x), eqTrans(G, x, y, x, eqSym(G, x, y, u0), u0), refl(G, x)),
                eqG(eqG(G, y, y), eqTrans(G, y, x, y, u0, eqSym(G, x, y, u0)), refl(G, y)),
                eqInSetIsProp(eqG(G, x, x), appG(is1G, x, x), eqTrans(G, x, y, x, eqSym(G, x, y, u0), u0), refl(G, x)),
                eqInSetIsProp(eqG(G, y, y), appG(is1G, y, y), eqTrans(G, y, x, y, u0, eqSym(G, x, y, u0)), refl(G, y)),
              ),
            idToUnitaryIso1(D, x, y, u),
            uIso,
            toEq,
          );
        });
        return pairG(
          'inv',
          arrG(unitXY, eqXY),
          (h) => prodG(leftLawTy(h), rightLawTy(h)),
          invFn,
          pairNonDepG(leftLawTy(invFn), rightLawTy(invFn), leftInv, rightInv),
        );
      }),
    );
  }),
);

// ============================================================================
// 2. Chapter 15 — Standard Notion of Structure & Theorem 15.3 (SIP)
// ============================================================================

/**
 * `StructureData1(C) : Grpd 1` (`Ch. 15.1`):
 *   `P : Obj C -> Grpd 0`
 *   `H : Π x y, P x -> P y -> Hom_C(x, y) -> Grpd 0`
 *   `isPropH : Π x y α β f, IsPropGrpd(H x y α β f)`
 *   `hId : Π x α, H x x α α (id_C x)`
 *   `hComp : Π x y z α β γ g f, H y z β γ g -> H x y α β f -> H x z α γ (g ∘ f)`
 */
export function structureData1Ty(C: Term): Term {
  const Obj = cat1Obj(C);
  const hFieldTy = (P: Term): Term =>
    piG('x', Obj, (x) =>
      piG('y', Obj, (y) =>
        arrG(appG(P, x), arrG(appG(P, y), arrG(cat1Hom(C, x, y), grpdU(0)))),
      ),
    );
  return sigmaG('P', arrG(Obj, grpdU(0)), (P) =>
    sigmaG('H', hFieldTy(P), (H) =>
      prodG(
        piG('x', Obj, (x) =>
          piG('y', Obj, (y) =>
            piG('a', appG(P, x), (a) =>
              piG('b', appG(P, y), (b) =>
                piG('f', cat1Hom(C, x, y), (f) => isPropGrpdG(appG(H, x, y, a, b, f))),
              ),
            ),
          ),
        ),
        prodG(
          piG('x', Obj, (x) => piG('a', appG(P, x), (a) => appG(H, x, x, a, a, cat1Id(C, x)))),
          piG('x', Obj, (x) =>
            piG('y', Obj, (y) =>
              piG('z', Obj, (z) =>
                piG('a', appG(P, x), (a) =>
                  piG('b', appG(P, y), (b) =>
                    piG('c', appG(P, z), (c) =>
                      piG('g', cat1Hom(C, y, z), (g) =>
                        piG('f', cat1Hom(C, x, y), (f) =>
                          arrG(
                            appG(H, y, z, b, c, g),
                            arrG(
                              appG(H, x, y, a, b, f),
                              appG(H, x, z, a, c, cat1Comp(C, x, y, z, g, f)),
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
        ),
      ),
    ),
  );
}

export const strP = (S: Term, x: Term): Term => appG(projAt(S, 0, 5), x);
export const strPFn = (S: Term): Term => projAt(S, 0, 5);
export const strH = (S: Term, x: Term, y: Term, a: Term, b: Term, f: Term): Term =>
  appG(projAt(S, 1, 5), x, y, a, b, f);
export const strIsPropH = (S: Term, x: Term, y: Term, a: Term, b: Term, f: Term): Term =>
  appG(projAt(S, 2, 5), x, y, a, b, f);
export const strHId = (S: Term, x: Term, a: Term): Term => appG(projAt(S, 3, 5), x, a);
export const strHComp = (
  S: Term,
  x: Term,
  y: Term,
  z: Term,
  a: Term,
  b: Term,
  c: Term,
  g: Term,
  f: Term,
  hg: Term,
  hf: Term,
): Term => appG(projAt(S, 4, 5), x, y, z, a, b, c, g, f, hg, hf);

/** Fiber isomorphism over `id_x`: `FiberIso1(C, S, x, α, β) := H x x α β (id_x) × H x x β α (id_x)`. */
export function fiberIso1G(C: Term, S: Term, x: Term, a: Term, b: Term): Term {
  const idX = cat1Id(C, x);
  return prodG(strH(S, x, x, a, b, idX), strH(S, x, x, b, a, idX));
}

export function idToFiberIso1(C: Term, S: Term, x: Term, a: Term, b: Term, p: Term): Term {
  const idX = cat1Id(C, x);
  const reflFib = pairNonDepG(
    strH(S, x, x, a, a, idX),
    strH(S, x, x, a, a, idX),
    strHId(S, x, a),
    strHId(S, x, a),
  );
  return eqJ(strP(S, x), a, ['b0', '_p'], (b0) => fiberIso1G(C, S, x, a, b0), reflFib, b, p);
}

/** `IsStandardStructure1(C, S)` (`Ch. 15.2`). */
export function isStandardStructure1G(C: Term, S: Term): Term {
  const Obj = cat1Obj(C);
  return piG('x', Obj, (x) =>
    piG('a', strP(S, x), (a) =>
      piG('b', strP(S, x), (b) =>
        quasiInverseG(
          eqG(strP(S, x), a, b),
          fiberIso1G(C, S, x, a, b),
          lamG('p', eqG(strP(S, x), a, b), (p) => idToFiberIso1(C, S, x, a, b, p)),
        ),
      ),
    ),
  );
}

/**
 * **Proposition 15.2 (`antisymGivesStandardStructureProof`, `0` axioms!)**:
 * If `P x` is an `hSet` for each `x : Obj C` and the fiber preorder `α ≤_x β := H x x α β (id_x)`
 * is antisymmetric (`H x x α β (id_x) -> H x x β α (id_x) -> α =_{P x} β`), then `(P, H)` is a
 * **Standard Notion of Structure** (`IsStandardStructure1(C, S)`)!
 */
export const antisymGivesStandardStructureTy: Term = piG('C', cat1LargeG, (C) =>
  piG('S', structureData1Ty(C), (S) =>
    arrG(
      piG('x', cat1Obj(C), (x) => isSetGrpdG(strP(S, x))),
      arrG(
        piG('x', cat1Obj(C), (x) =>
          piG('a', strP(S, x), (a) =>
            piG('b', strP(S, x), (b) =>
              arrG(
                strH(S, x, x, a, b, cat1Id(C, x)),
                arrG(strH(S, x, x, b, a, cat1Id(C, x)), eqG(strP(S, x), a, b)),
              ),
            ),
          ),
        ),
        isStandardStructure1G(C, S),
      ),
    ),
  ),
);

export const antisymGivesStandardStructureProof: Term = lamG('C', cat1LargeG, (C) =>
  lamG('S', structureData1Ty(C), (S) =>
    lamG('hSetP', piG('x', cat1Obj(C), (x) => isSetGrpdG(strP(S, x))), (hSetP) =>
      lamG(
        'antisym',
        piG('x', cat1Obj(C), (x) =>
          piG('a', strP(S, x), (a) =>
            piG('b', strP(S, x), (b) =>
              arrG(
                strH(S, x, x, a, b, cat1Id(C, x)),
                arrG(strH(S, x, x, b, a, cat1Id(C, x)), eqG(strP(S, x), a, b)),
              ),
            ),
          ),
        ),
        (antisym) =>
          lamG('x', cat1Obj(C), (x) =>
            lamG('a', strP(S, x), (a) =>
              lamG('b', strP(S, x), (b) => {
                const eqAB = eqG(strP(S, x), a, b);
                const fibAB = fiberIso1G(C, S, x, a, b);
                const idX = cat1Id(C, x);
                const toFn = lamG('p', eqAB, (p) => idToFiberIso1(C, S, x, a, b, p));
                const invFn = lamG('fib', fibAB, (fib) =>
                  appG(antisym, x, a, b, fstG(fib), sndG(fib)),
                );
                const leftLawTy = (h: Term): Term =>
                  piG('p', eqAB, (p) => eqG(eqAB, appG(h, appG(toFn, p)), p));
                const rightLawTy = (h: Term): Term =>
                  piG('fib', fibAB, (fib) => eqG(fibAB, appG(toFn, appG(h, fib)), fib));
                const leftInv = lamG('p', eqAB, (p) =>
                  appG(eqInSetIsProp(strP(S, x), appG(hSetP, x), a, b), appG(invFn, appG(toFn, p)), p),
                );
                const rightInv = lamG('fib', fibAB, (fib) =>
                  appG(
                    prodOfPropIsProp(
                      strH(S, x, x, a, b, idX),
                      strH(S, x, x, b, a, idX),
                      strIsPropH(S, x, x, a, b, idX),
                      strIsPropH(S, x, x, b, a, idX),
                    ),
                    appG(toFn, appG(invFn, fib)),
                    fib,
                  ),
                );
                return pairG(
                  'inv',
                  arrG(fibAB, eqAB),
                  (h) => prodG(leftLawTy(h), rightLawTy(h)),
                  invFn,
                  pairNonDepG(leftLawTy(invFn), rightLawTy(invFn), leftInv, rightInv),
                );
              }),
            ),
          ),
      ),
    ),
  ),
);

// Opaque categorical laws for `StructuredCat1(C, S)` (`Ch. 15.1`):
function strObjInline(C: Term, S: Term): Term {
  return sigmaG('x', cat1Obj(C), (x) => strP(S, x));
}

function strHomInline(C: Term, S: Term, u: Term, v: Term): Term {
  return sigmaG('f', cat1Hom(C, fstG(u), fstG(v)), (f) =>
    strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
  );
}

const strIdLeftLawTy: Term = piG('C', cat1LargeG, (C) =>
  piG('S', structureData1Ty(C), (S) => {
    const ObjS = strObjInline(C, S);
    return piG('u', ObjS, (u) =>
      piG('v', ObjS, (v) =>
        piG('m', strHomInline(C, S, u, v), (m) =>
          eqG(
            strHomInline(C, S, u, v),
            pairG(
              'f',
              cat1Hom(C, fstG(u), fstG(v)),
              (f) => strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
              cat1Comp(C, fstG(u), fstG(v), fstG(v), cat1Id(C, fstG(v)), fstG(m)),
              strHComp(
                S,
                fstG(u),
                fstG(v),
                fstG(v),
                sndG(u),
                sndG(v),
                sndG(v),
                cat1Id(C, fstG(v)),
                fstG(m),
                strHId(S, fstG(v), sndG(v)),
                sndG(m),
              ),
            ),
            m,
          ),
        ),
      ),
    );
  }),
);

const strIdLeftLawProof: Term = lamG('C', cat1LargeG, (C) =>
  lamG('S', structureData1Ty(C), (S) => {
    const ObjS = strObjInline(C, S);
    return lamG('u', ObjS, (u) =>
      lamG('v', ObjS, (v) =>
        lamG('m', strHomInline(C, S, u, v), (m) =>
          sigmaSubtypeEq(
            'f',
            cat1Hom(C, fstG(u), fstG(v)),
            (f) => strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
            (f) => strIsPropH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
            pairG(
              'f',
              cat1Hom(C, fstG(u), fstG(v)),
              (f) => strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
              cat1Comp(C, fstG(u), fstG(v), fstG(v), cat1Id(C, fstG(v)), fstG(m)),
              strHComp(
                S,
                fstG(u),
                fstG(v),
                fstG(v),
                sndG(u),
                sndG(v),
                sndG(v),
                cat1Id(C, fstG(v)),
                fstG(m),
                strHId(S, fstG(v), sndG(v)),
                sndG(m),
              ),
            ),
            m,
            cat1IdLeft(C, fstG(u), fstG(v), fstG(m)),
          ),
        ),
      ),
    );
  }),
);

const strIdRightLawTy: Term = piG('C', cat1LargeG, (C) =>
  piG('S', structureData1Ty(C), (S) => {
    const ObjS = strObjInline(C, S);
    return piG('u', ObjS, (u) =>
      piG('v', ObjS, (v) =>
        piG('m', strHomInline(C, S, u, v), (m) =>
          eqG(
            strHomInline(C, S, u, v),
            pairG(
              'f',
              cat1Hom(C, fstG(u), fstG(v)),
              (f) => strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
              cat1Comp(C, fstG(u), fstG(u), fstG(v), fstG(m), cat1Id(C, fstG(u))),
              strHComp(
                S,
                fstG(u),
                fstG(u),
                fstG(v),
                sndG(u),
                sndG(u),
                sndG(v),
                fstG(m),
                cat1Id(C, fstG(u)),
                sndG(m),
                strHId(S, fstG(u), sndG(u)),
              ),
            ),
            m,
          ),
        ),
      ),
    );
  }),
);

const strIdRightLawProof: Term = lamG('C', cat1LargeG, (C) =>
  lamG('S', structureData1Ty(C), (S) => {
    const ObjS = strObjInline(C, S);
    return lamG('u', ObjS, (u) =>
      lamG('v', ObjS, (v) =>
        lamG('m', strHomInline(C, S, u, v), (m) =>
          sigmaSubtypeEq(
            'f',
            cat1Hom(C, fstG(u), fstG(v)),
            (f) => strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
            (f) => strIsPropH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
            pairG(
              'f',
              cat1Hom(C, fstG(u), fstG(v)),
              (f) => strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
              cat1Comp(C, fstG(u), fstG(u), fstG(v), fstG(m), cat1Id(C, fstG(u))),
              strHComp(
                S,
                fstG(u),
                fstG(u),
                fstG(v),
                sndG(u),
                sndG(u),
                sndG(v),
                fstG(m),
                cat1Id(C, fstG(u)),
                sndG(m),
                strHId(S, fstG(u), sndG(u)),
              ),
            ),
            m,
            cat1IdRight(C, fstG(u), fstG(v), fstG(m)),
          ),
        ),
      ),
    );
  }),
);

const strAssocLawTy: Term = piG('C', cat1LargeG, (C) =>
  piG('S', structureData1Ty(C), (S) => {
    const ObjS = strObjInline(C, S);
    const compS = (u: Term, v: Term, w: Term, g: Term, f: Term): Term =>
      pairG(
        'k',
        cat1Hom(C, fstG(u), fstG(w)),
        (k) => strH(S, fstG(u), fstG(w), sndG(u), sndG(w), k),
        cat1Comp(C, fstG(u), fstG(v), fstG(w), fstG(g), fstG(f)),
        strHComp(
          S,
          fstG(u),
          fstG(v),
          fstG(w),
          sndG(u),
          sndG(v),
          sndG(w),
          fstG(g),
          fstG(f),
          sndG(g),
          sndG(f),
        ),
      );
    return piG('u0', ObjS, (u0) =>
      piG('u1', ObjS, (u1) =>
        piG('u2', ObjS, (u2) =>
          piG('u3', ObjS, (u3) =>
            piG('h', strHomInline(C, S, u2, u3), (h) =>
              piG('g', strHomInline(C, S, u1, u2), (g) =>
                piG('f', strHomInline(C, S, u0, u1), (f) =>
                  eqG(
                    strHomInline(C, S, u0, u3),
                    compS(u0, u2, u3, h, compS(u0, u1, u2, g, f)),
                    compS(u0, u1, u3, compS(u1, u2, u3, h, g), f),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    );
  }),
);

const strAssocLawProof: Term = lamG('C', cat1LargeG, (C) =>
  lamG('S', structureData1Ty(C), (S) => {
    const ObjS = strObjInline(C, S);
    const compS = (u: Term, v: Term, w: Term, g: Term, f: Term): Term =>
      pairG(
        'k',
        cat1Hom(C, fstG(u), fstG(w)),
        (k) => strH(S, fstG(u), fstG(w), sndG(u), sndG(w), k),
        cat1Comp(C, fstG(u), fstG(v), fstG(w), fstG(g), fstG(f)),
        strHComp(
          S,
          fstG(u),
          fstG(v),
          fstG(w),
          sndG(u),
          sndG(v),
          sndG(w),
          fstG(g),
          fstG(f),
          sndG(g),
          sndG(f),
        ),
      );
    return lamG('u0', ObjS, (u0) =>
      lamG('u1', ObjS, (u1) =>
        lamG('u2', ObjS, (u2) =>
          lamG('u3', ObjS, (u3) =>
            lamG('h', strHomInline(C, S, u2, u3), (h) =>
              lamG('g', strHomInline(C, S, u1, u2), (g) =>
                lamG('f', strHomInline(C, S, u0, u1), (f) =>
                  sigmaSubtypeEq(
                    'k',
                    cat1Hom(C, fstG(u0), fstG(u3)),
                    (k) => strH(S, fstG(u0), fstG(u3), sndG(u0), sndG(u3), k),
                    (k) => strIsPropH(S, fstG(u0), fstG(u3), sndG(u0), sndG(u3), k),
                    compS(u0, u2, u3, h, compS(u0, u1, u2, g, f)),
                    compS(u0, u1, u3, compS(u1, u2, u3, h, g), f),
                    cat1Assoc(
                      C,
                      fstG(u0),
                      fstG(u1),
                      fstG(u2),
                      fstG(u3),
                      fstG(h),
                      fstG(g),
                      fstG(f),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    );
  }),
);

/** Total Structured Category `StructuredCat1(C, S) : LargeCat1` (`Ch. 15.1`). */
export const structuredCat1Ty: Term = piG('C', cat1LargeG, (C) =>
  arrG(structureData1Ty(C), cat1LargeG),
);

export const structuredCat1DefFn: Term = lamG('C', cat1LargeG, (C) =>
  lamG('S', structureData1Ty(C), (S) => {
    const ObjS = strObjInline(C, S);
    const HomS = lamG('u', ObjS, (u) => lamG('v', ObjS, (v) => strHomInline(C, S, u, v)));
    const idS = lamG('u', ObjS, (u) =>
      pairG(
        'f',
        cat1Hom(C, fstG(u), fstG(u)),
        (f) => strH(S, fstG(u), fstG(u), sndG(u), sndG(u), f),
        cat1Id(C, fstG(u)),
        strHId(S, fstG(u), sndG(u)),
      ),
    );
    const compS = lamG('u', ObjS, (u) =>
      lamG('v', ObjS, (v) =>
        lamG('w', ObjS, (w) =>
          lamG('g', strHomInline(C, S, v, w), (g) =>
            lamG('f', strHomInline(C, S, u, v), (f) =>
              pairG(
                'k',
                cat1Hom(C, fstG(u), fstG(w)),
                (k) => strH(S, fstG(u), fstG(w), sndG(u), sndG(w), k),
                cat1Comp(C, fstG(u), fstG(v), fstG(w), fstG(g), fstG(f)),
                strHComp(
                  S,
                  fstG(u),
                  fstG(v),
                  fstG(w),
                  sndG(u),
                  sndG(v),
                  sndG(w),
                  fstG(g),
                  fstG(f),
                  sndG(g),
                  sndG(f),
                ),
              ),
            ),
          ),
        ),
      ),
    );
    return mkCat1Large(
      ObjS,
      HomS,
      idS,
      compS,
      appG(globalRef('SIP.__strIdLeft'), C, S),
      appG(globalRef('SIP.__strIdRight'), C, S),
      appG(globalRef('SIP.__strAssoc'), C, S),
    );
  }),
);

export function structuredCat1(C: Term, S: Term): Term {
  return appG(globalRef('SIP.StructuredCat1'), C, S);
}

/** `IsSetCat1(C) -> IsSetCat1(StructuredCat1(C, S))`. */
export const structuredCat1IsSetCatTy: Term = piG('C', cat1LargeG, (C) =>
  piG('S', structureData1Ty(C), (S) =>
    arrG(isSetCat1G(C), isSetCat1G(structuredCat1(C, S))),
  ),
);

export const structuredCat1IsSetCatProof: Term = lamG('C', cat1LargeG, (C) =>
  lamG('S', structureData1Ty(C), (S) =>
    lamG('hSetC', isSetCat1G(C), (hSetC) => {
      const ObjS = strObjInline(C, S);
      return lamG('u', ObjS, (u) =>
        lamG('v', ObjS, (v) =>
          appG(
            globalRef('Sheaf.__sigmaOfSetIsSet'),
            cat1Hom(C, fstG(u), fstG(v)),
            lamG('f', cat1Hom(C, fstG(u), fstG(v)), (f) =>
              strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
            ),
            appG(hSetC, fstG(u), fstG(v)),
            lamG('f', cat1Hom(C, fstG(u), fstG(v)), (f) =>
              appG(
                globalRef('Sheaf.__isPropIsSet'),
                strH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
                strIsPropH(S, fstG(u), fstG(v), sndG(u), sndG(v), f),
              ),
            ),
          ),
        ),
      );
    }),
  ),
);

/**
 * Unpack/Pack Equivalence (`SIP.__strIsoUnpackEquiv`):
 *   `Σ (e : Iso1(C, x, y)), H x y α β (fst e) × H y x β α (fst(snd e))`
 *     `≃ Iso1(StructuredCat1(C, S), (x, α), (y, β))`!
 */
function strIsoMidTy(C: Term, S: Term, u: Term, v: Term): Term {
  const x = fstG(u);
  const a = sndG(u);
  const y = fstG(v);
  const b = sndG(v);
  return sigmaG('e', iso1G(C, x, y), (e) =>
    prodG(strH(S, x, y, a, b, fstG(e)), strH(S, y, x, b, a, fstG(sndG(e)))),
  );
}

const strIsoPackEquivTy: Term = piG('C', cat1LargeG, (C) =>
  piG('_hSetC', isSetCat1G(C), () =>
    piG('S', structureData1Ty(C), (S) => {
      const Str = structuredCat1(C, S);
      const ObjS = strObjInline(C, S);
      return piG('u', ObjS, (u) =>
        piG('v', ObjS, (v) => inverseDataG(strIsoMidTy(C, S, u, v), iso1G(Str, u, v))),
      );
    }),
  ),
);

const strIsoPackEquivDefFn: Term = lamG('C', cat1LargeG, (C) =>
  lamG('hSetC', isSetCat1G(C), (hSetC) =>
    lamG('S', structureData1Ty(C), (S) => {
      const Str = structuredCat1(C, S);
      const hSetStr = appG(globalRef('SIP.structured_cat1_is_set'), C, S, hSetC);
      const ObjS = strObjInline(C, S);
      return lamG('u', ObjS, (u) =>
        lamG('v', ObjS, (v) => {
          const x = fstG(u);
          const a = sndG(u);
          const y = fstG(v);
          const b = sndG(v);
          const Mid = strIsoMidTy(C, S, u, v);
          const IsoS = iso1G(Str, u, v);
          const HomUV = strHomInline(C, S, u, v);
          const HomVU = strHomInline(C, S, v, u);
          const HomUU = strHomInline(C, S, u, u);
          const HomVV = strHomInline(C, S, v, v);

          const packFn = lamG('m', Mid, (m) => {
            const e = fstG(m);
            const f = fstG(e);
            const g = fstG(sndG(e));
            const lC = fstG(sndG(sndG(e)));
            const rC = sndG(sndG(sndG(e)));
            const hf = fstG(sndG(m));
            const hg = sndG(sndG(m));
            const toS = pairG('f', cat1Hom(C, x, y), (f0) => strH(S, x, y, a, b, f0), f, hf);
            const invS = pairG('g', cat1Hom(C, y, x), (g0) => strH(S, y, x, b, a, g0), g, hg);
            const lS = sigmaSubtypeEq(
              'k',
              cat1Hom(C, x, x),
              (k) => strH(S, x, x, a, a, k),
              (k) => strIsPropH(S, x, x, a, a, k),
              cat1Comp(Str, u, v, u, invS, toS),
              cat1Id(Str, u),
              lC,
            );
            const rS = sigmaSubtypeEq(
              'k',
              cat1Hom(C, y, y),
              (k) => strH(S, y, y, b, b, k),
              (k) => strIsPropH(S, y, y, b, b, k),
              cat1Comp(Str, v, u, v, toS, invS),
              cat1Id(Str, v),
              rC,
            );
            return pairG(
              'to',
              HomUV,
              (t0) => iso1InvWitnessTy(Str, u, v, t0),
              toS,
              pairG(
                'inv',
                HomVU,
                (i0) =>
                  prodG(
                    eqG(HomUU, cat1Comp(Str, u, v, u, i0, toS), cat1Id(Str, u)),
                    eqG(HomVV, cat1Comp(Str, v, u, v, toS, i0), cat1Id(Str, v)),
                  ),
                invS,
                pairNonDepG(
                  eqG(HomUU, cat1Comp(Str, u, v, u, invS, toS), cat1Id(Str, u)),
                  eqG(HomVV, cat1Comp(Str, v, u, v, toS, invS), cat1Id(Str, v)),
                  lS,
                  rS,
                ),
              ),
            );
          });

          const unpackFn = lamG('es', IsoS, (es) => {
            const toS = fstG(es);
            const invS = fstG(sndG(es));
            const lS = fstG(sndG(sndG(es)));
            const rS = sndG(sndG(sndG(es)));
            const f = fstG(toS);
            const hf = sndG(toS);
            const g = fstG(invS);
            const hg = sndG(invS);
            const lC = eqAp(HomUU, cat1Hom(C, x, x), lamG('k', HomUU, (k) => fstG(k)), cat1Comp(Str, u, v, u, invS, toS), cat1Id(Str, u), lS);
            const rC = eqAp(HomVV, cat1Hom(C, y, y), lamG('k', HomVV, (k) => fstG(k)), cat1Comp(Str, v, u, v, toS, invS), cat1Id(Str, v), rS);
            const eBase = pairG(
              'to',
              cat1Hom(C, x, y),
              (t0) => iso1InvWitnessTy(C, x, y, t0),
              f,
              pairG(
                'inv',
                cat1Hom(C, y, x),
                (i0) =>
                  prodG(
                    eqG(cat1Hom(C, x, x), cat1Comp(C, x, y, x, i0, f), cat1Id(C, x)),
                    eqG(cat1Hom(C, y, y), cat1Comp(C, y, x, y, f, i0), cat1Id(C, y)),
                  ),
                g,
                pairNonDepG(
                  eqG(cat1Hom(C, x, x), cat1Comp(C, x, y, x, g, f), cat1Id(C, x)),
                  eqG(cat1Hom(C, y, y), cat1Comp(C, y, x, y, f, g), cat1Id(C, y)),
                  lC,
                  rC,
                ),
              ),
            );
            return pairG(
              'e',
              iso1G(C, x, y),
              (e0) => prodG(strH(S, x, y, a, b, fstG(e0)), strH(S, y, x, b, a, fstG(sndG(e0)))),
              eBase,
              pairNonDepG(strH(S, x, y, a, b, f), strH(S, y, x, b, a, g), hf, hg),
            );
          });

          const leftInv = lamG('m', Mid, (m) => {
            const up = appG(unpackFn, appG(packFn, m));
            const eEq = appG(
              globalRef('SIP.__iso1EqByTo'),
              C,
              hSetC,
              x,
              y,
              fstG(up),
              fstG(m),
              refl(cat1Hom(C, x, y), fstG(fstG(m))),
            );
            return sigmaSubtypeEq(
              'e',
              iso1G(C, x, y),
              (e0) => prodG(strH(S, x, y, a, b, fstG(e0)), strH(S, y, x, b, a, fstG(sndG(e0)))),
              (e0) =>
                prodOfPropIsProp(
                  strH(S, x, y, a, b, fstG(e0)),
                  strH(S, y, x, b, a, fstG(sndG(e0))),
                  strIsPropH(S, x, y, a, b, fstG(e0)),
                  strIsPropH(S, y, x, b, a, fstG(sndG(e0))),
                ),
              up,
              m,
              eEq,
            );
          });

          const rightInv = lamG('es', IsoS, (es) =>
            appG(
              globalRef('SIP.__iso1EqByTo'),
              Str,
              hSetStr,
              u,
              v,
              appG(packFn, appG(unpackFn, es)),
              es,
              refl(HomUV, fstG(es)),
            ),
          );

          return mkInverseData(Mid, IsoS, packFn, unpackFn, leftInv, rightInv);
        }),
      );
    }),
  ),
);

/**
 * **Theorem 15.3 — Structure Identity Principle (`sipUnivalentCat1Proof`, `0` axioms!)**:
 * If `C` is a univalent 1-category (`IsUnivalentCat1(C)`, `IsSetCat1(C)`) and `S = (P, H)`
 * is a Standard Notion of Structure (`IsStandardStructure1(C, S)`), then the total category
 * of structured objects **`StructuredCat1(C, S)` is univalent (`IsUnivalentCat1`)**!
 */
export const sipUnivalentCat1Ty: Term = piG('C', cat1LargeG, (C) =>
  piG('_hSetC', isSetCat1G(C), () =>
    piG('_univC', isUnivalentCat1G(C), () =>
      piG('S', structureData1Ty(C), (S) =>
        arrG(isStandardStructure1G(C, S), isUnivalentCat1G(structuredCat1(C, S))),
      ),
    ),
  ),
);

const sipTotalEquivTy: Term = piG('C', cat1LargeG, (C) =>
  piG('_hSetC', isSetCat1G(C), () =>
    piG('_univC', isUnivalentCat1G(C), () =>
      piG('S', structureData1Ty(C), (S) =>
        piG('_stdS', isStandardStructure1G(C, S), () => {
          const Str = structuredCat1(C, S);
          const ObjS = cat1Obj(Str);
          return piG('u', ObjS, (u) =>
            piG('v', ObjS, (v) => inverseDataG(eqG(ObjS, u, v), iso1G(Str, u, v))),
          );
        }),
      ),
    ),
  ),
);

const sipTotalEquivDefFn: Term = lamG('C', cat1LargeG, (C) =>
  lamG('hSetC', isSetCat1G(C), (hSetC) =>
    lamG('univC', isUnivalentCat1G(C), (univC) =>
      lamG('S', structureData1Ty(C), (S) =>
        lamG('stdS', isStandardStructure1G(C, S), (stdS) => {
          const Str = structuredCat1(C, S);
          const ObjC = cat1Obj(C);
          const ObjS = cat1Obj(Str);
          return lamG('u', ObjS, (u) =>
            lamG('v', ObjS, (v) => {
              const x = fstG(u);
              const a = sndG(u);
              const y = fstG(v);
              const b = sndG(v);
              const eqUV = eqG(ObjS, u, v);
              const eqXY = eqG(ObjC, x, y);
              const PFn = lamG('x0', ObjC, (x0) => strP(S, x0));

              const T1 = sigmaG('p', eqXY, (p) =>
                eqG(strP(S, y), trFam(ObjC, PFn, x, a, y, p), b),
              );
              const e1 = appG(globalRef('SIP.__sigmaEqEquiv'), ObjC, PFn, u, v);

              const fibOverIso = (e0: Term): Term =>
                prodG(strH(S, x, y, a, b, fstG(e0)), strH(S, y, x, b, a, fstG(sndG(e0))));
              const fibOverPath = (p: Term): Term => fibOverIso(idToIso1(C, x, y, p));
              const T2 = sigmaG('p', eqXY, (p) => fibOverPath(p));

              const eFib = lamG('p', eqXY, (p) =>
                appG(
                  eqJ(
                    ObjC,
                    x,
                    ['y0', 'p0'],
                    (y0, p0) =>
                      piG('b0', strP(S, y0), (b0) =>
                        inverseDataG(
                          eqG(strP(S, y0), trFam(ObjC, PFn, x, a, y0, p0), b0),
                          prodG(
                            strH(S, x, y0, a, b0, fstG(idToIso1(C, x, y0, p0))),
                            strH(S, y0, x, b0, a, fstG(sndG(idToIso1(C, x, y0, p0)))),
                          ),
                        ),
                      ),
                    lamG('b0', strP(S, x), (b0) =>
                      pairG(
                        'to',
                        arrG(eqG(strP(S, x), a, b0), fiberIso1G(C, S, x, a, b0)),
                        (f0) => quasiInverseG(eqG(strP(S, x), a, b0), fiberIso1G(C, S, x, a, b0), f0),
                        lamG('q', eqG(strP(S, x), a, b0), (q) => idToFiberIso1(C, S, x, a, b0, q)),
                        appG(stdS, x, a, b0),
                      ),
                    ),
                    y,
                    p,
                  ),
                  b,
                ),
              );
              const e2 = appG(
                globalRef('SIP.__sigmaFibEquiv'),
                eqXY,
                lamG('p', eqXY, (p) => eqG(strP(S, y), trFam(ObjC, PFn, x, a, y, p), b)),
                lamG('p', eqXY, (p) => fibOverPath(p)),
                eFib,
              );

              const T3 = strIsoMidTy(C, S, u, v);
              const baseEquiv = pairG(
                'to',
                arrG(eqXY, iso1G(C, x, y)),
                (f0) => quasiInverseG(eqXY, iso1G(C, x, y), f0),
                lamG('p', eqXY, (p) => idToIso1(C, x, y, p)),
                appG(univC, x, y),
              );
              const e3 = appG(
                globalRef('SIP.__sigmaSubtypeBaseEquiv'),
                eqXY,
                iso1G(C, x, y),
                lamG('e0', iso1G(C, x, y), (e0) => fibOverIso(e0)),
                lamG('e0', iso1G(C, x, y), (e0) =>
                  prodOfPropIsProp(
                    strH(S, x, y, a, b, fstG(e0)),
                    strH(S, y, x, b, a, fstG(sndG(e0))),
                    strIsPropH(S, x, y, a, b, fstG(e0)),
                    strIsPropH(S, y, x, b, a, fstG(sndG(e0))),
                  ),
                ),
                baseEquiv,
              );

              const T4 = iso1G(Str, u, v);
              const e4 = appG(globalRef('SIP.__strIsoPackEquiv'), C, hSetC, S, u, v);

              const e12 = sharedCompEquiv(eqUV, T1, T2, e1, e2);
              const e13 = sharedCompEquiv(eqUV, T2, T3, e12, e3);
              return sharedCompEquiv(eqUV, T3, T4, e13, e4);
            }),
          );
        }),
      ),
    ),
  ),
);

export const sipUnivalentCat1Proof: Term = lamG('C', cat1LargeG, (C) =>
  lamG('hSetC', isSetCat1G(C), (hSetC) =>
    lamG('univC', isUnivalentCat1G(C), (univC) =>
      lamG('S', structureData1Ty(C), (S) =>
        lamG('stdS', isStandardStructure1G(C, S), (stdS) => {
          const Str = structuredCat1(C, S);
          const hSetStr = appG(globalRef('SIP.structured_cat1_is_set'), C, S, hSetC);
          const ObjS = cat1Obj(Str);
          const totAt = (u0: Term, v0: Term): Term =>
            appG(globalRef('SIP.__sipTotalEquiv'), C, hSetC, univC, S, stdS, u0, v0);
          return lamG('u', ObjS, (u) =>
            lamG('v', ObjS, (v) => {
              const eqUV = eqG(ObjS, u, v);
              const T4 = iso1G(Str, u, v);
              const eTot = totAt(u, v);
              const compFwd = fstG(eTot);
              const targetFwd = lamG('q', eqUV, (q) => idToIso1(Str, u, v, q));
              const htpy = lamG('q', eqUV, (q) =>
                eqJ(
                  ObjS,
                  u,
                  ['v0', 'q0'],
                  (v0, q0) =>
                    eqG(
                      iso1G(Str, u, v0),
                      appG(fstG(totAt(u, v0)), q0),
                      idToIso1(Str, u, v0, q0),
                    ),
                  appG(
                    globalRef('SIP.__iso1EqByTo'),
                    Str,
                    hSetStr,
                    u,
                    u,
                    appG(fstG(totAt(u, u)), refl(ObjS, u)),
                    idIso1(Str, u),
                    refl(cat1Hom(Str, u, u), cat1Id(Str, u)),
                  ),
                  v,
                  q,
                ),
              );
              return transferIsEquivAlongHomotopy(eqUV, T4, compFwd, targetFwd, htpy, sndG(eTot));
            }),
          );
        }),
      ),
    ),
  ),
);

// ============================================================================
// 3. Concrete `CommRing1` SIP (`commRingIsStandardStructureProof`,
//    `commRingIsoEquivEqProof`, & `commRingSipTransportUnitProof`)
// ============================================================================

/** `Set0 := Σ (A : Grpd 0), IsSetGrpd(A)` and `SetCat1 : Cat1`. */
export const set0G: Term = sigmaG('A', grpdU(0), (A) => isSetGrpdG(A));

export const setCat1Def: Term = mkCat1Large(
  set0G,
  lamG('X', set0G, (X) => lamG('Y', set0G, (Y) => arrG(fstG(X), fstG(Y)))),
  lamG('X', set0G, (X) => lamG('a', fstG(X), (a) => a)),
  lamG('X', set0G, (X) =>
    lamG('Y', set0G, (Y) =>
      lamG('Z', set0G, (Z) =>
        lamG('g', arrG(fstG(Y), fstG(Z)), (g) =>
          lamG('f', arrG(fstG(X), fstG(Y)), (f) => lamG('a', fstG(X), (a) => appG(g, appG(f, a)))),
        ),
      ),
    ),
  ),
  lamG('X', set0G, (X) =>
    lamG('Y', set0G, (Y) => lamG('f', arrG(fstG(X), fstG(Y)), (f) => refl(arrG(fstG(X), fstG(Y)), f))),
  ),
  lamG('X', set0G, (X) =>
    lamG('Y', set0G, (Y) => lamG('f', arrG(fstG(X), fstG(Y)), (f) => refl(arrG(fstG(X), fstG(Y)), f))),
  ),
  lamG('W', set0G, (W) =>
    lamG('X', set0G, (X) =>
      lamG('Y', set0G, (Y) =>
        lamG('Z', set0G, (Z) =>
          lamG('h', arrG(fstG(Y), fstG(Z)), (h) =>
            lamG('g', arrG(fstG(X), fstG(Y)), (g) =>
              lamG('f', arrG(fstG(W), fstG(X)), (f) =>
                refl(arrG(fstG(W), fstG(Z)), lamG('w', fstG(W), (w) => appG(h, appG(g, appG(f, w))))),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

export const setCat1IsSetCatTy: Term = isSetCat1G(globalRef('SIP.SetCat1'));

export const setCat1IsSetCatProof: Term = lamG('X', set0G, (X) =>
  lamG('Y', set0G, (Y) =>
    appG(
      globalRef('Sheaf.__piOfSetIsSet'),
      fstG(X),
      lamG('_x', fstG(X), () => fstG(Y)),
      lamG('_x', fstG(X), () => sndG(Y)),
    ),
  ),
);

/** `commRingLawsIsPropProof`: inside any `hSet` carrier `C`, `commRingLawsTy(C, ops)` is `IsPropGrpd`! */
export const commRingLawsIsPropTy: Term = piG('C', grpdU(0), (C) =>
  piG('_hSetC', isSetGrpdG(C), () =>
    piG('ops', commRingOpsTy(C), (ops) => isPropGrpdG(commRingLawsTy(C, ops))),
  ),
);

export const commRingLawsIsPropProof: Term = lamG('C', grpdU(0), (C) =>
  lamG('hSetC', isSetGrpdG(C), (hSetC) =>
    lamG('ops', commRingOpsTy(C), (ops) => {
      const z0 = ringZeroOp(ops);
      const u1 = ringOneOp(ops);
      const add = (a: Term, b: Term): Term => appG(ringAddOp(ops), a, b);
      const mul = (a: Term, b: Term): Term => appG(ringMulOp(ops), a, b);
      const neg = (a: Term): Term => appG(ringNegOp(ops), a);
      const eqProp = (l: Term, r: Term): Term => eqInSetIsProp(C, hSetC, l, r);
      const t1 = piG('x', C, (x) => piG('y', C, (y) => piG('z', C, (z) => eqG(C, mul(mul(x, y), z), mul(x, mul(y, z))))));
      const p1 = piOfPropIsProp('x', C, (x) => piG('y', C, (y) => piG('z', C, (z) => eqG(C, mul(mul(x, y), z), mul(x, mul(y, z))))), (x) =>
        piOfPropIsProp('y', C, (y) => piG('z', C, (z) => eqG(C, mul(mul(x, y), z), mul(x, mul(y, z)))), (y) =>
          piOfPropIsProp('z', C, (z) => eqG(C, mul(mul(x, y), z), mul(x, mul(y, z))), (z) => eqProp(mul(mul(x, y), z), mul(x, mul(y, z)))),
        ),
      );
      const t2 = piG('x', C, (x) => piG('y', C, (y) => eqG(C, mul(x, y), mul(y, x))));
      const p2 = piOfPropIsProp('x', C, (x) => piG('y', C, (y) => eqG(C, mul(x, y), mul(y, x))), (x) =>
        piOfPropIsProp('y', C, (y) => eqG(C, mul(x, y), mul(y, x)), (y) => eqProp(mul(x, y), mul(y, x))),
      );
      const t3 = piG('x', C, (x) => eqG(C, mul(u1, x), x));
      const p3 = piOfPropIsProp('x', C, (x) => eqG(C, mul(u1, x), x), (x) => eqProp(mul(u1, x), x));
      const t4 = piG('x', C, (x) => piG('y', C, (y) => piG('z', C, (z) => eqG(C, add(add(x, y), z), add(x, add(y, z))))));
      const p4 = piOfPropIsProp('x', C, (x) => piG('y', C, (y) => piG('z', C, (z) => eqG(C, add(add(x, y), z), add(x, add(y, z))))), (x) =>
        piOfPropIsProp('y', C, (y) => piG('z', C, (z) => eqG(C, add(add(x, y), z), add(x, add(y, z)))), (y) =>
          piOfPropIsProp('z', C, (z) => eqG(C, add(add(x, y), z), add(x, add(y, z))), (z) => eqProp(add(add(x, y), z), add(x, add(y, z)))),
        ),
      );
      const t5 = piG('x', C, (x) => eqG(C, add(z0, x), x));
      const p5 = piOfPropIsProp('x', C, (x) => eqG(C, add(z0, x), x), (x) => eqProp(add(z0, x), x));
      const t6 = piG('x', C, (x) => eqG(C, add(neg(x), x), z0));
      const p6 = piOfPropIsProp('x', C, (x) => eqG(C, add(neg(x), x), z0), (x) => eqProp(add(neg(x), x), z0));
      const t7 = piG('x', C, (x) => piG('y', C, (y) => piG('z', C, (z) => eqG(C, mul(x, add(y, z)), add(mul(x, y), mul(x, z))))));
      const p7 = piOfPropIsProp('x', C, (x) => piG('y', C, (y) => piG('z', C, (z) => eqG(C, mul(x, add(y, z)), add(mul(x, y), mul(x, z))))), (x) =>
        piOfPropIsProp('y', C, (y) => piG('z', C, (z) => eqG(C, mul(x, add(y, z)), add(mul(x, y), mul(x, z)))), (y) =>
          piOfPropIsProp('z', C, (z) => eqG(C, mul(x, add(y, z)), add(mul(x, y), mul(x, z))), (z) => eqProp(mul(x, add(y, z)), add(mul(x, y), mul(x, z)))),
        ),
      );
      const r67 = sharedProdOfPropIsProp(t6, t7, p6, p7);
      const r57 = sharedProdOfPropIsProp(t5, prodG(t6, t7), p5, r67);
      const r47 = sharedProdOfPropIsProp(t4, prodG(t5, prodG(t6, t7)), p4, r57);
      const r37 = sharedProdOfPropIsProp(t3, prodG(t4, prodG(t5, prodG(t6, t7))), p3, r47);
      const r27 = sharedProdOfPropIsProp(t2, prodG(t3, prodG(t4, prodG(t5, prodG(t6, t7)))), p2, r37);
      return sharedProdOfPropIsProp(t1, prodG(t2, prodG(t3, prodG(t4, prodG(t5, prodG(t6, t7))))), p1, r27);
    }),
  ),
);

/** `commRingOpsIsSetProof`: if `C` is `IsSetGrpd(C)`, then `commRingOpsTy(C)` is `IsSetGrpd`! */
export const commRingOpsIsSetTy: Term = piG('C', grpdU(0), (C) =>
  arrG(isSetGrpdG(C), isSetGrpdG(commRingOpsTy(C))),
);

export const commRingOpsIsSetProof: Term = lamG('C', grpdU(0), (C) =>
  lamG('hSetC', isSetGrpdG(C), (hSetC) => {
    const unTy = arrG(C, C);
    const binTy = arrG(C, unTy);
    const hUn = appG(
      globalRef('Sheaf.__piOfSetIsSet'),
      C,
      lamG('_x', C, () => C),
      lamG('_x', C, () => hSetC),
    );
    const hBin = appG(
      globalRef('Sheaf.__piOfSetIsSet'),
      C,
      lamG('_x', C, () => unTy),
      lamG('_x', C, () => hUn),
    );
    const hProd = (A: Term, B: Term, hA: Term, hB: Term): Term =>
      appG(globalRef('Sheaf.__prodOfSetIsSet'), A, B, hA, hB);
    const h45 = hProd(binTy, unTy, hBin, hUn);
    const h35 = hProd(binTy, prodG(binTy, unTy), hBin, h45);
    const h25 = hProd(C, prodG(binTy, prodG(binTy, unTy)), hSetC, h35);
    return hProd(C, prodG(C, prodG(binTy, prodG(binTy, unTy))), hSetC, h25);
  }),
);

/**
 * Derived Additive Group Laws in any `(C, ops, laws)` (`0` axioms — no `addComm` needed!):
 * From `addAssoc`, `addZeroL`, `addNegL`, every ring hom `(φ(1)=1, φ(x*y)=φx*φy, φ(x+y)=φx+φy)`
 * automatically satisfies `φ(0_R) = 0_S` and `φ(-x) = -φ(x)`!
 */
function ringHomLawOnOps(C1: Term, C2: Term, ops1: Term, ops2: Term, phi: Term): Term {
  return prodG(
    eqG(C2, appG(phi, ringOneOp(ops1)), ringOneOp(ops2)),
    prodG(
      piG('x', C1, (x) =>
        piG('y', C1, (y) =>
          eqG(
            C2,
            appG(phi, appG(ringMulOp(ops1), x, y)),
            appG(ringMulOp(ops2), appG(phi, x), appG(phi, y)),
          ),
        ),
      ),
      piG('x', C1, (x) =>
        piG('y', C1, (y) =>
          eqG(
            C2,
            appG(phi, appG(ringAddOp(ops1), x, y)),
            appG(ringAddOp(ops2), appG(phi, x), appG(phi, y)),
          ),
        ),
      ),
    ),
  );
}

const ringHomPreservesZeroAndNegTy: Term = piG('C1', grpdU(0), (C1) =>
  piG('C2', grpdU(0), (C2) =>
    piG('ops1', commRingOpsTy(C1), (ops1) =>
      piG('ops2', commRingOpsTy(C2), (ops2) =>
        piG('_laws1', commRingLawsTy(C1, ops1), () =>
          piG('_laws2', commRingLawsTy(C2, ops2), () =>
            piG('phi', arrG(C1, C2), (phi) =>
              arrG(
                ringHomLawOnOps(C1, C2, ops1, ops2, phi),
                prodG(
                  eqG(C2, appG(phi, ringZeroOp(ops1)), ringZeroOp(ops2)),
                  piG('x', C1, (x) =>
                    eqG(C2, appG(phi, appG(ringNegOp(ops1), x)), appG(ringNegOp(ops2), appG(phi, x))),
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

const ringHomPreservesZeroAndNegProof: Term = lamG('C1', grpdU(0), (C1) =>
  lamG('C2', grpdU(0), (C2) =>
    lamG('ops1', commRingOpsTy(C1), (ops1) =>
      lamG('ops2', commRingOpsTy(C2), (ops2) =>
        lamG('laws1', commRingLawsTy(C1, ops1), (laws1) =>
          lamG('laws2', commRingLawsTy(C2, ops2), (laws2) =>
            lamG('phi', arrG(C1, C2), (phi) =>
              lamG('homLaw', ringHomLawOnOps(C1, C2, ops1, ops2, phi), (homLaw) => {
                const z1 = ringZeroOp(ops1);
                const add1 = (a: Term, b: Term): Term => appG(ringAddOp(ops1), a, b);
                const neg1 = (a: Term): Term => appG(ringNegOp(ops1), a);
                const zeroL1 = projAt(laws1, 4, 7);
                const negL1 = projAt(laws1, 5, 7);

                const z2 = ringZeroOp(ops2);
                const add2 = (a: Term, b: Term): Term => appG(ringAddOp(ops2), a, b);
                const neg2 = (a: Term): Term => appG(ringNegOp(ops2), a);
                const assoc2 = projAt(laws2, 3, 7);
                const zeroL2 = projAt(laws2, 4, 7);
                const negL2 = projAt(laws2, 5, 7);

                const phiAdd = sndG(sndG(homLaw));

                // Helper in `(C2, ops2)`: right inverse `addNegR(a) : a + (-a) = 0`
                const addNegR2 = (a: Term): Term => {
                  const y = neg2(a);
                  const z = neg2(y);
                  // `a + y = 0 + (a + y) = (z + y) + (a + y) = z + (y + (a + y)) = z + ((y + a) + y) = z + (0 + y) = z + y = 0`
                  const p1 = eqSym(C2, add2(z2, add2(a, y)), add2(a, y), appG(zeroL2, add2(a, y)));
                  const p2 = eqAp(C2, C2, lamG('u', C2, (u) => add2(u, add2(a, y))), z2, add2(z, y), eqSym(C2, add2(z, y), z2, appG(negL2, y)));
                  const p3 = appG(assoc2, z, y, add2(a, y));
                  const p4 = eqAp(C2, C2, lamG('u', C2, (u) => add2(z, u)), add2(y, add2(a, y)), add2(add2(y, a), y), eqSym(C2, add2(add2(y, a), y), add2(y, add2(a, y)), appG(assoc2, y, a, y)));
                  const p5 = eqAp(C2, C2, lamG('u', C2, (u) => add2(z, add2(u, y))), add2(y, a), z2, appG(negL2, a));
                  const p6 = eqAp(C2, C2, lamG('u', C2, (u) => add2(z, u)), add2(z2, y), y, appG(zeroL2, y));
                  const p7 = appG(negL2, y);
                  const c12 = eqTrans(C2, add2(a, y), add2(z2, add2(a, y)), add2(add2(z, y), add2(a, y)), p2, p1);
                  const c13 = eqTrans(C2, add2(a, y), add2(add2(z, y), add2(a, y)), add2(z, add2(y, add2(a, y))), p3, c12);
                  const c14 = eqTrans(C2, add2(a, y), add2(z, add2(y, add2(a, y))), add2(z, add2(add2(y, a), y)), p4, c13);
                  const c15 = eqTrans(C2, add2(a, y), add2(z, add2(add2(y, a), y)), add2(z, add2(z2, y)), p5, c14);
                  const c16 = eqTrans(C2, add2(a, y), add2(z, add2(z2, y)), add2(z, y), p6, c15);
                  return eqTrans(C2, add2(a, y), add2(z, y), z2, p7, c16);
                };

                // Helper in `(C2, ops2)`: `addZeroR(a) : a + 0 = a`
                const addZeroR2 = (a: Term): Term => {
                  const s1 = eqAp(C2, C2, lamG('u', C2, (u) => add2(a, u)), z2, add2(neg2(a), a), eqSym(C2, add2(neg2(a), a), z2, appG(negL2, a)));
                  const s2 = eqSym(C2, add2(add2(a, neg2(a)), a), add2(a, add2(neg2(a), a)), appG(assoc2, a, neg2(a), a));
                  const s3 = eqAp(C2, C2, lamG('u', C2, (u) => add2(u, a)), add2(a, neg2(a)), z2, addNegR2(a));
                  const s4 = appG(zeroL2, a);
                  const c12 = eqTrans(C2, add2(a, z2), add2(a, add2(neg2(a), a)), add2(add2(a, neg2(a)), a), s2, s1);
                  const c13 = eqTrans(C2, add2(a, z2), add2(add2(a, neg2(a)), a), add2(z2, a), s3, c12);
                  return eqTrans(C2, add2(a, z2), add2(z2, a), a, s4, c13);
                };

                // Helper: from `u + a = 0_2`, deduce `u = -a`:
                // `u = u + 0 = u + (a + (-a)) = (u + a) + (-a) = 0 + (-a) = -a`
                const uniqueLeftInv = (u: Term, a: Term, eqSumZero: Term): Term => {
                  const s1 = eqSym(C2, add2(u, z2), u, addZeroR2(u));
                  const s2 = eqAp(C2, C2, lamG('w', C2, (w) => add2(u, w)), z2, add2(a, neg2(a)), eqSym(C2, add2(a, neg2(a)), z2, addNegR2(a)));
                  const s3 = eqSym(C2, add2(add2(u, a), neg2(a)), add2(u, add2(a, neg2(a))), appG(assoc2, u, a, neg2(a)));
                  const s4 = eqAp(C2, C2, lamG('w', C2, (w) => add2(w, neg2(a))), add2(u, a), z2, eqSumZero);
                  const s5 = appG(zeroL2, neg2(a));
                  const c12 = eqTrans(C2, u, add2(u, z2), add2(u, add2(a, neg2(a))), s2, s1);
                  const c13 = eqTrans(C2, u, add2(u, add2(a, neg2(a))), add2(add2(u, a), neg2(a)), s3, c12);
                  const c14 = eqTrans(C2, u, add2(add2(u, a), neg2(a)), add2(z2, neg2(a)), s4, c13);
                  return eqTrans(C2, u, add2(z2, neg2(a)), neg2(a), s5, c14);
                };

                // 1. `φ(0) = 0`: `(-φ(0) + φ(0)) = 0`, and `φ(0) = 0 + φ(0) = (-φ(0) + φ(0)) + φ(0) = -φ(0) + (φ(0) + φ(0)) = -φ(0) + φ(0 + 0) = -φ(0) + φ(0) = 0`
                const pz = appG(phi, z1);
                const zStep1 = eqSym(C2, add2(z2, pz), pz, appG(zeroL2, pz));
                const zStep2 = eqAp(C2, C2, lamG('w', C2, (w) => add2(w, pz)), z2, add2(neg2(pz), pz), eqSym(C2, add2(neg2(pz), pz), z2, appG(negL2, pz)));
                const zStep3 = appG(assoc2, neg2(pz), pz, pz);
                const zStep4 = eqAp(
                  C2,
                  C2,
                  lamG('w', C2, (w) => add2(neg2(pz), w)),
                  add2(pz, pz),
                  pz,
                  eqTrans(
                    C2,
                    add2(pz, pz),
                    appG(phi, add1(z1, z1)),
                    pz,
                    eqAp(C1, C2, phi, add1(z1, z1), z1, appG(zeroL1, z1)),
                    eqSym(C2, appG(phi, add1(z1, z1)), add2(pz, pz), appG(phiAdd, z1, z1)),
                  ),
                );
                const zStep5 = appG(negL2, pz);
                const zc12 = eqTrans(C2, pz, add2(z2, pz), add2(add2(neg2(pz), pz), pz), zStep2, zStep1);
                const zc13 = eqTrans(C2, pz, add2(add2(neg2(pz), pz), pz), add2(neg2(pz), add2(pz, pz)), zStep3, zc12);
                const zc14 = eqTrans(C2, pz, add2(neg2(pz), add2(pz, pz)), add2(neg2(pz), pz), zStep4, zc13);
                const phiZeroEq = eqTrans(C2, pz, add2(neg2(pz), pz), z2, zStep5, zc14);

                // 2. `φ(-x) = -φ(x)`: since `φ(-x) + φ(x) = φ((-x) + x) = φ(0_1) = 0_2`
                const phiNegEq = lamG('x', C1, (x) => {
                  const sumEqPhi = eqSym(
                    C2,
                    appG(phi, add1(neg1(x), x)),
                    add2(appG(phi, neg1(x)), appG(phi, x)),
                    appG(phiAdd, neg1(x), x),
                  );
                  const phiCancel = eqAp(C1, C2, phi, add1(neg1(x), x), z1, appG(negL1, x));
                  const sumEqZero = eqTrans(
                    C2,
                    add2(appG(phi, neg1(x)), appG(phi, x)),
                    appG(phi, add1(neg1(x), x)),
                    z2,
                    eqTrans(C2, appG(phi, add1(neg1(x), x)), pz, z2, phiZeroEq, phiCancel),
                    sumEqPhi,
                  );
                  return uniqueLeftInv(appG(phi, neg1(x)), appG(phi, x), sumEqZero);
                });

                return pairNonDepG(
                  eqG(C2, pz, z2),
                  piG('x', C1, (x) => eqG(C2, appG(phi, neg1(x)), neg2(appG(phi, x)))),
                  phiZeroEq,
                  phiNegEq,
                );
              }),
            ),
          ),
        ),
      ),
    ),
  ),
);

/**
 * `CommRingStructure : StructureData1(SetCat1)` (`Ch. 15.2` instantiation):
 *   - `P(A, _hSetA) := Σ (ops : commRingOpsTy(A)), commRingLawsTy(A, ops)`
 *   - `H(X, Y, R_X, R_Y, φ) := ringHomLawOnOps(fst X, fst Y, fst R_X, fst R_Y, φ)`
 */
export function commRingFiberTy(A: Term): Term {
  return sigmaG('ops', commRingOpsTy(A), (ops) => commRingLawsTy(A, ops));
}

const commRingHPropTy: Term = piG('X', set0G, (X) =>
  piG('Y', set0G, (Y) =>
    piG('rX', commRingFiberTy(fstG(X)), (rX) =>
      piG('rY', commRingFiberTy(fstG(Y)), (rY) =>
        piG('phi', arrG(fstG(X), fstG(Y)), (phi) =>
          isPropGrpdG(ringHomLawOnOps(fstG(X), fstG(Y), fstG(rX), fstG(rY), phi)),
        ),
      ),
    ),
  ),
);

const commRingHPropProof: Term = lamG('X', set0G, (X) =>
  lamG('Y', set0G, (Y) =>
    lamG('rX', commRingFiberTy(fstG(X)), (rX) =>
      lamG('rY', commRingFiberTy(fstG(Y)), (rY) =>
        lamG('phi', arrG(fstG(X), fstG(Y)), (phi) => {
          const CX = fstG(X);
          const CY = fstG(Y);
          const hSetY = sndG(Y);
          const opsX = fstG(rX);
          const opsY = fstG(rY);
          const tOne = eqG(CY, appG(phi, ringOneOp(opsX)), ringOneOp(opsY));
          const pOne = eqInSetIsProp(CY, hSetY, appG(phi, ringOneOp(opsX)), ringOneOp(opsY));
          const tMul = piG('x', CX, (x) =>
            piG('y', CX, (y) =>
              eqG(CY, appG(phi, appG(ringMulOp(opsX), x, y)), appG(ringMulOp(opsY), appG(phi, x), appG(phi, y))),
            ),
          );
          const pMul = piOfPropIsProp(
            'x',
            CX,
            (x) =>
              piG('y', CX, (y) =>
                eqG(CY, appG(phi, appG(ringMulOp(opsX), x, y)), appG(ringMulOp(opsY), appG(phi, x), appG(phi, y))),
              ),
            (x) =>
              piOfPropIsProp(
                'y',
                CX,
                (y) =>
                  eqG(CY, appG(phi, appG(ringMulOp(opsX), x, y)), appG(ringMulOp(opsY), appG(phi, x), appG(phi, y))),
                (y) =>
                  eqInSetIsProp(
                    CY,
                    hSetY,
                    appG(phi, appG(ringMulOp(opsX), x, y)),
                    appG(ringMulOp(opsY), appG(phi, x), appG(phi, y)),
                  ),
              ),
          );
          const tAdd = piG('x', CX, (x) =>
            piG('y', CX, (y) =>
              eqG(CY, appG(phi, appG(ringAddOp(opsX), x, y)), appG(ringAddOp(opsY), appG(phi, x), appG(phi, y))),
            ),
          );
          const pAdd = piOfPropIsProp(
            'x',
            CX,
            (x) =>
              piG('y', CX, (y) =>
                eqG(CY, appG(phi, appG(ringAddOp(opsX), x, y)), appG(ringAddOp(opsY), appG(phi, x), appG(phi, y))),
              ),
            (x) =>
              piOfPropIsProp(
                'y',
                CX,
                (y) =>
                  eqG(CY, appG(phi, appG(ringAddOp(opsX), x, y)), appG(ringAddOp(opsY), appG(phi, x), appG(phi, y))),
                (y) =>
                  eqInSetIsProp(
                    CY,
                    hSetY,
                    appG(phi, appG(ringAddOp(opsX), x, y)),
                    appG(ringAddOp(opsY), appG(phi, x), appG(phi, y)),
                  ),
              ),
          );
          return prodOfPropIsProp(tOne, prodG(tMul, tAdd), pOne, prodOfPropIsProp(tMul, tAdd, pMul, pAdd));
        }),
      ),
    ),
  ),
);

export const commRingStructureDef: Term = (() => {
  const SetC = globalRef('SIP.SetCat1');
  const P = lamG('X', set0G, (X) => commRingFiberTy(fstG(X)));
  const H = lamG('X', set0G, (X) =>
    lamG('Y', set0G, (Y) =>
      lamG('rX', commRingFiberTy(fstG(X)), (rX) =>
        lamG('rY', commRingFiberTy(fstG(Y)), (rY) =>
          lamG('phi', arrG(fstG(X), fstG(Y)), (phi) =>
            ringHomLawOnOps(fstG(X), fstG(Y), fstG(rX), fstG(rY), phi),
          ),
        ),
      ),
    ),
  );
  const hId = lamG('X', set0G, (X) =>
    lamG('rX', commRingFiberTy(fstG(X)), (rX) => {
      const CX = fstG(X);
      const ops = fstG(rX);
      const tOne = eqG(CX, ringOneOp(ops), ringOneOp(ops));
      const tMul = piG('x', CX, (x) =>
        piG('y', CX, (y) => eqG(CX, appG(ringMulOp(ops), x, y), appG(ringMulOp(ops), x, y))),
      );
      const tAdd = piG('x', CX, (x) =>
        piG('y', CX, (y) => eqG(CX, appG(ringAddOp(ops), x, y), appG(ringAddOp(ops), x, y))),
      );
      return pairNonDepG(
        tOne,
        prodG(tMul, tAdd),
        refl(CX, ringOneOp(ops)),
        pairNonDepG(
          tMul,
          tAdd,
          lamG('x', CX, (x) => lamG('y', CX, (y) => refl(CX, appG(ringMulOp(ops), x, y)))),
          lamG('x', CX, (x) => lamG('y', CX, (y) => refl(CX, appG(ringAddOp(ops), x, y)))),
        ),
      );
    }),
  );
  const hComp = lamG('X', set0G, (X) =>
    lamG('Y', set0G, (Y) =>
      lamG('Z', set0G, (Z) =>
        lamG('rX', commRingFiberTy(fstG(X)), (rX) =>
          lamG('rY', commRingFiberTy(fstG(Y)), (rY) =>
            lamG('rZ', commRingFiberTy(fstG(Z)), (rZ) =>
              lamG('psi', arrG(fstG(Y), fstG(Z)), (psi) =>
                lamG('phi', arrG(fstG(X), fstG(Y)), (phi) =>
                  lamG('hPsi', ringHomLawOnOps(fstG(Y), fstG(Z), fstG(rY), fstG(rZ), psi), (hPsi) =>
                    lamG('hPhi', ringHomLawOnOps(fstG(X), fstG(Y), fstG(rX), fstG(rY), phi), (hPhi) => {
                      const CX = fstG(X);
                      const CY = fstG(Y);
                      const CZ = fstG(Z);
                      const opsX = fstG(rX);
                      const opsY = fstG(rY);
                      const opsZ = fstG(rZ);
                      const oneEq = eqTrans(
                        CZ,
                        appG(psi, appG(phi, ringOneOp(opsX))),
                        appG(psi, ringOneOp(opsY)),
                        ringOneOp(opsZ),
                        fstG(hPsi),
                        eqAp(CY, CZ, psi, appG(phi, ringOneOp(opsX)), ringOneOp(opsY), fstG(hPhi)),
                      );
                      const mulEq = lamG('x', CX, (x) =>
                        lamG('y', CX, (y) =>
                          eqTrans(
                            CZ,
                            appG(psi, appG(phi, appG(ringMulOp(opsX), x, y))),
                            appG(psi, appG(ringMulOp(opsY), appG(phi, x), appG(phi, y))),
                            appG(ringMulOp(opsZ), appG(psi, appG(phi, x)), appG(psi, appG(phi, y))),
                            appG(fstG(sndG(hPsi)), appG(phi, x), appG(phi, y)),
                            eqAp(
                              CY,
                              CZ,
                              psi,
                              appG(phi, appG(ringMulOp(opsX), x, y)),
                              appG(ringMulOp(opsY), appG(phi, x), appG(phi, y)),
                              appG(fstG(sndG(hPhi)), x, y),
                            ),
                          ),
                        ),
                      );
                      const addEq = lamG('x', CX, (x) =>
                        lamG('y', CX, (y) =>
                          eqTrans(
                            CZ,
                            appG(psi, appG(phi, appG(ringAddOp(opsX), x, y))),
                            appG(psi, appG(ringAddOp(opsY), appG(phi, x), appG(phi, y))),
                            appG(ringAddOp(opsZ), appG(psi, appG(phi, x)), appG(psi, appG(phi, y))),
                            appG(sndG(sndG(hPsi)), appG(phi, x), appG(phi, y)),
                            eqAp(
                              CY,
                              CZ,
                              psi,
                              appG(phi, appG(ringAddOp(opsX), x, y)),
                              appG(ringAddOp(opsY), appG(phi, x), appG(phi, y)),
                              appG(sndG(sndG(hPhi)), x, y),
                            ),
                          ),
                        ),
                      );
                      const tOne = eqG(CZ, appG(psi, appG(phi, ringOneOp(opsX))), ringOneOp(opsZ));
                      const tMul = piG('x', CX, (x) =>
                        piG('y', CX, (y) =>
                          eqG(
                            CZ,
                            appG(psi, appG(phi, appG(ringMulOp(opsX), x, y))),
                            appG(ringMulOp(opsZ), appG(psi, appG(phi, x)), appG(psi, appG(phi, y))),
                          ),
                        ),
                      );
                      const tAdd = piG('x', CX, (x) =>
                        piG('y', CX, (y) =>
                          eqG(
                            CZ,
                            appG(psi, appG(phi, appG(ringAddOp(opsX), x, y))),
                            appG(ringAddOp(opsZ), appG(psi, appG(phi, x)), appG(psi, appG(phi, y))),
                          ),
                        ),
                      );
                      return pairNonDepG(tOne, prodG(tMul, tAdd), oneEq, pairNonDepG(tMul, tAdd, mulEq, addEq));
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
  const hFieldTy = (P0: Term): Term =>
    piG('X', cat1Obj(SetC), (X) =>
      piG('Y', cat1Obj(SetC), (Y) =>
        arrG(appG(P0, X), arrG(appG(P0, Y), arrG(cat1Hom(SetC, X, Y), grpdU(0)))),
      ),
    );
  const isPropTy = commRingHPropTy;
  const hIdTy = piG('X', set0G, (X) =>
    piG('rX', commRingFiberTy(fstG(X)), (rX) =>
      ringHomLawOnOps(fstG(X), fstG(X), fstG(rX), fstG(rX), lamG('a', fstG(X), (a) => a)),
    ),
  );
  const hCompTy = piG('X', set0G, (X) =>
    piG('Y', set0G, (Y) =>
      piG('Z', set0G, (Z) =>
        piG('rX', commRingFiberTy(fstG(X)), (rX) =>
          piG('rY', commRingFiberTy(fstG(Y)), (rY) =>
            piG('rZ', commRingFiberTy(fstG(Z)), (rZ) =>
              piG('psi', arrG(fstG(Y), fstG(Z)), (psi) =>
                piG('phi', arrG(fstG(X), fstG(Y)), (phi) =>
                  arrG(
                    ringHomLawOnOps(fstG(Y), fstG(Z), fstG(rY), fstG(rZ), psi),
                    arrG(
                      ringHomLawOnOps(fstG(X), fstG(Y), fstG(rX), fstG(rY), phi),
                      ringHomLawOnOps(
                        fstG(X),
                        fstG(Z),
                        fstG(rX),
                        fstG(rZ),
                        lamG('a', fstG(X), (a) => appG(psi, appG(phi, a))),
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
  return pairG(
    'P',
    arrG(cat1Obj(SetC), grpdU(0)),
    (P0) =>
      sigmaG('H', hFieldTy(P0), (H0) =>
        prodG(
          piG('X', cat1Obj(SetC), (X) =>
            piG('Y', cat1Obj(SetC), (Y) =>
              piG('a', appG(P0, X), (a) =>
                piG('b', appG(P0, Y), (b) =>
                  piG('f', cat1Hom(SetC, X, Y), (f) => isPropGrpdG(appG(H0, X, Y, a, b, f))),
                ),
              ),
            ),
          ),
          prodG(
            piG('X', cat1Obj(SetC), (X) =>
              piG('a', appG(P0, X), (a) => appG(H0, X, X, a, a, cat1Id(SetC, X))),
            ),
            piG('X', cat1Obj(SetC), (X) =>
              piG('Y', cat1Obj(SetC), (Y) =>
                piG('Z', cat1Obj(SetC), (Z) =>
                  piG('a', appG(P0, X), (a) =>
                    piG('b', appG(P0, Y), (b) =>
                      piG('c', appG(P0, Z), (c) =>
                        piG('g', cat1Hom(SetC, Y, Z), (g) =>
                          piG('f', cat1Hom(SetC, X, Y), (f) =>
                            arrG(
                              appG(H0, Y, Z, b, c, g),
                              arrG(
                                appG(H0, X, Y, a, b, f),
                                appG(H0, X, Z, a, c, cat1Comp(SetC, X, Y, Z, g, f)),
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
          ),
        ),
      ),
    P,
    pairG(
      'H',
      hFieldTy(P),
      (H0) =>
        prodG(
          piG('X', cat1Obj(SetC), (X) =>
            piG('Y', cat1Obj(SetC), (Y) =>
              piG('a', appG(P, X), (a) =>
                piG('b', appG(P, Y), (b) =>
                  piG('f', cat1Hom(SetC, X, Y), (f) => isPropGrpdG(appG(H0, X, Y, a, b, f))),
                ),
              ),
            ),
          ),
          prodG(
            piG('X', cat1Obj(SetC), (X) =>
              piG('a', appG(P, X), (a) => appG(H0, X, X, a, a, cat1Id(SetC, X))),
            ),
            piG('X', cat1Obj(SetC), (X) =>
              piG('Y', cat1Obj(SetC), (Y) =>
                piG('Z', cat1Obj(SetC), (Z) =>
                  piG('a', appG(P, X), (a) =>
                    piG('b', appG(P, Y), (b) =>
                      piG('c', appG(P, Z), (c) =>
                        piG('g', cat1Hom(SetC, Y, Z), (g) =>
                          piG('f', cat1Hom(SetC, X, Y), (f) =>
                            arrG(
                              appG(H0, Y, Z, b, c, g),
                              arrG(
                                appG(H0, X, Y, a, b, f),
                                appG(H0, X, Z, a, c, cat1Comp(SetC, X, Y, Z, g, f)),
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
          ),
        ),
      H,
      pairNonDepG(
        isPropTy,
        prodG(hIdTy, hCompTy),
        globalRef('SIP.__commRingHProp'),
        pairNonDepG(hIdTy, hCompTy, hId, hComp),
      ),
    ),
  );
})();

/**
 * **Unconditional Standardness of `CommRingStructure` (`commRingIsStandardStructureProof`, `0` axioms!)**:
 * Over any `(A, hSetA) : Set_0`, if `id_A` is a ring homomorphism `(A, ops1) -> (A, ops2)`,
 * then `(ops1, laws1) = (ops2, laws2)`!
 */
export const commRingIsStandardStructureTy: Term = isStandardStructure1G(
  globalRef('SIP.SetCat1'),
  globalRef('SIP.CommRingStructure'),
);

export const commRingIsStandardStructureProof: Term = appG(
  globalRef('SIP.antisym_gives_standard_structure'),
  globalRef('SIP.SetCat1'),
  globalRef('SIP.CommRingStructure'),
  lamG('X', set0G, (X) =>
    appG(
      globalRef('Sheaf.__sigmaOfSetIsSet'),
      commRingOpsTy(fstG(X)),
      lamG('ops', commRingOpsTy(fstG(X)), (ops) => commRingLawsTy(fstG(X), ops)),
      appG(globalRef('SIP.__commRingOpsIsSet'), fstG(X), sndG(X)),
      lamG('ops', commRingOpsTy(fstG(X)), (ops) =>
        appG(
          globalRef('Sheaf.__isPropIsSet'),
          commRingLawsTy(fstG(X), ops),
          appG(globalRef('SIP.__commRingLawsIsProp'), fstG(X), sndG(X), ops),
        ),
      ),
    ),
  ),
  lamG('X', set0G, (X) => {
    const A = fstG(X);
    const hSetA = sndG(X);
    const fibTy = commRingFiberTy(A);
    const idA = lamG('a', A, (a) => a);
    return lamG('r1', fibTy, (r1) =>
      lamG('r2', fibTy, (r2) =>
        lamG('h12', ringHomLawOnOps(A, A, fstG(r1), fstG(r2), idA), (h12) =>
          lamG('_h21', ringHomLawOnOps(A, A, fstG(r2), fstG(r1), idA), () => {
            const ops1 = fstG(r1);
            const ops2 = fstG(r2);
            const zNeg = appG(
              globalRef('SIP.__ringHomPreservesZeroAndNeg'),
              A,
              A,
              ops1,
              ops2,
              sndG(r1),
              sndG(r2),
              idA,
              h12,
            );
            const eqZero = fstG(zNeg);
            const eqOne = fstG(h12);
            const eqAdd = piFunext(
              'x',
              A,
              () => arrG(A, A),
              ringAddOp(ops1),
              ringAddOp(ops2),
              lamG('x', A, (x) =>
                piFunext(
                  'y',
                  A,
                  () => A,
                  appG(ringAddOp(ops1), x),
                  appG(ringAddOp(ops2), x),
                  lamG('y', A, (y) => appG(sndG(sndG(h12)), x, y)),
                ),
              ),
            );
            const eqMul = piFunext(
              'x',
              A,
              () => arrG(A, A),
              ringMulOp(ops1),
              ringMulOp(ops2),
              lamG('x', A, (x) =>
                piFunext(
                  'y',
                  A,
                  () => A,
                  appG(ringMulOp(ops1), x),
                  appG(ringMulOp(ops2), x),
                  lamG('y', A, (y) => appG(fstG(sndG(h12)), x, y)),
                ),
              ),
            );
            const eqNeg = piFunext('x', A, () => A, ringNegOp(ops1), ringNegOp(ops2), sndG(zNeg));
            const bin = arrG(A, arrG(A, A));
            const un = arrG(A, A);
            const eq45 = prodEq(bin, un, sndG(sndG(sndG(ops1))), sndG(sndG(sndG(ops2))), eqMul, eqNeg);
            const eq35 = prodEq(bin, prodG(bin, un), sndG(sndG(ops1)), sndG(sndG(ops2)), eqAdd, eq45);
            const eq25 = prodEq(A, prodG(bin, prodG(bin, un)), sndG(ops1), sndG(ops2), eqOne, eq35);
            const eqOps = prodEq(A, prodG(A, prodG(bin, prodG(bin, un))), ops1, ops2, eqZero, eq25);
            return sigmaSubtypeEq(
              'ops',
              commRingOpsTy(A),
              (ops) => commRingLawsTy(A, ops),
              (ops) => appG(globalRef('SIP.__commRingLawsIsProp'), A, hSetA, ops),
              r1,
              r2,
              eqOps,
            );
          }),
        ),
      ),
    );
  }),
);

export const commRingCat1Def: Term = structuredCat1(
  globalRef('SIP.SetCat1'),
  globalRef('SIP.CommRingStructure'),
);

/**
 * **Concrete `CommRing1` SIP (`commRingIsoEquivEqProof`, `0` axioms!)**:
 * By Theorem 15.3 (`sipUnivalentCat1Proof`) + `commRingIsStandardStructureProof`,
 * `IsUnivalentCat1(SetCat1) -> IsUnivalentCat1(CommRingCat1)`, giving
 * `InverseData(R =_{CommRingCat1} S, Iso1(CommRingCat1, R, S))` for all commutative rings `R, S`!
 */
export const commRingCat1IsUnivalentTy: Term = arrG(
  isUnivalentCat1G(globalRef('SIP.SetCat1')),
  isUnivalentCat1G(globalRef('SIP.CommRingCat1')),
);

export const commRingCat1IsUnivalentProof: Term = lamG(
  'univSet',
  isUnivalentCat1G(globalRef('SIP.SetCat1')),
  (univSet) =>
    appG(
      globalRef('SIP.sip_univalent_cat1'),
      globalRef('SIP.SetCat1'),
      globalRef('SIP.set_cat1_is_set'),
      univSet,
      globalRef('SIP.CommRingStructure'),
      globalRef('SIP.comm_ring_is_standard_structure'),
    ),
);

/**
 * Bridge `Geometry.CommRing1` (`Phase G5`) <-> `Obj(CommRingCat1)` (`refl` roundtrips!)
 * and `RingIso1(R, S)` <-> `Iso1(CommRingCat1, R, S)` + Unconditional `IsUnitElem` Equivalence!
 */
export function ringIso1G(R: Term, S: Term): Term {
  return sigmaG('hom', ringHom1G(R, S), (hom) =>
    sigmaG('invHom', ringHom1G(S, R), (invHom) =>
      prodG(
        piG('x', commRingCarrier(R), (x) =>
          eqG(commRingCarrier(R), appG(fstG(invHom), appG(fstG(hom), x)), x),
        ),
        piG('y', commRingCarrier(S), (y) =>
          eqG(commRingCarrier(S), appG(fstG(hom), appG(fstG(invHom), y)), y),
        ),
      ),
    ),
  );
}

export function commRing1ToCatObj(R: Term): Term {
  const C = commRingCarrier(R);
  return pairG(
    'X',
    set0G,
    (X) => commRingFiberTy(fstG(X)),
    pairG('A', grpdU(0), (A) => isSetGrpdG(A), C, commRingHSet(R)),
    pairG(
      'ops',
      commRingOpsTy(C),
      (ops) => commRingLawsTy(C, ops),
      commRingOps(R),
      commRingLaws(R),
    ),
  );
}

export function catObjToCommRing1(u: Term): Term {
  const X = fstG(u);
  const fib = sndG(u);
  const C = fstG(X);
  const hSetC = sndG(X);
  const ops = fstG(fib);
  const laws = sndG(fib);
  return pairG(
    'C',
    grpdU(0),
    (C0) => sigmaG('ops', commRingOpsTy(C0), (ops0) => prodG(isSetGrpdG(C0), commRingLawsTy(C0, ops0))),
    C,
    pairG(
      'ops',
      commRingOpsTy(C),
      (ops0) => prodG(isSetGrpdG(C), commRingLawsTy(C, ops0)),
      ops,
      pairNonDepG(isSetGrpdG(C), commRingLawsTy(C, ops), hSetC, laws),
    ),
  );
}

export const commRingIsoEquivEqTy: Term = arrG(
  isUnivalentCat1G(globalRef('SIP.SetCat1')),
  piG('R', commRing1G(), (R) =>
    piG('S', commRing1G(), (S) =>
      inverseDataG(eqG(commRing1G(), R, S), ringIso1G(R, S)),
    ),
  ),
);

export const commRingIsoEquivEqProof: Term = lamG(
  'univSet',
  isUnivalentCat1G(globalRef('SIP.SetCat1')),
  (univSet) => {
    const RingCat = globalRef('SIP.CommRingCat1');
    const univRing = appG(globalRef('SIP.comm_ring_cat1_is_univalent'), univSet);
    return lamG('R', commRing1G(), (R) =>
      lamG('S', commRing1G(), (S) => {
        const uR = commRing1ToCatObj(R);
        const uS = commRing1ToCatObj(S);
        const eqRS = eqG(commRing1G(), R, S);
        const eqURS = eqG(cat1Obj(RingCat), uR, uS);
        const isoCatRS = iso1G(RingCat, uR, uS);
        const rIsoRS = ringIso1G(R, S);

        // 1. `(R = S) ≃ (uR = uS)` (both maps roundtrip by `refl` via Sigma η!)
        const CRing = commRing1G();
        const eqBridge = mkInverseData(
          eqRS,
          eqURS,
          lamG('p', eqRS, (p) =>
            eqAp(CRing, cat1Obj(RingCat), lamG('T', CRing, (T) => commRing1ToCatObj(T)), R, S, p),
          ),
          lamG('q', eqURS, (q) =>
            eqAp(cat1Obj(RingCat), CRing, lamG('w', cat1Obj(RingCat), (w) => catObjToCommRing1(w)), uR, uS, q),
          ),
          lamG('p', eqRS, (p) =>
            eqJ(
              CRing,
              R,
              ['S0', 'p0'],
              (S0, p0) =>
                eqG(
                  eqG(CRing, R, S0),
                  eqAp(
                    cat1Obj(RingCat),
                    CRing,
                    lamG('w', cat1Obj(RingCat), (w) => catObjToCommRing1(w)),
                    uR,
                    commRing1ToCatObj(S0),
                    eqAp(
                      CRing,
                      cat1Obj(RingCat),
                      lamG('T', CRing, (T) => commRing1ToCatObj(T)),
                      R,
                      S0,
                      p0,
                    ),
                  ),
                  p0,
                ),
              refl(eqG(CRing, R, R), refl(CRing, R)),
              S,
              p,
            ),
          ),
          lamG('q', eqURS, (q) =>
            eqJ(
              cat1Obj(RingCat),
              uR,
              ['w0', 'q0'],
              (w0, q0) =>
                eqG(
                  eqG(cat1Obj(RingCat), uR, w0),
                  eqAp(
                    CRing,
                    cat1Obj(RingCat),
                    lamG('T', CRing, (T) => commRing1ToCatObj(T)),
                    R,
                    catObjToCommRing1(w0),
                    eqAp(
                      cat1Obj(RingCat),
                      CRing,
                      lamG('w', cat1Obj(RingCat), (w) => catObjToCommRing1(w)),
                      uR,
                      w0,
                      q0,
                    ),
                  ),
                  q0,
                ),
              refl(eqG(cat1Obj(RingCat), uR, uR), refl(cat1Obj(RingCat), uR)),
              uS,
              q,
            ),
          ),
        );

        // 2. `(uR = uS) ≃ Iso1(CommRingCat1, uR, uS)` (from `sipUnivalentCat1Proof`!)
        const sipEquiv = pairG(
          'to',
          arrG(eqURS, isoCatRS),
          (f0) => quasiInverseG(eqURS, isoCatRS, f0),
          lamG('q', eqURS, (q) => idToIso1(RingCat, uR, uS, q)),
          appG(univRing, uR, uS),
        );

        // 3. `Iso1(CommRingCat1, uR, uS) ≃ RingIso1(R, S)` (`piFunext` <-> `piHapply`)
        const CR = commRingCarrier(R);
        const CS = commRingCarrier(S);
        const hSetRingCat = appG(
          globalRef('SIP.structured_cat1_is_set'),
          globalRef('SIP.SetCat1'),
          globalRef('SIP.CommRingStructure'),
          globalRef('SIP.set_cat1_is_set'),
        );
        const isoToRingIso = lamG('e', isoCatRS, (e) => {
          const hom = fstG(e);
          const invHom = fstG(sndG(e));
          const lCat = fstG(sndG(sndG(e)));
          const rCat = sndG(sndG(sndG(e)));
          const lFn = eqAp(
            cat1Hom(RingCat, uR, uR),
            arrG(CR, CR),
            lamG('k', cat1Hom(RingCat, uR, uR), (k) => fstG(k)),
            cat1Comp(RingCat, uR, uS, uR, invHom, hom),
            cat1Id(RingCat, uR),
            lCat,
          );
          const rFn = eqAp(
            cat1Hom(RingCat, uS, uS),
            arrG(CS, CS),
            lamG('k', cat1Hom(RingCat, uS, uS), (k) => fstG(k)),
            cat1Comp(RingCat, uS, uR, uS, hom, invHom),
            cat1Id(RingCat, uS),
            rCat,
          );
          const lPt = lamG('x', CR, (x) =>
            eqAp(arrG(CR, CR), CR, lamG('fn', arrG(CR, CR), (fn) => appG(fn, x)), lamG('z', CR, (z) => appG(fstG(invHom), appG(fstG(hom), z))), lamG('z', CR, (z) => z), lFn),
          );
          const rPt = lamG('y', CS, (y) =>
            eqAp(arrG(CS, CS), CS, lamG('fn', arrG(CS, CS), (fn) => appG(fn, y)), lamG('z', CS, (z) => appG(fstG(hom), appG(fstG(invHom), z))), lamG('z', CS, (z) => z), rFn),
          );
          return pairG(
            'hom',
            ringHom1G(R, S),
            (h0) =>
              sigmaG('invHom', ringHom1G(S, R), (i0) =>
                prodG(
                  piG('x', CR, (x) => eqG(CR, appG(fstG(i0), appG(fstG(h0), x)), x)),
                  piG('y', CS, (y) => eqG(CS, appG(fstG(h0), appG(fstG(i0), y)), y)),
                ),
              ),
            hom,
            pairG(
              'invHom',
              ringHom1G(S, R),
              (i0) =>
                prodG(
                  piG('x', CR, (x) => eqG(CR, appG(fstG(i0), appG(fstG(hom), x)), x)),
                  piG('y', CS, (y) => eqG(CS, appG(fstG(hom), appG(fstG(i0), y)), y)),
                ),
              invHom,
              pairNonDepG(
                piG('x', CR, (x) => eqG(CR, appG(fstG(invHom), appG(fstG(hom), x)), x)),
                piG('y', CS, (y) => eqG(CS, appG(fstG(hom), appG(fstG(invHom), y)), y)),
                lPt,
                rPt,
              ),
            ),
          );
        });
        const ringIsoToIso = lamG('ri', rIsoRS, (ri) => {
          const hom = fstG(ri);
          const invHom = fstG(sndG(ri));
          const lPt = fstG(sndG(sndG(ri)));
          const rPt = sndG(sndG(sndG(ri)));
          const lFn = piFunext(
            'x',
            CR,
            () => CR,
            lamG('x', CR, (x) => appG(fstG(invHom), appG(fstG(hom), x))),
            lamG('x', CR, (x) => x),
            lPt,
          );
          const rFn = piFunext(
            'y',
            CS,
            () => CS,
            lamG('y', CS, (y) => appG(fstG(hom), appG(fstG(invHom), y))),
            lamG('y', CS, (y) => y),
            rPt,
          );
          const lCat = sigmaSubtypeEq(
            'fn',
            arrG(CR, CR),
            (fn) => ringHomLawOnOps(CR, CR, commRingOps(R), commRingOps(R), fn),
            (fn) => appG(globalRef('SIP.__commRingHProp'), fstG(uR), fstG(uR), sndG(uR), sndG(uR), fn),
            cat1Comp(RingCat, uR, uS, uR, invHom, hom),
            cat1Id(RingCat, uR),
            lFn,
          );
          const rCat = sigmaSubtypeEq(
            'fn',
            arrG(CS, CS),
            (fn) => ringHomLawOnOps(CS, CS, commRingOps(S), commRingOps(S), fn),
            (fn) => appG(globalRef('SIP.__commRingHProp'), fstG(uS), fstG(uS), sndG(uS), sndG(uS), fn),
            cat1Comp(RingCat, uS, uR, uS, hom, invHom),
            cat1Id(RingCat, uS),
            rFn,
          );
          return pairG(
            'to',
            cat1Hom(RingCat, uR, uS),
            (t0) => iso1InvWitnessTy(RingCat, uR, uS, t0),
            hom,
            pairG(
              'inv',
              cat1Hom(RingCat, uS, uR),
              (i0) =>
                prodG(
                  eqG(cat1Hom(RingCat, uR, uR), cat1Comp(RingCat, uR, uS, uR, i0, hom), cat1Id(RingCat, uR)),
                  eqG(cat1Hom(RingCat, uS, uS), cat1Comp(RingCat, uS, uR, uS, hom, i0), cat1Id(RingCat, uS)),
                ),
              invHom,
              pairNonDepG(
                eqG(cat1Hom(RingCat, uR, uR), cat1Comp(RingCat, uR, uS, uR, invHom, hom), cat1Id(RingCat, uR)),
                eqG(cat1Hom(RingCat, uS, uS), cat1Comp(RingCat, uS, uR, uS, hom, invHom), cat1Id(RingCat, uS)),
                lCat,
                rCat,
              ),
            ),
          );
        });
        const isoBridge = mkInverseData(
          isoCatRS,
          rIsoRS,
          isoToRingIso,
          ringIsoToIso,
          lamG('e', isoCatRS, (e) =>
            appG(
              globalRef('SIP.__iso1EqByTo'),
              RingCat,
              hSetRingCat,
              uR,
              uS,
              appG(ringIsoToIso, appG(isoToRingIso, e)),
              e,
              refl(cat1Hom(RingCat, uR, uS), fstG(e)),
            ),
          ),
          lamG('ri', rIsoRS, (ri) => {
            const rt = appG(isoToRingIso, appG(ringIsoToIso, ri));
            const h0 = fstG(ri);
            const invWitnessTyAt = (hom0: Term): Term =>
              sigmaG('invHom', ringHom1G(S, R), (i0) =>
                prodG(
                  piG('x', CR, (x) => eqG(CR, appG(fstG(i0), appG(fstG(hom0), x)), x)),
                  piG('y', CS, (y) => eqG(CS, appG(fstG(hom0), appG(fstG(i0), y)), y)),
                ),
              );
            const sndEq = sigmaSubtypeEq(
              'invHom',
              ringHom1G(S, R),
              (i0) =>
                prodG(
                  piG('x', CR, (x) => eqG(CR, appG(fstG(i0), appG(fstG(h0), x)), x)),
                  piG('y', CS, (y) => eqG(CS, appG(fstG(h0), appG(fstG(i0), y)), y)),
                ),
              (i0) =>
                sharedProdOfPropIsProp(
                  piG('x', CR, (x) => eqG(CR, appG(fstG(i0), appG(fstG(h0), x)), x)),
                  piG('y', CS, (y) => eqG(CS, appG(fstG(h0), appG(fstG(i0), y)), y)),
                  piOfPropIsProp(
                    'x',
                    CR,
                    (x) => eqG(CR, appG(fstG(i0), appG(fstG(h0), x)), x),
                    (x) => eqInSetIsProp(CR, commRingHSet(R), appG(fstG(i0), appG(fstG(h0), x)), x),
                  ),
                  piOfPropIsProp(
                    'y',
                    CS,
                    (y) => eqG(CS, appG(fstG(h0), appG(fstG(i0), y)), y),
                    (y) => eqInSetIsProp(CS, commRingHSet(S), appG(fstG(h0), appG(fstG(i0), y)), y),
                  ),
                ),
              sndG(rt),
              sndG(ri),
              refl(ringHom1G(S, R), fstG(sndG(ri))),
            );
            return eqAp(
              invWitnessTyAt(h0),
              rIsoRS,
              lamG('w', invWitnessTyAt(h0), (w) =>
                pairG('hom', ringHom1G(R, S), (hom0) => invWitnessTyAt(hom0), h0, w),
              ),
              sndG(rt),
              sndG(ri),
              sndEq,
            );
          }),
        );

        return sharedCompEquiv(
          eqRS,
          isoCatRS,
          rIsoRS,
          sharedCompEquiv(eqRS, eqURS, isoCatRS, eqBridge, sipEquiv),
          isoBridge,
        );
      }),
    );
  },
);

/**
 * **Unconditional `CommRing1` Isomorphism Transport of Units (`commRingSipTransportUnitProof`, `0` axioms!)**:
 * Any `iso : RingIso1(R, S)` induces `InverseData(IsUnitElem(R, f), IsUnitElem(S, iso.to(f)))`!
 */
export const commRingSipTransportUnitTy: Term = piG('R', commRing1G(), (R) =>
  piG('S', commRing1G(), (S) =>
    piG('iso', ringIso1G(R, S), (iso) =>
      piG('f', commRingCarrier(R), (f) =>
        inverseDataG(isUnitElemG(R, f), isUnitElemG(S, appG(fstG(fstG(iso)), f))),
      ),
    ),
  ),
);

export const commRingSipTransportUnitProof: Term = lamG('R', commRing1G(), (R) =>
  lamG('S', commRing1G(), (S) =>
    lamG('iso', ringIso1G(R, S), (iso) =>
      lamG('f', commRingCarrier(R), (f) => {
        const CR = commRingCarrier(R);
        const hom = fstG(iso);
        const invHom = fstG(sndG(iso));
        const leftPt = fstG(sndG(sndG(iso)));
        const unitR = isUnitElemG(R, f);
        const unitS = isUnitElemG(S, appG(fstG(hom), f));
        const toFn = lamG('u', unitR, (u) => appG(ringHomPreservesUnitProof, R, S, hom, f, u));
        const fromFn = lamG('v', unitS, (v) => {
          const vBack = appG(ringHomPreservesUnitProof, S, R, invHom, appG(fstG(hom), f), v);
          return eqJ(
            CR,
            appG(fstG(invHom), appG(fstG(hom), f)),
            ['f0', '_p'],
            (f0) => isUnitElemG(R, f0),
            vBack,
            f,
            appG(leftPt, f),
          );
        });
        const isPropUR = appG(globalRef('SIP.__isUnitElemIsProp'), R, f);
        const isPropUS = appG(globalRef('SIP.__isUnitElemIsProp'), S, appG(fstG(hom), f));
        return mkInverseData(
          unitR,
          unitS,
          toFn,
          fromFn,
          lamG('u', unitR, (u) => appG(isPropUR, appG(fromFn, appG(toFn, u)), u)),
          lamG('v', unitS, (v) => appG(isPropUS, appG(toFn, appG(fromFn, v)), v)),
        );
      }),
    ),
  ),
);

// ============================================================================
// 4. Chapter 15.7–15.8 — 1-Categorical Rezk Weak Equivalences & Saturation
// ============================================================================

/** `IsFullyFaithful1(C, D, F)` := `Π x y, QuasiInverse(Hom_C(x, y), Hom_D(F x, F y), F_1)`. */
export function isFullyFaithful1G(C: Term, D: Term, F: Term): Term {
  return piG('x', cat1Obj(C), (x) =>
    piG('y', cat1Obj(C), (y) =>
      quasiInverseG(
        cat1Hom(C, x, y),
        cat1Hom(D, functor1Map0(F, x), functor1Map0(F, y)),
        lamG('f', cat1Hom(C, x, y), (f) => functor1Map1(F, x, y, f)),
      ),
    ),
  );
}

/**
 * Split / Witnessed Essential Surjectivity (`IsSplitEssSurj1(C, D, F)`):
 * `Π (d : Obj D), Σ (c : Obj C), Iso1(D, F c, d)` (for univalent targets `D`, when `F` is
 * fully faithful, the fiber `Σ c : Obj C, Iso1(D, F c, d)` is contractible!).
 */
export function isSplitEssSurj1G(C: Term, D: Term, F: Term): Term {
  return piG('d', cat1Obj(D), (d) =>
    sigmaG('c', cat1Obj(C), (c) => iso1G(D, functor1Map0(F, c), d)),
  );
}

export function isRezkWeakEquiv1G(C: Term, D: Term, F: Term): Term {
  return prodG(isFullyFaithful1G(C, D, F), isSplitEssSurj1G(C, D, F));
}

/**
 * **Ch. 15.7 — Fully Faithful Functors Reflect & Induce Equivalence on `Iso1` (`ffReflectsIsoEquivProof`)**:
 * For ANY `F : Functor1(C, D)` (`IsSetCat1(C)`, `IsSetCat1(D)`), if `F` is `IsFullyFaithful1(C, D, F)`,
 * then `InverseData(Iso1(C, x, y), Iso1(D, F x, F y))`!
 * Consequently, if `D` is `IsUnivalentCat1(D)` and `F : C -> D` is a Rezk completion
 * (`IsRezkWeakEquiv1(C, D, F)`), then **`Iso1(C, x, y) ≃ (F x =_{Obj D} F y)`**!
 */
export function functor1OnIso1(C: Term, D: Term, F: Term, x: Term, y: Term, e: Term): Term {
  const f = fstG(e);
  const g = fstG(sndG(e));
  const lC = fstG(sndG(sndG(e)));
  const rC = sndG(sndG(sndG(e)));
  const Fx = functor1Map0(F, x);
  const Fy = functor1Map0(F, y);
  const Ff = functor1Map1(F, x, y, f);
  const Fg = functor1Map1(F, y, x, g);
  const mapId = fstG(sndG(sndG(F)));
  const mapComp = sndG(sndG(sndG(F)));
  const homXX = cat1Hom(D, Fx, Fx);
  const homYY = cat1Hom(D, Fy, Fy);
  const lD = eqTrans(
    homXX,
    cat1Comp(D, Fx, Fy, Fx, Fg, Ff),
    functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f)),
    cat1Id(D, Fx),
    eqTrans(
      homXX,
      functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f)),
      functor1Map1(F, x, x, cat1Id(C, x)),
      cat1Id(D, Fx),
      appG(mapId, x),
      eqAp(cat1Hom(C, x, x), homXX, lamG('k', cat1Hom(C, x, x), (k) => functor1Map1(F, x, x, k)), cat1Comp(C, x, y, x, g, f), cat1Id(C, x), lC),
    ),
    eqSym(homXX, functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f)), cat1Comp(D, Fx, Fy, Fx, Fg, Ff), appG(mapComp, x, y, x, g, f)),
  );
  const rD = eqTrans(
    homYY,
    cat1Comp(D, Fy, Fx, Fy, Ff, Fg),
    functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g)),
    cat1Id(D, Fy),
    eqTrans(
      homYY,
      functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g)),
      functor1Map1(F, y, y, cat1Id(C, y)),
      cat1Id(D, Fy),
      appG(mapId, y),
      eqAp(cat1Hom(C, y, y), homYY, lamG('k', cat1Hom(C, y, y), (k) => functor1Map1(F, y, y, k)), cat1Comp(C, y, x, y, f, g), cat1Id(C, y), rC),
    ),
    eqSym(homYY, functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g)), cat1Comp(D, Fy, Fx, Fy, Ff, Fg), appG(mapComp, y, x, y, f, g)),
  );
  return pairG(
    'to',
    cat1Hom(D, Fx, Fy),
    (t0) => iso1InvWitnessTy(D, Fx, Fy, t0),
    Ff,
    pairG(
      'inv',
      cat1Hom(D, Fy, Fx),
      (i0) =>
        prodG(
          eqG(homXX, cat1Comp(D, Fx, Fy, Fx, i0, Ff), cat1Id(D, Fx)),
          eqG(homYY, cat1Comp(D, Fy, Fx, Fy, Ff, i0), cat1Id(D, Fy)),
        ),
      Fg,
      pairNonDepG(
        eqG(homXX, cat1Comp(D, Fx, Fy, Fx, Fg, Ff), cat1Id(D, Fx)),
        eqG(homYY, cat1Comp(D, Fy, Fx, Fy, Ff, Fg), cat1Id(D, Fy)),
        lD,
        rD,
      ),
    ),
  );
}

export const rezkCompletionIsoEquivObjEqTy: Term = piG('C', cat1G, (C) =>
  piG('D', cat1G, (D) =>
    piG('_hSetC', isSetCat1G(C), () =>
      piG('_hSetD', isSetCat1G(D), () =>
        piG('_univD', isUnivalentCat1G(D), () =>
          piG('F', functor1G(C, D), (F) =>
            arrG(
              isRezkWeakEquiv1G(C, D, F),
              piG('x', cat1Obj(C), (x) =>
                piG('y', cat1Obj(C), (y) =>
                  inverseDataG(iso1G(C, x, y), eqG(cat1Obj(D), functor1Map0(F, x), functor1Map0(F, y))),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

export const rezkCompletionIsoEquivObjEqProof: Term = lamG('C', cat1G, (C) =>
  lamG('D', cat1G, (D) =>
    lamG('hSetC', isSetCat1G(C), (hSetC) =>
      lamG('hSetD', isSetCat1G(D), (hSetD) =>
        lamG('univD', isUnivalentCat1G(D), (univD) =>
          lamG('F', functor1G(C, D), (F) =>
            lamG('wk', isRezkWeakEquiv1G(C, D, F), (wk) => {
              const ff = fstG(wk);
              const mapId = fstG(sndG(sndG(F)));
              const mapComp = sndG(sndG(sndG(F)));
              return lamG('x', cat1Obj(C), (x) =>
                lamG('y', cat1Obj(C), (y) => {
                  const Fx = functor1Map0(F, x);
                  const Fy = functor1Map0(F, y);
                  const isoC = iso1G(C, x, y);
                  const isoD = iso1G(D, Fx, Fy);
                  const eqF = eqG(cat1Obj(D), Fx, Fy);

                  const ffXY = appG(ff, x, y);
                  const ffYX = appG(ff, y, x);
                  const ffXX = appG(ff, x, x);
                  const ffYY = appG(ff, y, y);

                  const toIsoD = lamG('e', isoC, (e) => functor1OnIso1(C, D, F, x, y, e));
                  const fromIsoD = lamG('ed', isoD, (ed) => {
                    const fd = fstG(ed);
                    const gd = fstG(sndG(ed));
                    const ld = fstG(sndG(sndG(ed)));
                    const rd = sndG(sndG(sndG(ed)));
                    const f = appG(fstG(ffXY), fd);
                    const g = appG(fstG(ffYX), gd);
                    // `F_1(g ∘ f) = F_1(g) ∘ F_1(f) = gd ∘ fd = id_{Fx} = F_1(id_x)` -> `g ∘ f = id_x` by `ffXX.leftInv`!
                    const FgfEqIdFx = eqTrans(
                      cat1Hom(D, Fx, Fx),
                      functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f)),
                      cat1Id(D, Fx),
                      functor1Map1(F, x, x, cat1Id(C, x)),
                      eqSym(cat1Hom(D, Fx, Fx), functor1Map1(F, x, x, cat1Id(C, x)), cat1Id(D, Fx), appG(mapId, x)),
                      eqTrans(
                        cat1Hom(D, Fx, Fx),
                        functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f)),
                        cat1Comp(D, Fx, Fy, Fx, gd, fd),
                        cat1Id(D, Fx),
                        ld,
                        eqTrans(
                          cat1Hom(D, Fx, Fx),
                          functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f)),
                          cat1Comp(D, Fx, Fy, Fx, functor1Map1(F, y, x, g), functor1Map1(F, x, y, f)),
                          cat1Comp(D, Fx, Fy, Fx, gd, fd),
                          eqTrans(
                            cat1Hom(D, Fx, Fx),
                            cat1Comp(D, Fx, Fy, Fx, functor1Map1(F, y, x, g), functor1Map1(F, x, y, f)),
                            cat1Comp(D, Fx, Fy, Fx, gd, functor1Map1(F, x, y, f)),
                            cat1Comp(D, Fx, Fy, Fx, gd, fd),
                            eqAp(cat1Hom(D, Fx, Fy), cat1Hom(D, Fx, Fx), lamG('u', cat1Hom(D, Fx, Fy), (u) => cat1Comp(D, Fx, Fy, Fx, gd, u)), functor1Map1(F, x, y, f), fd, appG(sndG(sndG(ffXY)), fd)),
                            eqAp(cat1Hom(D, Fy, Fx), cat1Hom(D, Fx, Fx), lamG('v', cat1Hom(D, Fy, Fx), (v) => cat1Comp(D, Fx, Fy, Fx, v, functor1Map1(F, x, y, f))), functor1Map1(F, y, x, g), gd, appG(sndG(sndG(ffYX)), gd)),
                          ),
                          appG(mapComp, x, y, x, g, f),
                        ),
                      ),
                    );
                    const lC = eqTrans(
                      cat1Hom(C, x, x),
                      cat1Comp(C, x, y, x, g, f),
                      appG(fstG(ffXX), functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f))),
                      cat1Id(C, x),
                      eqTrans(
                        cat1Hom(C, x, x),
                        appG(fstG(ffXX), functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f))),
                        appG(fstG(ffXX), functor1Map1(F, x, x, cat1Id(C, x))),
                        cat1Id(C, x),
                        appG(fstG(sndG(ffXX)), cat1Id(C, x)),
                        eqAp(cat1Hom(D, Fx, Fx), cat1Hom(C, x, x), fstG(ffXX), functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f)), functor1Map1(F, x, x, cat1Id(C, x)), FgfEqIdFx),
                      ),
                      eqSym(cat1Hom(C, x, x), appG(fstG(ffXX), functor1Map1(F, x, x, cat1Comp(C, x, y, x, g, f))), cat1Comp(C, x, y, x, g, f), appG(fstG(sndG(ffXX)), cat1Comp(C, x, y, x, g, f))),
                    );

                    const FfgEqIdFy = eqTrans(
                      cat1Hom(D, Fy, Fy),
                      functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g)),
                      cat1Id(D, Fy),
                      functor1Map1(F, y, y, cat1Id(C, y)),
                      eqSym(cat1Hom(D, Fy, Fy), functor1Map1(F, y, y, cat1Id(C, y)), cat1Id(D, Fy), appG(mapId, y)),
                      eqTrans(
                        cat1Hom(D, Fy, Fy),
                        functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g)),
                        cat1Comp(D, Fy, Fx, Fy, fd, gd),
                        cat1Id(D, Fy),
                        rd,
                        eqTrans(
                          cat1Hom(D, Fy, Fy),
                          functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g)),
                          cat1Comp(D, Fy, Fx, Fy, functor1Map1(F, x, y, f), functor1Map1(F, y, x, g)),
                          cat1Comp(D, Fy, Fx, Fy, fd, gd),
                          eqTrans(
                            cat1Hom(D, Fy, Fy),
                            cat1Comp(D, Fy, Fx, Fy, functor1Map1(F, x, y, f), functor1Map1(F, y, x, g)),
                            cat1Comp(D, Fy, Fx, Fy, fd, functor1Map1(F, y, x, g)),
                            cat1Comp(D, Fy, Fx, Fy, fd, gd),
                            eqAp(cat1Hom(D, Fy, Fx), cat1Hom(D, Fy, Fy), lamG('v', cat1Hom(D, Fy, Fx), (v) => cat1Comp(D, Fy, Fx, Fy, fd, v)), functor1Map1(F, y, x, g), gd, appG(sndG(sndG(ffYX)), gd)),
                            eqAp(cat1Hom(D, Fx, Fy), cat1Hom(D, Fy, Fy), lamG('u', cat1Hom(D, Fx, Fy), (u) => cat1Comp(D, Fy, Fx, Fy, u, functor1Map1(F, y, x, g))), functor1Map1(F, x, y, f), fd, appG(sndG(sndG(ffXY)), fd)),
                          ),
                          appG(mapComp, y, x, y, f, g),
                        ),
                      ),
                    );
                    const rC = eqTrans(
                      cat1Hom(C, y, y),
                      cat1Comp(C, y, x, y, f, g),
                      appG(fstG(ffYY), functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g))),
                      cat1Id(C, y),
                      eqTrans(
                        cat1Hom(C, y, y),
                        appG(fstG(ffYY), functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g))),
                        appG(fstG(ffYY), functor1Map1(F, y, y, cat1Id(C, y))),
                        cat1Id(C, y),
                        appG(fstG(sndG(ffYY)), cat1Id(C, y)),
                        eqAp(cat1Hom(D, Fy, Fy), cat1Hom(C, y, y), fstG(ffYY), functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g)), functor1Map1(F, y, y, cat1Id(C, y)), FfgEqIdFy),
                      ),
                      eqSym(cat1Hom(C, y, y), appG(fstG(ffYY), functor1Map1(F, y, y, cat1Comp(C, y, x, y, f, g))), cat1Comp(C, y, x, y, f, g), appG(fstG(sndG(ffYY)), cat1Comp(C, y, x, y, f, g))),
                    );

                    return pairG(
                      'to',
                      cat1Hom(C, x, y),
                      (t0) => iso1InvWitnessTy(C, x, y, t0),
                      f,
                      pairG(
                        'inv',
                        cat1Hom(C, y, x),
                        (i0) =>
                          prodG(
                            eqG(cat1Hom(C, x, x), cat1Comp(C, x, y, x, i0, f), cat1Id(C, x)),
                            eqG(cat1Hom(C, y, y), cat1Comp(C, y, x, y, f, i0), cat1Id(C, y)),
                          ),
                        g,
                        pairNonDepG(
                          eqG(cat1Hom(C, x, x), cat1Comp(C, x, y, x, g, f), cat1Id(C, x)),
                          eqG(cat1Hom(C, y, y), cat1Comp(C, y, x, y, f, g), cat1Id(C, y)),
                          lC,
                          rC,
                        ),
                      ),
                    );
                  });

                  const isoEquiv = mkInverseData(
                    isoC,
                    isoD,
                    toIsoD,
                    fromIsoD,
                    lamG('e', isoC, (e) =>
                      appG(
                        globalRef('SIP.__iso1EqByTo'),
                        cat1ToLarge(C),
                        hSetC,
                        x,
                        y,
                        appG(fromIsoD, appG(toIsoD, e)),
                        e,
                        appG(fstG(sndG(ffXY)), fstG(e)),
                      ),
                    ),
                    lamG('ed', isoD, (ed) =>
                      appG(
                        globalRef('SIP.__iso1EqByTo'),
                        cat1ToLarge(D),
                        hSetD,
                        Fx,
                        Fy,
                        appG(toIsoD, appG(fromIsoD, ed)),
                        ed,
                        appG(sndG(sndG(ffXY)), fstG(ed)),
                      ),
                    ),
                  );

                  const eqToIsoDEquiv = pairG(
                    'to',
                    arrG(eqF, isoD),
                    (f0) => quasiInverseG(eqF, isoD, f0),
                    lamG('p', eqF, (p) => idToIso1(D, Fx, Fy, p)),
                    appG(univD, Fx, Fy),
                  );
                  return sharedCompEquiv(isoC, isoD, eqF, isoEquiv, sharedSymEquiv(eqF, isoD, eqToIsoDEquiv));
                }),
              );
            }),
          ),
        ),
      ),
    ),
  ),
);

/**
 * Concrete Rezk Completion Model (`Ch. 15.8`):
 * `IndiscreteBoolCat1` (`Obj = Bool`, `Hom(b1, b2) = Unit`) is **non-univalent**
 * (`indiscreteBoolNotUnivalentProof`), and the unique collapse functor
 * `Q : IndiscreteBoolCat1 -> TerminalCat1` (`Obj = Unit`, `Hom = Unit`) is a verified
 * **Rezk Weak Equivalence (`IsRezkWeakEquiv1`)** into the gaunt univalent category `TerminalCat1`!
 */
export const terminalCat1Def: Term = mkCat1(
  unitG,
  lamG('_x', unitG, () => lamG('_y', unitG, () => unitG)),
  lamG('_x', unitG, () => tt),
  lamG('_x', unitG, () => lamG('_y', unitG, () => lamG('_z', unitG, () => lamG('_g', unitG, () => lamG('_f', unitG, () => tt))))),
  lamG('_x', unitG, () => lamG('_y', unitG, () => lamG('_f', unitG, () => refl(unitG, tt)))),
  lamG('_x', unitG, () => lamG('_y', unitG, () => lamG('_f', unitG, () => refl(unitG, tt)))),
  lamG('_w', unitG, () => lamG('_x', unitG, () => lamG('_y', unitG, () => lamG('_z', unitG, () => lamG('_h', unitG, () => lamG('_g', unitG, () => lamG('_f', unitG, () => refl(unitG, tt)))))))),
);

export const indiscreteBoolCat1Def: Term = mkCat1(
  boolG,
  lamG('_x', boolG, () => lamG('_y', boolG, () => unitG)),
  lamG('_x', boolG, () => tt),
  lamG('_x', boolG, () => lamG('_y', boolG, () => lamG('_z', boolG, () => lamG('_g', unitG, () => lamG('_f', unitG, () => tt))))),
  lamG('_x', boolG, () => lamG('_y', boolG, () => lamG('_f', unitG, () => refl(unitG, tt)))),
  lamG('_x', boolG, () => lamG('_y', boolG, () => lamG('_f', unitG, () => refl(unitG, tt)))),
  lamG('_w', boolG, () => lamG('_x', boolG, () => lamG('_y', boolG, () => lamG('_z', boolG, () => lamG('_h', unitG, () => lamG('_g', unitG, () => lamG('_f', unitG, () => refl(unitG, tt)))))))),
);

export const indiscreteBoolNotUnivalentTy: Term = arrG(
  isUnivalentCat1G(globalRef('SIP.IndiscreteBoolCat1')),
  emptyG,
);

export const indiscreteBoolNotUnivalentProof: Term = lamG(
  'univ',
  isUnivalentCat1G(globalRef('SIP.IndiscreteBoolCat1')),
  (univ) => {
    const IB = globalRef('SIP.IndiscreteBoolCat1');
    const isoFT = pairG(
      'to',
      unitG,
      (t0) => iso1InvWitnessTy(IB, boolFalse, boolTrue, t0),
      tt,
      pairG(
        'inv',
        unitG,
        () => prodG(eqG(unitG, tt, tt), eqG(unitG, tt, tt)),
        tt,
        pairNonDepG(eqG(unitG, tt, tt), eqG(unitG, tt, tt), refl(unitG, tt), refl(unitG, tt)),
      ),
    );
    const falseEqTrue = appG(fstG(appG(univ, boolFalse, boolTrue)), isoFT);
    return eqJ(
      boolG,
      boolFalse,
      ['b', '_q'],
      (b) => boolElim('_b0', () => grpdU(0), unitG, emptyG, b),
      tt,
      boolTrue,
      falseEqTrue,
    );
  },
);

export const terminalCat1IsGauntTy: Term = isGauntCat1G(globalRef('SIP.TerminalCat1'));

export const terminalCat1IsGauntProof: Term = (() => {
  const T1 = globalRef('SIP.TerminalCat1');
  const hSetUnit = globalRef('SIP.unit_is_set');
  const hSetHom = lamG('_x', unitG, () => lamG('_y', unitG, () => hSetUnit));
  const univ = lamG('x', unitG, (x) =>
    lamG('y', unitG, (y) => {
      const eqXY = eqG(unitG, x, y);
      const isoXY = iso1G(T1, x, y);
      const toFn = lamG('p', eqXY, (p) => idToIso1(T1, x, y, p));
      const invFn = lamG('_e', isoXY, () => refl(unitG, tt));
      const leftLawTy = (g: Term): Term => piG('p', eqXY, (p) => eqG(eqXY, appG(g, appG(toFn, p)), p));
      const rightLawTy = (g: Term): Term => piG('e', isoXY, (e) => eqG(isoXY, appG(toFn, appG(g, e)), e));
      return pairG(
        'inv',
        arrG(isoXY, eqXY),
        (g) => prodG(leftLawTy(g), rightLawTy(g)),
        invFn,
        pairNonDepG(
          leftLawTy(invFn),
          rightLawTy(invFn),
          lamG('p', eqXY, (p) => appG(eqInSetIsProp(unitG, hSetUnit, x, y), refl(unitG, tt), p)),
          lamG('e', isoXY, (e) =>
            appG(globalRef('SIP.__iso1EqByTo'), cat1ToLarge(T1), hSetHom, x, y, idToIso1(T1, x, y, refl(unitG, tt)), e, refl(unitG, tt)),
          ),
        ),
      );
    }),
  );
  return pairNonDepG(isStrictObjCat1G(T1), isUnivalentCat1G(T1), hSetUnit, univ);
})();

export const indiscreteBoolRezkFunctorDef: Term = (() => {
  const IB = globalRef('SIP.IndiscreteBoolCat1');
  const T1 = globalRef('SIP.TerminalCat1');
  const map0 = lamG('_b', boolG, () => tt);
  const map1 = lamG('_x', boolG, () => lamG('_y', boolG, () => lamG('_f', unitG, () => tt)));
  const map1Ty = (m0: Term): Term =>
    piG('x', boolG, (x) => piG('y', boolG, (y) => arrG(cat1Hom(IB, x, y), cat1Hom(T1, appG(m0, x), appG(m0, y)))));
  const idLawTy = piG('x', boolG, () => eqG(unitG, tt, tt));
  const compLawTy = piG('x', boolG, () =>
    piG('y', boolG, () => piG('z', boolG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt))))),
  );
  return pairG(
    'map0',
    arrG(boolG, unitG),
    (m0) => sigmaG('map1', map1Ty(m0), () => prodG(idLawTy, compLawTy)),
    map0,
    pairG(
      'map1',
      map1Ty(map0),
      () => prodG(idLawTy, compLawTy),
      map1,
      pairNonDepG(
        idLawTy,
        compLawTy,
        lamG('_x', boolG, () => refl(unitG, tt)),
        lamG('_x', boolG, () => lamG('_y', boolG, () => lamG('_z', boolG, () => lamG('_g', unitG, () => lamG('_f', unitG, () => refl(unitG, tt)))))),
      ),
    ),
  );
})();

export const indiscreteBoolRezkCompletionTy: Term = isRezkWeakEquiv1G(
  globalRef('SIP.IndiscreteBoolCat1'),
  globalRef('SIP.TerminalCat1'),
  globalRef('SIP.indiscreteBoolRezkFunctor'),
);

export const indiscreteBoolRezkCompletionProof: Term = (() => {
  const IB = globalRef('SIP.IndiscreteBoolCat1');
  const T1 = globalRef('SIP.TerminalCat1');
  const Q = globalRef('SIP.indiscreteBoolRezkFunctor');
  const ff = lamG('_x', boolG, () =>
    lamG('_y', boolG, () =>
      pairG(
        'inv',
        arrG(unitG, unitG),
        (g) =>
          prodG(
            piG('f', unitG, () => eqG(unitG, appG(g, tt), tt)),
            piG('h', unitG, () => eqG(unitG, tt, tt)),
          ),
        lamG('_h', unitG, () => tt),
        pairNonDepG(
          piG('f', unitG, () => eqG(unitG, tt, tt)),
          piG('h', unitG, () => eqG(unitG, tt, tt)),
          lamG('_f', unitG, () => refl(unitG, tt)),
          lamG('_h', unitG, () => refl(unitG, tt)),
        ),
      ),
    ),
  );
  const essSurj = lamG('d', unitG, (d) =>
    pairG(
      'c',
      boolG,
      (c) => iso1G(T1, functor1Map0(Q, c), d),
      boolFalse,
      idIso1(T1, tt),
    ),
  );
  return pairNonDepG(isFullyFaithful1G(IB, T1, Q), isSplitEssSurj1G(IB, T1, Q), ff, essSurj);
})();

// ============================================================================
// 5. Global Registration & `Cat.UnivalentSIP` Module Installer
// ============================================================================

let cachedUnivalentSipGlobals: GlobalEnv | undefined;

export function ensureUnivalentSipGlobals(globals?: GlobalEnv): GlobalEnv {
  if (!globals && cachedUnivalentSipGlobals) {
    return cachedUnivalentSipGlobals;
  }
  let g = ensureGeometryGlobals(globals);
  if (g.has('SIP.indiscrete_bool_rezk_completion')) {
    return g;
  }
  const { isUnitElemIsPropTy, isUnitElemIsPropProof } =
    // eslint-disable-next-line @typescript-eslint/no-require-imports
    require('./schemes_projective_line') as typeof import('./schemes_projective_line');

  g = declareTheorem(g, 'SIP.__prodOfPropIsProp', prodOfPropIsPropGlobalTy, prodOfPropIsPropGlobalProof);
  g = declareTheorem(g, 'SIP.unit_is_set', unitIsSetTy, unitIsSetProof);
  g = declareDef(g, 'SIP.__symEquiv', symTypeEquivTy, symTypeEquivDefFn);
  g = declareDef(g, 'SIP.__compEquiv', compTypeEquivTy, compTypeEquivDefFn);
  g = declareTheorem(g, 'SIP.__homotopyLeft', isEquivHomotopyTransferLeftTy, isEquivHomotopyTransferLeftProof);
  g = declareTheorem(g, 'SIP.__homotopyRight', isEquivHomotopyTransferRightTy, isEquivHomotopyTransferRightProof);
  g = declareDef(g, 'SIP.__sigmaEqEquiv', sigmaEqEquivTy, sigmaEqEquivDefFn);
  g = declareDef(g, 'SIP.__sigmaFibEquiv', sigmaFibEquivTy, sigmaFibEquivDefFn);
  g = declareDef(g, 'SIP.__sigmaSubtypeBaseEquiv', sigmaSubtypeBaseEquivTy, sigmaSubtypeBaseEquivDefFn);

  g = declareDef(g, 'SIP.IsStrictObjCat1', arrG(cat1G, grpdU(0)), isStrictObjCat1DefFn);
  g = declareDef(
    g,
    'SIP.idToIso1',
    piG('C', cat1G, (C) =>
      piG('x', cat1Obj(C), (x) => piG('y', cat1Obj(C), (y) => arrG(eqG(cat1Obj(C), x, y), iso1G(C, x, y)))),
    ),
    idToIso1DefFn,
  );
  g = declareDef(g, 'SIP.IsUnivalentCat1', arrG(cat1G, grpdU(0)), isUnivalentCat1DefFn);
  g = declareDef(g, 'SIP.IsGauntCat1', arrG(cat1G, grpdU(0)), isGauntCat1DefFn);
  g = declareTheorem(g, 'SIP.__iso1InvIsProp', iso1InvIsPropTy, iso1InvIsPropProof);
  g = declareTheorem(g, 'SIP.__iso1EqByTo', iso1EqByToTy, iso1EqByToProof);
  g = declareTheorem(g, 'SIP.gaunt_cat1_iso_is_prop', gauntCat1IsoIsPropTy, gauntCat1IsoIsPropProof);
  g = declareDef(g, 'SIP.posetToCat1', arrG(poset1G, cat1G), posetToCat1DefFn);
  g = declareTheorem(g, 'SIP.discrete_poset_is_gaunt', discretePosetIsGauntTy, discretePosetIsGauntProof);

  g = declareDef(g, 'SIP.BZ2', cat1G, bz2Cat1Def);
  g = declareDef(g, 'SIP.bz2FlipIso', iso1G(globalRef('SIP.BZ2'), tt, tt), bz2FlipIsoDef);
  g = declareTheorem(g, 'SIP.bz2_is_strict_obj', bz2StrictObjTy, bz2StrictObjProof);
  g = declareTheorem(g, 'SIP.bz2_not_univalent', bz2NotUnivalentCat1Ty, bz2NotUnivalentCat1Proof);

  g = declareDef(g, 'SIP.PathCat1', arrG(grpdU(0), cat1G), pathCat1DefFn);
  g = declareTheorem(g, 'SIP.path_cat1_is_univalent', pathCat1IsUnivalentTy, pathCat1IsUnivalentProof);
  g = declareDef(g, 'SIP.DaggerCat1', grpdU(1), daggerCat1G);
  g = declareDef(
    g,
    'SIP.IsUnivalentDaggerCat1',
    arrG(daggerCat1G, grpdU(0)),
    lamG('D', daggerCat1G, (D) => isUnivalentDaggerCat1G(D)),
  );
  g = declareDef(g, 'SIP.unitaryToIso1', unitaryToIso1Ty, unitaryToIso1DefFn);
  g = declareDef(g, 'SIP.PathDaggerCat1', arrG(grpdU(0), daggerCat1G), pathDaggerCat1DefFn);
  g = declareTheorem(g, 'SIP.path_dagger_cat1_is_univalent', pathDaggerCat1IsUnivalentTy, pathDaggerCat1IsUnivalentProof);

  g = declareTheorem(
    g,
    'SIP.antisym_gives_standard_structure',
    antisymGivesStandardStructureTy,
    antisymGivesStandardStructureProof,
  );
  g = declareTheorem(g, 'SIP.__strIdLeft', strIdLeftLawTy, strIdLeftLawProof);
  g = declareTheorem(g, 'SIP.__strIdRight', strIdRightLawTy, strIdRightLawProof);
  g = declareTheorem(g, 'SIP.__strAssoc', strAssocLawTy, strAssocLawProof);
  g = declareDef(g, 'SIP.StructuredCat1', structuredCat1Ty, structuredCat1DefFn);
  g = declareTheorem(g, 'SIP.structured_cat1_is_set', structuredCat1IsSetCatTy, structuredCat1IsSetCatProof);
  g = declareDef(g, 'SIP.__strIsoPackEquiv', strIsoPackEquivTy, strIsoPackEquivDefFn);
  g = declareDef(g, 'SIP.__sipTotalEquiv', sipTotalEquivTy, sipTotalEquivDefFn);
  g = declareTheorem(g, 'SIP.sip_univalent_cat1', sipUnivalentCat1Ty, sipUnivalentCat1Proof);

  g = declareDef(g, 'SIP.SetCat1', cat1LargeG, setCat1Def);
  g = declareTheorem(g, 'SIP.set_cat1_is_set', setCat1IsSetCatTy, setCat1IsSetCatProof);
  g = declareTheorem(g, 'SIP.__commRingLawsIsProp', commRingLawsIsPropTy, commRingLawsIsPropProof);
  g = declareTheorem(g, 'SIP.__commRingOpsIsSet', commRingOpsIsSetTy, commRingOpsIsSetProof);
  g = declareTheorem(g, 'SIP.__ringHomPreservesZeroAndNeg', ringHomPreservesZeroAndNegTy, ringHomPreservesZeroAndNegProof);
  g = declareTheorem(g, 'SIP.__commRingHProp', commRingHPropTy, commRingHPropProof);
  g = declareDef(g, 'SIP.CommRingStructure', structureData1Ty(globalRef('SIP.SetCat1')), commRingStructureDef);
  g = declareTheorem(g, 'SIP.comm_ring_is_standard_structure', commRingIsStandardStructureTy, commRingIsStandardStructureProof);
  g = declareDef(g, 'SIP.CommRingCat1', cat1LargeG, commRingCat1Def);
  g = declareTheorem(g, 'SIP.comm_ring_cat1_is_univalent', commRingCat1IsUnivalentTy, commRingCat1IsUnivalentProof);
  g = declareTheorem(g, 'SIP.__isUnitElemIsProp', isUnitElemIsPropTy, isUnitElemIsPropProof);
  g = declareTheorem(g, 'SIP.comm_ring_iso_equiv_eq', commRingIsoEquivEqTy, commRingIsoEquivEqProof);
  g = declareTheorem(g, 'SIP.comm_ring_sip_transport_unit', commRingSipTransportUnitTy, commRingSipTransportUnitProof);

  g = declareTheorem(g, 'SIP.rezk_completion_iso_equiv_obj_eq', rezkCompletionIsoEquivObjEqTy, rezkCompletionIsoEquivObjEqProof);
  g = declareDef(g, 'SIP.TerminalCat1', cat1G, terminalCat1Def);
  g = declareDef(g, 'SIP.IndiscreteBoolCat1', cat1G, indiscreteBoolCat1Def);
  g = declareTheorem(g, 'SIP.indiscrete_bool_not_univalent', indiscreteBoolNotUnivalentTy, indiscreteBoolNotUnivalentProof);
  g = declareTheorem(g, 'SIP.terminal_cat1_is_gaunt', terminalCat1IsGauntTy, terminalCat1IsGauntProof);
  g = declareDef(
    g,
    'SIP.indiscreteBoolRezkFunctor',
    functor1G(globalRef('SIP.IndiscreteBoolCat1'), globalRef('SIP.TerminalCat1')),
    indiscreteBoolRezkFunctorDef,
  );
  g = declareTheorem(
    g,
    'SIP.indiscrete_bool_rezk_completion',
    indiscreteBoolRezkCompletionTy,
    indiscreteBoolRezkCompletionProof,
  );

  if (!globals) {
    cachedUnivalentSipGlobals = g;
  }
  return g;
}

export function installUnivalentSipAndDagger(env: ElabEnv): ElabEnv {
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

  if (!env.tryGetDeclExact('SIP.unit_is_set')) {
    const { isUnitElemIsPropTy, isUnitElemIsPropProof } =
      // eslint-disable-next-line @typescript-eslint/no-require-imports
      require('./schemes_projective_line') as typeof import('./schemes_projective_line');

    thmCore('SIP.__prodOfPropIsProp', prodOfPropIsPropGlobalTy, prodOfPropIsPropGlobalProof);
    defCore('SIP.IsSet', arrG(grpdU(0), grpdU(0)), lamG('A', grpdU(0), (A) => isSetGrpdG(A)));
    thmCore('SIP.unit_is_set', unitIsSetTy, unitIsSetProof);
    defCore('SIP.__symEquiv', symTypeEquivTy, symTypeEquivDefFn);
    defCore('SIP.__compEquiv', compTypeEquivTy, compTypeEquivDefFn);
    thmCore('SIP.__homotopyLeft', isEquivHomotopyTransferLeftTy, isEquivHomotopyTransferLeftProof);
    thmCore('SIP.__homotopyRight', isEquivHomotopyTransferRightTy, isEquivHomotopyTransferRightProof);
    defCore('SIP.__sigmaEqEquiv', sigmaEqEquivTy, sigmaEqEquivDefFn);
    defCore('SIP.__sigmaFibEquiv', sigmaFibEquivTy, sigmaFibEquivDefFn);
    defCore('SIP.__sigmaSubtypeBaseEquiv', sigmaSubtypeBaseEquivTy, sigmaSubtypeBaseEquivDefFn);

    defCore('SIP.IsStrictObjCat1', arrG(cat1G, grpdU(0)), isStrictObjCat1DefFn);
    defCore(
      'SIP.idToIso1',
      piG('C', cat1G, (C) =>
        piG('x', cat1Obj(C), (x) => piG('y', cat1Obj(C), (y) => arrG(eqG(cat1Obj(C), x, y), iso1G(C, x, y)))),
      ),
      idToIso1DefFn,
    );
    defCore('SIP.IsUnivalentCat1', arrG(cat1G, grpdU(0)), isUnivalentCat1DefFn);
    defCore('SIP.IsGauntCat1', arrG(cat1G, grpdU(0)), isGauntCat1DefFn);
    thmCore('SIP.__iso1InvIsProp', iso1InvIsPropTy, iso1InvIsPropProof);
    thmCore('SIP.__iso1EqByTo', iso1EqByToTy, iso1EqByToProof);
    thmCore('SIP.gaunt_cat1_iso_is_prop', gauntCat1IsoIsPropTy, gauntCat1IsoIsPropProof);
    defCore('SIP.posetToCat1', arrG(poset1G, cat1G), posetToCat1DefFn);
    thmCore('SIP.discrete_poset_is_gaunt', discretePosetIsGauntTy, discretePosetIsGauntProof);

    defCore('SIP.BZ2', cat1G, bz2Cat1Def);
    defCore('SIP.bz2FlipIso', iso1G(globalRef('SIP.BZ2'), tt, tt), bz2FlipIsoDef);
    thmCore('SIP.bz2_is_strict_obj', bz2StrictObjTy, bz2StrictObjProof);
    thmCore('SIP.bz2_not_univalent', bz2NotUnivalentCat1Ty, bz2NotUnivalentCat1Proof);

    defCore('SIP.PathCat1', arrG(grpdU(0), cat1G), pathCat1DefFn);
    thmCore('SIP.path_cat1_is_univalent', pathCat1IsUnivalentTy, pathCat1IsUnivalentProof);
    defCore('SIP.DaggerCat1', grpdU(1), daggerCat1G);
    defCore(
      'SIP.IsUnivalentDaggerCat1',
      arrG(daggerCat1G, grpdU(0)),
      lamG('D', daggerCat1G, (D) => isUnivalentDaggerCat1G(D)),
    );
    defCore('SIP.unitaryToIso1', unitaryToIso1Ty, unitaryToIso1DefFn);
    defCore('SIP.PathDaggerCat1', arrG(grpdU(0), daggerCat1G), pathDaggerCat1DefFn);
    thmCore('SIP.path_dagger_cat1_is_univalent', pathDaggerCat1IsUnivalentTy, pathDaggerCat1IsUnivalentProof);

    thmCore(
      'SIP.antisym_gives_standard_structure',
      antisymGivesStandardStructureTy,
      antisymGivesStandardStructureProof,
    );
    thmCore('SIP.__strIdLeft', strIdLeftLawTy, strIdLeftLawProof);
    thmCore('SIP.__strIdRight', strIdRightLawTy, strIdRightLawProof);
    thmCore('SIP.__strAssoc', strAssocLawTy, strAssocLawProof);
    defCore('SIP.StructuredCat1', structuredCat1Ty, structuredCat1DefFn);
    thmCore('SIP.structured_cat1_is_set', structuredCat1IsSetCatTy, structuredCat1IsSetCatProof);
    defCore('SIP.__strIsoPackEquiv', strIsoPackEquivTy, strIsoPackEquivDefFn);
    defCore('SIP.__sipTotalEquiv', sipTotalEquivTy, sipTotalEquivDefFn);
    thmCore('SIP.sip_univalent_cat1', sipUnivalentCat1Ty, sipUnivalentCat1Proof);

    defCore('SIP.SetCat1', cat1LargeG, setCat1Def);
    thmCore('SIP.set_cat1_is_set', setCat1IsSetCatTy, setCat1IsSetCatProof);
    thmCore('SIP.__commRingLawsIsProp', commRingLawsIsPropTy, commRingLawsIsPropProof);
    thmCore('SIP.__commRingOpsIsSet', commRingOpsIsSetTy, commRingOpsIsSetProof);
    thmCore(
      'SIP.__ringHomPreservesZeroAndNeg',
      ringHomPreservesZeroAndNegTy,
      ringHomPreservesZeroAndNegProof,
    );
    thmCore('SIP.__commRingHProp', commRingHPropTy, commRingHPropProof);
    defCore(
      'SIP.CommRingStructure',
      structureData1Ty(globalRef('SIP.SetCat1')),
      commRingStructureDef,
    );
    thmCore(
      'SIP.comm_ring_is_standard_structure',
      commRingIsStandardStructureTy,
      commRingIsStandardStructureProof,
    );
    defCore('SIP.CommRingCat1', cat1LargeG, commRingCat1Def);
    thmCore(
      'SIP.comm_ring_cat1_is_univalent',
      commRingCat1IsUnivalentTy,
      commRingCat1IsUnivalentProof,
    );
    thmCore('SIP.__isUnitElemIsProp', isUnitElemIsPropTy, isUnitElemIsPropProof);
    thmCore('SIP.comm_ring_iso_equiv_eq', commRingIsoEquivEqTy, commRingIsoEquivEqProof);
    thmCore(
      'SIP.comm_ring_sip_transport_unit',
      commRingSipTransportUnitTy,
      commRingSipTransportUnitProof,
    );

    thmCore(
      'SIP.rezk_completion_iso_equiv_obj_eq',
      rezkCompletionIsoEquivObjEqTy,
      rezkCompletionIsoEquivObjEqProof,
    );
    defCore('SIP.TerminalCat1', cat1G, terminalCat1Def);
    defCore('SIP.IndiscreteBoolCat1', cat1G, indiscreteBoolCat1Def);
    thmCore(
      'SIP.indiscrete_bool_not_univalent',
      indiscreteBoolNotUnivalentTy,
      indiscreteBoolNotUnivalentProof,
    );
    thmCore('SIP.terminal_cat1_is_gaunt', terminalCat1IsGauntTy, terminalCat1IsGauntProof);
    defCore(
      'SIP.indiscreteBoolRezkFunctor',
      functor1G(globalRef('SIP.IndiscreteBoolCat1'), globalRef('SIP.TerminalCat1')),
      indiscreteBoolRezkFunctorDef,
    );
    thmCore(
      'SIP.indiscrete_bool_rezk_completion',
      indiscreteBoolRezkCompletionTy,
      indiscreteBoolRezkCompletionProof,
    );
  }

  void circleBase;
  void circleG;
  void circleIsGroupoid;
  void circleLoop;
  void commRingAdd;
  void commRingMul;
  void commRingOne;
  void commRingZero;
  void emptyExFalso;
  void boolIsSetProof;
  void natG;
  void natIsSetProof;
  void pathLeftInvCancel;
  void pathRightInvCancel;
  return env;
}
