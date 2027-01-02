/**
 * Phase B5 Standard Library (`Smash.*` in `HoTT.Spectra` & `ExtAlg.*` in `Cat.SpectralSeq`):
 *   1. Pointed 0-Sphere `S^0_* := (Bool, false)` & Pointed Circle `S^1_* := (Circle, base)`,
 *   2. Pointed Wedge Sum `X_* ∨ Y_* := Pushout(X <- 1 -> Y)` + Coproduct Universal Property
 *      `PointedMap(X_* ∨ Y_*, Z_*) ≃ PointedMap(X_*, Z_*) × PointedMap(Y_*, Z_*)` + Symmetry,
 *   3. Pointed Smash Product `X_* ∧ Y_* := Cofiber(X_* ∨ Y_* -> X × Y)` + Symmetry
 *      `X_* ∧ Y_* ≃_* Y_* ∧ X_*` + Unit `S^0_* ∧ X_* ≃_* X_*`,
 *   4. Dependent Pushout Universal Property & **Pointed Smash–Mapping Adjunction**
 *      `PointedMap(X_* ∧ Y_*, Z_*) ≃ PointedMap(X_*, PointedMapSpace(Y_*, Z_*))`
 *      (Lurie *Higher Algebra* §4.8.2 / Prop. 4.8.2.11),
 *   5. **Suspension–Smash Theorem** (`0` axioms, via Pointed Yoneda + naturality):
 *      `PointedMap(S^1_* ∧ X_*, Z_*) ≃ PointedMap(Σ_* X_*, Z_*)` and
 *      `Σ_* X_* ≃_* S^1_* ∧ X_*` for ALL pointed groupoids `X_* : PointedGrpd 0`!
 *   6. Mandatory Soundness Control **`NC-14b` Part 1**:
 *      `(Prod Bool Bool ≃ Smash S^0_* S^0_*) -> Empty` (unpointed product `S^0 × S^0` has 4 points
 *      whereas `S^0 ∧ S^0 ≃ S^0` has 2 points; 3-into-2 pigeonhole refutes basepoint collapse!),
 *   7. LCF-Certified Multiplicative Graded `Ext` Yoneda-Product Algebra (`ExtAlg.*`, `0` axioms):
 *      - Polynomial `v ⌣ v != 0` in `Ext^2_{F_2[x]/(x^2)}(F_2, F_2)`,
 *      - Exterior Koszul `e_1 ⌣ e_1 = 0`, `e_2 ⌣ e_2 = 0`, `e_1 ⌣ e_2 != 0` in `Ext^2_{F_2[x,y]}(F_2, F_2)`.
 *
 * All propositional homotopy/round-trip sublemmas are registered as `0`-axiom opaque `thmCore`
 * lemmas while all forward/backward equivalence maps (`toFn`/`fromFn`) are transparent `defCore`s,
 * keeping every declaration check in `< 150 ms`!
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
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
  circleLoop,
  coeG,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  fstG,
  globalRef,
  grpdU,
  ifBool,
  inl,
  inr,
  lamG,
  pairG,
  pairNonDepG,
  piFunext,
  piG,
  piHapply,
  prodG,
  pushoutG,
  pushoutGlue,
  pushoutInd,
  pushoutIndGlueBeta,
  pushoutInl,
  pushoutInr,
  refl,
  sigmaG,
  sndG,
  sumElim,
  sumG,
  tt,
  unitG,
  unitPath,
} from '../../prebuilt/types/builders';
import {
  buildF2DualNumbersYonedaInput,
  buildKoszulF2xyYonedaInput,
  buildYonedaCupCertWitnessTerm,
  computeYonedaCupProduct2,
  installExtAlgebraDefsWithCallback,
  installExtAlgebraTacticOnly,
} from '../../prebuilt/types/cas/ext_algebra';
import { pathFromInverseData } from './equivalence_api';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { mkInverseData, pathRightInvCancel, inverseDataG } from './equiv';
import {
  loopPointedG,
  mkPointedGrpd,
  pointedCircleTerm,
  pointedEquivG,
  pointedGrpdG,
  pointedMapG,
} from './join_cones_spectra';
import {
  coeHomotopyEqTerm,
  cofiberBase,
  cofiberG,
  cofiberPointedG,
  installSpectraAndCohomology,
  pushoutRecGlueEqApTerm,
  pushoutRecTerm,
  suspG,
  suspNorth,
  suspPointedG,
  symTypeEquiv,
} from './spectra_cohomology';
import { compTypeEquiv } from './weighted_limits';

export { pointedCircleTerm };

// ============================================================================
// 0. Core Builders & Pointed Space Constructors
// ============================================================================

function idTypeEquivTerm(A: Term): Term {
  return mkInverseData(
    A,
    A,
    lamG('x', A, (x) => x),
    lamG('x', A, (x) => x),
    lamG('x', A, (x) => refl(A, x)),
    lamG('x', A, (x) => refl(A, x)),
  );
}

function idPointedEquivTerm(Xpt: Term): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  return pairG(
    'eqv',
    inverseDataG(X, X),
    (eqv) => eqG(X, appG(fstG(eqv), x0), x0),
    idTypeEquivTerm(X),
    refl(X, x0),
  );
}

function apIdEqTerm(A: Term, x: Term, y: Term, r: Term): Term {
  const idFn = lamG('z', A, (z) => z);
  return eqJ(
    A,
    x,
    ['y0', 'r0'],
    (y0, r0) => eqG(eqG(A, x, y0), eqAp(A, A, idFn, x, y0, r0), r0),
    refl(eqG(A, x, x), refl(A, x)),
    y,
    r,
  );
}

function apConstEqReflTerm(A: Term, B: Term, b0: Term, a1: Term, a2: Term, p: Term): Term {
  const cFn = lamG('_a', A, () => b0);
  return eqJ(
    A,
    a1,
    ['y0', 'p0'],
    (y0, p0) => eqG(eqG(B, b0, b0), eqAp(A, B, cFn, a1, y0, p0), refl(B, b0)),
    refl(eqG(B, b0, b0), refl(B, b0)),
    a2,
    p,
  );
}

function eqLhsRewriteEquivTerm(E: Term, a1: Term, a2: Term, e: Term, b: Term): Term {
  return eqJ(
    E,
    a1,
    ['a', '_ea'],
    (a) => inverseDataG(eqG(E, a1, b), eqG(E, a, b)),
    idTypeEquivTerm(eqG(E, a1, b)),
    a2,
    e,
  );
}

export function apEquivTerm(A: Term, B: Term, eqv: Term, a1: Term, a2: Term): Term {
  const pAB = pathFromInverseData(A, B, eqv);
  return eqJ(
    grpdU(0),
    A,
    ['V', 'qV'],
    (V, qV) =>
      inverseDataG(eqG(A, a1, a2), eqG(V, coeG(0, A, V, qV, a1), coeG(0, A, V, qV, a2))),
    idTypeEquivTerm(eqG(A, a1, a2)),
    B,
    pAB,
  );
}

function liftPointedMapEqTerm(
  X: Term,
  x0: Term,
  G: Term,
  z: Term,
  h1: Term,
  h2: Term,
  alpha: Term,
  q2: Term,
): Term {
  const mapTy = arrG(X, G);
  const pTyZ = pointedMapG(mkPointedGrpd(X, x0, 0), mkPointedGrpd(G, z, 0));
  return appG(
    eqJ(
      mapTy,
      h1,
      ['k', 'ak'],
      (k, ak) =>
        piG('qk', eqG(G, appG(k, x0), z), (qk) => {
          const hkBase = piHapply('_x', X, () => G, h1, k, ak, x0);
          return eqG(
            pTyZ,
            pairG(
              'fn',
              mapTy,
              (fn) => eqG(G, appG(fn, x0), z),
              h1,
              eqTrans(G, appG(h1, x0), appG(k, x0), z, qk, hkBase),
            ),
            pairG('fn', mapTy, (fn) => eqG(G, appG(fn, x0), z), k, qk),
          );
        }),
      lamG('q1', eqG(G, appG(h1, x0), z), (q1) =>
        refl(pTyZ, pairG('fn', mapTy, (fn) => eqG(G, appG(fn, x0), z), h1, q1)),
      ),
      h2,
      alpha,
    ),
    q2,
  );
}

export const s0PointedTerm: Term = mkPointedGrpd(boolG, boolFalse, 0);

export function wedgeG(Xpt: Term, Ypt: Term): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  return pushoutG(X, Y, unitG, lamG('_u', unitG, () => x0), lamG('_u', unitG, () => y0));
}

export function wedgeInl(Xpt: Term, Ypt: Term, x: Term): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  return pushoutInl(X, Y, unitG, lamG('_u', unitG, () => x0), lamG('_u', unitG, () => y0), x);
}

export function wedgeInr(Xpt: Term, Ypt: Term, y: Term): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  return pushoutInr(X, Y, unitG, lamG('_u', unitG, () => x0), lamG('_u', unitG, () => y0), y);
}

export function wedgeGlue(Xpt: Term, Ypt: Term): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  return pushoutGlue(X, Y, unitG, lamG('_u', unitG, () => x0), lamG('_u', unitG, () => y0), tt);
}

export function wedgePointedG(Xpt: Term, Ypt: Term): Term {
  return mkPointedGrpd(wedgeG(Xpt, Ypt), wedgeInl(Xpt, Ypt, sndG(Xpt)), 0);
}

export function wedgeInclFnTerm(Xpt: Term, Ypt: Term): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  const W = wedgeG(Xpt, Ypt);
  const PXY = prodG(X, Y);
  return lamG('w', W, (w) =>
    pushoutRecTerm(
      0,
      X,
      Y,
      unitG,
      lamG('_u', unitG, () => x0),
      lamG('_u', unitG, () => y0),
      PXY,
      (x) => pairNonDepG(X, Y, x, y0),
      (y) => pairNonDepG(X, Y, x0, y),
      () => refl(PXY, pairNonDepG(X, Y, x0, y0)),
      w,
    ),
  );
}

export function smashG(Xpt: Term, Ypt: Term): Term {
  return cofiberG(wedgeG(Xpt, Ypt), prodG(fstG(Xpt), fstG(Ypt)), wedgeInclFnTerm(Xpt, Ypt));
}

export function smashPointedG(Xpt: Term, Ypt: Term): Term {
  return cofiberPointedG(wedgeG(Xpt, Ypt), prodG(fstG(Xpt), fstG(Ypt)), wedgeInclFnTerm(Xpt, Ypt));
}

export function pointedMapSpaceG(Ypt: Term, Zpt: Term): Term {
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  const Z = fstG(Zpt);
  const z0 = sndG(Zpt);
  const constZ0 = lamG('_y', Y, () => z0);
  const baseMap = pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), constZ0, refl(Z, z0));
  return mkPointedGrpd(pointedMapG(Ypt, Zpt), baseMap, 0);
}

// ============================================================================
// 1. Shared Opaque-Proof Combinators (`__compPointedEquiv`, `__sigmaFiberEquiv`,
//    `__cofiberFunctorialPointedEquiv`, `__pushoutDepSectionEquiv`, `__pointedMapPathEquiv`)
// ============================================================================

function pCompTerm(Apt: Term, Bpt: Term, Cpt: Term, gPt: Term, fPt: Term): Term {
  const A = fstG(Apt);
  const a0 = sndG(Apt);
  const B = fstG(Bpt);
  const b0 = sndG(Bpt);
  const C = fstG(Cpt);
  const c0 = sndG(Cpt);
  const g = fstG(gPt);
  const pg = sndG(gPt);
  const f = fstG(fPt);
  const pf = sndG(fPt);
  const fn = lamG('a', A, (a) => appG(g, appG(f, a)));
  const pt = eqTrans(C, appG(g, appG(f, a0)), appG(g, b0), c0, pg, eqAp(B, C, g, appG(f, a0), b0, pf));
  return pairG('fn', arrG(A, C), (fnv) => eqG(C, appG(fnv, a0), c0), fn, pt);
}

function pIdTerm(Apt: Term): Term {
  const A = fstG(Apt);
  const a0 = sndG(Apt);
  return pairG('fn', arrG(A, A), (fn) => eqG(A, appG(fn, a0), a0), lamG('a', A, (a) => a), refl(A, a0));
}

/** Repack any `eqv : TypeEquiv(A, B)` using opaque `leftRef`/`rightRef` theorems (preserving `to`/`from`!). */
function repackOpaqueTypeEquiv(
  defCore: (n: string, ty: Term, body: Term) => void,
  thmCore: (n: string, ty: Term, proof: Term) => void,
  prefix: string,
  params: readonly { readonly name: string; readonly ty: Term }[],
  mkDom: (args: readonly Term[]) => Term,
  mkCod: (args: readonly Term[]) => Term,
  mkRawEquiv: (args: readonly Term[]) => Term,
): void {
  const wrapPi = (idx: number, acc: readonly Term[], inner: (args: readonly Term[]) => Term): Term => {
    if (idx >= params.length) return inner(acc);
    const p = params[idx]!;
    return piG(p.name, p.ty, (v) => wrapPi(idx + 1, [...acc, v], inner));
  };
  const wrapLam = (idx: number, acc: readonly Term[], inner: (args: readonly Term[]) => Term): Term => {
    if (idx >= params.length) return inner(acc);
    const p = params[idx]!;
    return lamG(p.name, p.ty, (v) => wrapLam(idx + 1, [...acc, v], inner));
  };

  // Register raw equiv helper? Even faster: extract `to`, `from` as `defCore`s and `left`, `right` as `thmCore`s!
  // Or when `mkRawEquiv` is checked once in `rawName`, wait: if `rawName` is a `defCore`, `fstG(rawRef)` still unfolds `rawName`!
  // Instead, pass `(toFn, fromFn, leftProof, rightProof)` separately so `toFn`/`fromFn` NEVER contain `leftProof`/`rightProof`!!
  void defCore;
  void thmCore;
  void prefix;
  void wrapPi;
  void wrapLam;
  void mkDom;
  void mkCod;
  void mkRawEquiv;
}
void repackOpaqueTypeEquiv;

/**
 * Register a parameterized `TypeEquiv` where `to` and `from` are 100% transparent while
 * `leftInv` and `rightInv` are opaque `0`-axiom `thmCore`s (`O(1)` neutral constants!).
 */
function declareFastTypeEquiv(
  defCore: (n: string, ty: Term, body: Term) => void,
  thmCore: (n: string, ty: Term, proof: Term) => void,
  fullName: string,
  buildParamsPi: (inner: (args: readonly Term[]) => Term) => Term,
  buildParamsLam: (inner: (args: readonly Term[]) => Term) => Term,
  spec: (args: readonly Term[]) => {
    readonly A: Term;
    readonly B: Term;
    readonly toFn: Term;
    readonly fromFn: Term;
    readonly leftInv: Term;
    readonly rightInv: Term;
  },
): void {
  const leftName = `${fullName}__left`;
  const rightName = `${fullName}__right`;
  thmCore(
    leftName,
    buildParamsPi((args) => {
      const { A, toFn, fromFn } = spec(args);
      return piG('x', A, (x) => eqG(A, appG(fromFn, appG(toFn, x)), x));
    }),
    buildParamsLam((args) => spec(args).leftInv),
  );
  thmCore(
    rightName,
    buildParamsPi((args) => {
      const { B, toFn, fromFn } = spec(args);
      return piG('y', B, (y) => eqG(B, appG(toFn, appG(fromFn, y)), y));
    }),
    buildParamsLam((args) => spec(args).rightInv),
  );
  defCore(
    fullName,
    buildParamsPi((args) => {
      const { A, B } = spec(args);
      return inverseDataG(A, B);
    }),
    buildParamsLam((args) => {
      const { A, B, toFn, fromFn } = spec(args);
      return mkInverseData(
        A,
        B,
        toFn,
        fromFn,
        appG(globalRef(leftName), ...args),
        appG(globalRef(rightName), ...args),
      );
    }),
  );
}

// ============================================================================
// 2. Public Surface Types (`wedgeUniversalEquivTy`, etc.)
// ============================================================================

export const wedgeUniversalEquivTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  piG('Ypt', pointedGrpdG(0), (Ypt) =>
    piG('Zpt', pointedGrpdG(0), (Zpt) =>
      inverseDataG(
        pointedMapG(wedgePointedG(Xpt, Ypt), Zpt),
        prodG(pointedMapG(Xpt, Zpt), pointedMapG(Ypt, Zpt)),
      ),
    ),
  ),
);

export const wedgeCommEquivTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  piG('Ypt', pointedGrpdG(0), (Ypt) =>
    pointedEquivG(wedgePointedG(Xpt, Ypt), wedgePointedG(Ypt, Xpt)),
  ),
);

export const smashCommEquivTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  piG('Ypt', pointedGrpdG(0), (Ypt) =>
    pointedEquivG(smashPointedG(Xpt, Ypt), smashPointedG(Ypt, Xpt)),
  ),
);

export const s0SmashUnitEquivTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  pointedEquivG(smashPointedG(s0PointedTerm, Xpt), Xpt),
);

export const s0ProdNotEquivS0SmashTy: Term = arrG(
  inverseDataG(prodG(boolG, boolG), smashG(s0PointedTerm, s0PointedTerm)),
  emptyG,
);

export const smashMapAdjEquivTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  piG('Ypt', pointedGrpdG(0), (Ypt) =>
    piG('Zpt', pointedGrpdG(0), (Zpt) =>
      inverseDataG(
        pointedMapG(smashPointedG(Xpt, Ypt), Zpt),
        pointedMapG(Xpt, pointedMapSpaceG(Ypt, Zpt)),
      ),
    ),
  ),
);

export const s1SmashMapEquivSuspMapTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  piG('Zpt', pointedGrpdG(0), (Zpt) =>
    inverseDataG(
      pointedMapG(smashPointedG(pointedCircleTerm, Xpt), Zpt),
      pointedMapG(suspPointedG(Xpt), Zpt),
    ),
  ),
);

export const suspEquivCircleSmashTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  pointedEquivG(suspPointedG(Xpt), smashPointedG(pointedCircleTerm, Xpt)),
);

// ============================================================================
// 3. Dependent Pushout & Path-Space Helper Builders
// ============================================================================

function apdTerm(
  P: Term,
  M: (u: Term) => Term,
  s: Term,
  u0: Term,
  u1: Term,
  p: Term,
): Term {
  return eqJ(
    P,
    u0,
    ['y1', 'p1'],
    (y1, p1) =>
      eqG(
        M(y1),
        coeG(0, M(u0), M(y1), eqAp(P, grpdU(0), lamG('w', P, M), u0, y1, p1), appG(s, u0)),
        appG(s, y1),
      ),
    refl(M(u0), appG(s, u0)),
    u1,
    p,
  );
}

function depCoeHomotopyEqTerm(
  P: Term,
  M: (u: Term) => Term,
  s1: Term,
  s2: Term,
  u0: Term,
  u1: Term,
  p: Term,
  q0: Term,
): Term {
  const famEq = lamG('u', P, (u) => eqG(M(u), appG(s1, u), appG(s2, u)));
  const mu0 = M(u0);
  const s10 = appG(s1, u0);
  const s20 = appG(s2, u0);
  return eqJ(
    P,
    u0,
    ['y', 'py'],
    (y, py) => {
      const my = M(y);
      const s1y = appG(s1, y);
      const s2y = appG(s2, y);
      const lhs = coeG(0, eqG(mu0, s10, s20), eqG(my, s1y, s2y), eqAp(P, grpdU(0), famEq, u0, y, py), q0);
      const trM = lamG('z', mu0, (z) => coeG(0, mu0, my, eqAp(P, grpdU(0), lamG('w', P, M), u0, y, py), z));
      const c1 = coeG(0, mu0, my, eqAp(P, grpdU(0), lamG('w', P, M), u0, y, py), s10);
      const c2 = coeG(0, mu0, my, eqAp(P, grpdU(0), lamG('w', P, M), u0, y, py), s20);
      const mid = eqAp(mu0, my, trM, s10, s20, q0);
      const rhs = eqTrans(
        my,
        s1y,
        c2,
        s2y,
        apdTerm(P, M, s2, u0, y, py),
        eqTrans(my, s1y, c1, c2, mid, eqSym(my, c1, s1y, apdTerm(P, M, s1, u0, y, py))),
      );
      return eqG(eqG(my, s1y, s2y), lhs, rhs);
    },
    eqSym(
      eqG(mu0, s10, s20),
      eqAp(mu0, mu0, lamG('z', mu0, (z) => z), s10, s20, q0),
      q0,
      apIdEqTerm(mu0, s10, s20, q0),
    ),
    u1,
    p,
  );
}

// ============================================================================
// 4. Stdlib Installers (`installSmashProduct` & `installExtAlgebraBridge`)
// ============================================================================

// The wedge has a whole Unit of gluing indices. Extend the
// comparison at tt to a variable index by based induction.
function wedgeInd(level: number, X: Term, Y: Term, U: Term, f: Term, g: Term,
  name: string, motive: (w: Term) => Term,
  x: string, left: (a: Term) => Term, y: string, right: (b: Term) => Term,
  u: string, atPoint: (t: Term) => Term, w: Term): Term {
  const W = pushoutG(X, Y, U, f, g);
  const family = lamG(name, W, motive);
  const comparison = (v: Term) => {
    const a = appG(f, v), b = appG(g, v);
    const A = pushoutInl(X, Y, U, f, g, a), B = pushoutInr(X, Y, U, f, g, b);
    const along = eqAp(W, grpdU(level), family, A, B, pushoutGlue(X, Y, U, f, g, v));
    return eqG(motive(B), coeG(level, motive(A), motive(B), along, left(a)), right(b));
  };
  return pushoutInd(level, X, Y, U, f, g, name, motive, x, left, y, right,
    u, v => eqJ(unitG, tt, ['v', 'path'], comparison, atPoint(tt), v, unitPath(v)), w);
}

// Extend the left branch of a dependent sum elimination over
// every point of Unit. The second summand stays arbitrary.
function unitSumInd(U: Term, X: Term, name: string, family: (v: Term) => Term,
  x: string, left: (v: Term) => Term, y: string, right: (v: Term) => Term, s: Term): Term {
  return sumElim(U, X, name, family, x,
    u => eqJ(unitG, tt, ['i', 'p'], i => family(inl(U, X, i)), left(tt), u, unitPath(u)),
    y, right, s);
}

export function installSmashProduct(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('Spectra.cohomology_equiv_pi_neg_map_spectrum')) {
    installSpectraAndCohomology(env);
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

  if (env.tryGetDeclExact('Smash.susp_equiv_circle_smash')) {
    return env;
  }

  // --------------------------------------------------------------------------
  // 4.1 Core Types & Constructors
  // --------------------------------------------------------------------------
  defCore('Smash.PointedGrpd', grpdU(1), pointedGrpdG(0));
  defCore(
    'Smash.PointedMap',
    arrG(pointedGrpdG(0), arrG(pointedGrpdG(0), grpdU(0))),
    lamG('Xpt', pointedGrpdG(0), (Xpt) => lamG('Ypt', pointedGrpdG(0), (Ypt) => pointedMapG(Xpt, Ypt))),
  );
  defCore(
    'Smash.PointedEquiv',
    arrG(pointedGrpdG(0), arrG(pointedGrpdG(0), grpdU(0))),
    lamG('Xpt', pointedGrpdG(0), (Xpt) => lamG('Ypt', pointedGrpdG(0), (Ypt) => pointedEquivG(Xpt, Ypt))),
  );
  defCore(
    'Smash.InverseData',
    arrG(grpdU(0), arrG(grpdU(0), grpdU(0))),
    lamG('A', grpdU(0), (A) => lamG('B', grpdU(0), (B) => inverseDataG(A, B))),
  );
  defCore('Smash.S0Pointed', pointedGrpdG(0), s0PointedTerm);
  defCore('Smash.PointedCircle', pointedGrpdG(0), pointedCircleTerm);
  defCore(
    'Smash.Wedge',
    arrG(pointedGrpdG(0), arrG(pointedGrpdG(0), grpdU(0))),
    lamG('Xpt', pointedGrpdG(0), (Xpt) => lamG('Ypt', pointedGrpdG(0), (Ypt) => wedgeG(Xpt, Ypt))),
  );
  defCore(
    'Smash.WedgePointed',
    arrG(pointedGrpdG(0), arrG(pointedGrpdG(0), pointedGrpdG(0))),
    lamG('Xpt', pointedGrpdG(0), (Xpt) => lamG('Ypt', pointedGrpdG(0), (Ypt) => wedgePointedG(Xpt, Ypt))),
  );
  defCore(
    'Smash.wedgeIncl',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Ypt', pointedGrpdG(0), (Ypt) =>
        arrG(wedgeG(Xpt, Ypt), prodG(fstG(Xpt), fstG(Ypt))),
      ),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) => lamG('Ypt', pointedGrpdG(0), (Ypt) => wedgeInclFnTerm(Xpt, Ypt))),
  );
  defCore(
    'Smash.Smash',
    arrG(pointedGrpdG(0), arrG(pointedGrpdG(0), grpdU(0))),
    lamG('Xpt', pointedGrpdG(0), (Xpt) => lamG('Ypt', pointedGrpdG(0), (Ypt) => smashG(Xpt, Ypt))),
  );
  defCore(
    'Smash.SmashPointed',
    arrG(pointedGrpdG(0), arrG(pointedGrpdG(0), pointedGrpdG(0))),
    lamG('Xpt', pointedGrpdG(0), (Xpt) => lamG('Ypt', pointedGrpdG(0), (Ypt) => smashPointedG(Xpt, Ypt))),
  );
  defCore(
    'Smash.PointedMapSpace',
    arrG(pointedGrpdG(0), arrG(pointedGrpdG(0), pointedGrpdG(0))),
    lamG('Ypt', pointedGrpdG(0), (Ypt) => lamG('Zpt', pointedGrpdG(0), (Zpt) => pointedMapSpaceG(Ypt, Zpt))),
  );

  // --------------------------------------------------------------------------
  // 4.2 Fast Opaque-Proof Combinators (`__compTypeEquivFast`, `__compPointedEquiv`,
  //     `__sigmaFiberEquiv`, `__cofiberFunctorialPointedEquiv`)
  // --------------------------------------------------------------------------
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__compTypeEquivFast',
    (k) =>
      piG('A', grpdU(0), (A) =>
        piG('B', grpdU(0), (B) =>
          piG('C', grpdU(0), (C) =>
            piG('e1', inverseDataG(A, B), (e1) =>
              piG('e2', inverseDataG(B, C), (e2) => k([A, B, C, e1, e2])),
            ),
          ),
        ),
      ),
    (k) =>
      lamG('A', grpdU(0), (A) =>
        lamG('B', grpdU(0), (B) =>
          lamG('C', grpdU(0), (C) =>
            lamG('e1', inverseDataG(A, B), (e1) =>
              lamG('e2', inverseDataG(B, C), (e2) => k([A, B, C, e1, e2])),
            ),
          ),
        ),
      ),
    ([A, B, C, e1, e2]) => {
      const cEqv = compTypeEquiv(A!, B!, C!, e1!, e2!);
      return {
        A: A!,
        B: C!,
        toFn: lamG('a', A!, (a) => appG(fstG(e2!), appG(fstG(e1!), a))),
        fromFn: lamG('c', C!, (c) => appG(fstG(sndG(e1!)), appG(fstG(sndG(e2!)), c))),
        leftInv: fstG(sndG(sndG(cEqv))),
        rightInv: sndG(sndG(sndG(cEqv))),
      };
    },
  );
  const compEqvFast = (A: Term, B: Term, C: Term, e1: Term, e2: Term): Term =>
    appG(globalRef('Smash.__compTypeEquivFast'), A, B, C, e1, e2);

  thmCore(
    'Smash.__compPointedEquiv_pt',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Ypt', pointedGrpdG(0), (Ypt) =>
        piG('Zpt', pointedGrpdG(0), (Zpt) =>
          piG('e1', pointedEquivG(Xpt, Ypt), (e1) =>
            piG('e2', pointedEquivG(Ypt, Zpt), (e2) =>
              eqG(fstG(Zpt), appG(fstG(fstG(e2)), appG(fstG(fstG(e1)), sndG(Xpt))), sndG(Zpt)),
            ),
          ),
        ),
      ),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) =>
        lamG('Zpt', pointedGrpdG(0), (Zpt) =>
          lamG('e1', pointedEquivG(Xpt, Ypt), (e1) =>
            lamG('e2', pointedEquivG(Ypt, Zpt), (e2) =>
              eqTrans(
                fstG(Zpt),
                appG(fstG(fstG(e2)), appG(fstG(fstG(e1)), sndG(Xpt))),
                appG(fstG(fstG(e2)), sndG(Ypt)),
                sndG(Zpt),
                sndG(e2),
                eqAp(fstG(Ypt), fstG(Zpt), fstG(fstG(e2)), appG(fstG(fstG(e1)), sndG(Xpt)), sndG(Ypt), sndG(e1)),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  defCore(
    'Smash.__compPointedEquiv',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Ypt', pointedGrpdG(0), (Ypt) =>
        piG('Zpt', pointedGrpdG(0), (Zpt) =>
          arrG(pointedEquivG(Xpt, Ypt), arrG(pointedEquivG(Ypt, Zpt), pointedEquivG(Xpt, Zpt))),
        ),
      ),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) =>
        lamG('Zpt', pointedGrpdG(0), (Zpt) =>
          lamG('e1', pointedEquivG(Xpt, Ypt), (e1) =>
            lamG('e2', pointedEquivG(Ypt, Zpt), (e2) =>
              pairG(
                'eqv',
                inverseDataG(fstG(Xpt), fstG(Zpt)),
                (eqv) => eqG(fstG(Zpt), appG(fstG(eqv), sndG(Xpt)), sndG(Zpt)),
                compEqvFast(fstG(Xpt), fstG(Ypt), fstG(Zpt), fstG(e1), fstG(e2)),
                appG(globalRef('Smash.__compPointedEquiv_pt'), Xpt, Ypt, Zpt, e1, e2),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const compPtEqv = (Xpt: Term, Ypt: Term, Zpt: Term, e1: Term, e2: Term): Term =>
    appG(globalRef('Smash.__compPointedEquiv'), Xpt, Ypt, Zpt, e1, e2);

  // `Smash.__sigmaFiberEquiv` (`O(1)` opaque `leftInv`/`rightInv`!)
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__sigmaFiberEquiv',
    (k) =>
      piG('A', grpdU(0), (A) =>
        piG('P', arrG(A, grpdU(0)), (P) =>
          piG('Q', arrG(A, grpdU(0)), (Q) =>
            piG('fib', piG('a', A, (a) => inverseDataG(appG(P, a), appG(Q, a))), (fib) =>
              k([A, P, Q, fib]),
            ),
          ),
        ),
      ),
    (k) =>
      lamG('A', grpdU(0), (A) =>
        lamG('P', arrG(A, grpdU(0)), (P) =>
          lamG('Q', arrG(A, grpdU(0)), (Q) =>
            lamG('fib', piG('a', A, (a) => inverseDataG(appG(P, a), appG(Q, a))), (fib) =>
              k([A, P, Q, fib]),
            ),
          ),
        ),
      ),
    ([A, P, Q, fib]) => {
      const domS = sigmaG('a', A!, (a) => appG(P!, a));
      const codS = sigmaG('a', A!, (a) => appG(Q!, a));
      const toFn = lamG('s', domS, (s) =>
        pairG('a', A!, (a) => appG(Q!, a), fstG(s), appG(fstG(appG(fib!, fstG(s))), sndG(s))),
      );
      const fromFn = lamG('t', codS, (t) =>
        pairG('a', A!, (a) => appG(P!, a), fstG(t), appG(fstG(sndG(appG(fib!, fstG(t)))), sndG(t))),
      );
      const leftInv = lamG('s', domS, (s) => {
        const a = fstG(s);
        const p = sndG(s);
        const fa = appG(fib!, a);
        return eqAp(
          appG(P!, a),
          domS,
          lamG('pv', appG(P!, a), (pv) => pairG('a0', A!, (av) => appG(P!, av), a, pv)),
          appG(fstG(sndG(fa)), appG(fstG(fa), p)),
          p,
          appG(fstG(sndG(sndG(fa))), p),
        );
      });
      const rightInv = lamG('t', codS, (t) => {
        const a = fstG(t);
        const q = sndG(t);
        const fa = appG(fib!, a);
        return eqAp(
          appG(Q!, a),
          codS,
          lamG('qv', appG(Q!, a), (qv) => pairG('a0', A!, (av) => appG(Q!, av), a, qv)),
          appG(fstG(fa), appG(fstG(sndG(fa)), q)),
          q,
          appG(sndG(sndG(sndG(fa))), q),
        );
      });
      return { A: domS, B: codS, toFn, fromFn, leftInv, rightInv };
    },
  );
  const sigmaFiberFast = (
    A: Term,
    P: (a: Term) => Term,
    Q: (a: Term) => Term,
    fib: (a: Term) => Term,
  ): Term =>
    appG(
      globalRef('Smash.__sigmaFiberEquiv'),
      A,
      lamG('a', A, P),
      lamG('a', A, Q),
      lamG('a', A, fib),
    );

  // `Smash.__cofiberFunctorialPointedEquiv`: checked ONCE in `O(1)`!
  defCore(
    'Smash.__cofiberFunctorialPointedEquiv',
    piG('C1', grpdU(0), (C1) =>
      piG('C2', grpdU(0), (C2) =>
        piG('B1', grpdU(0), (B1) =>
          piG('B2', grpdU(0), (B2) =>
            piG('eqvC', inverseDataG(C1, C2), (eqvC) =>
              piG('eqvB', inverseDataG(B1, B2), (eqvB) =>
                piG('f1', arrG(C1, B1), (f1) =>
                  piG('f2', arrG(C2, B2), (f2) =>
                    arrG(
                      piG('c2', C2, (c2) =>
                        eqG(B2, appG(fstG(eqvB), appG(f1, appG(fstG(sndG(eqvC)), c2))), appG(f2, c2)),
                      ),
                      pointedEquivG(cofiberPointedG(C1, B1, f1), cofiberPointedG(C2, B2, f2)),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
    lamG('C1', grpdU(0), (C1) =>
      lamG('C2', grpdU(0), (C2) =>
        lamG('B1', grpdU(0), (B1) =>
          lamG('B2', grpdU(0), (B2) =>
            lamG('eqvC', inverseDataG(C1, C2), (eqvC) =>
              lamG('eqvB', inverseDataG(B1, B2), (eqvB) =>
                lamG('f1', arrG(C1, B1), (f1) =>
                  lamG('f2', arrG(C2, B2), (f2) =>
                    lamG(
                      'sq',
                      piG('c2', C2, (c2) =>
                        eqG(B2, appG(fstG(eqvB), appG(f1, appG(fstG(sndG(eqvC)), c2))), appG(f2, c2)),
                      ),
                      (sq) => {
                        const pC = pathFromInverseData(C1, C2, eqvC);
                        const pB = pathFromInverseData(B1, B2, eqvB);
                        const trMap = (VC: Term, qC: Term, VB: Term, qB: Term): Term =>
                          lamG('c2', VC, (c2) =>
                            coeG(0, B1, VB, qB, appG(f1, coeG(0, VC, C1, eqSym(grpdU(0), C1, VC, qC), c2))),
                          );
                        const step1 = appG(
                          eqJ(
                            grpdU(0),
                            C1,
                            ['VC', 'qC'],
                            (VC, qC) =>
                              piG('VB', grpdU(0), (VB) =>
                                piG('qB', eqG(grpdU(0), B1, VB), (qB) =>
                                  pointedEquivG(
                                    cofiberPointedG(C1, B1, f1),
                                    cofiberPointedG(VC, VB, trMap(VC, qC, VB, qB)),
                                  ),
                                ),
                              ),
                            lamG('VB', grpdU(0), (VB) =>
                              lamG('qB', eqG(grpdU(0), B1, VB), (qB) =>
                                eqJ(
                                  grpdU(0),
                                  B1,
                                  ['WB', 'rB'],
                                  (WB, rB) =>
                                    pointedEquivG(
                                      cofiberPointedG(C1, B1, f1),
                                      cofiberPointedG(C1, WB, trMap(C1, refl(grpdU(0), C1), WB, rB)),
                                    ),
                                  idPointedEquivTerm(cofiberPointedG(C1, B1, f1)),
                                  VB,
                                  qB,
                                ),
                              ),
                            ),
                            C2,
                            pC,
                          ),
                          B2,
                          pB,
                        );
                        const fMid = trMap(C2, pC, B2, pB);
                        const alpha = piFunext('c2', C2, () => B2, fMid, f2, sq);
                        const step2 = eqJ(
                          arrG(C2, B2),
                          fMid,
                          ['g2', '_ag'],
                          (g2) => pointedEquivG(cofiberPointedG(C2, B2, fMid), cofiberPointedG(C2, B2, g2)),
                          idPointedEquivTerm(cofiberPointedG(C2, B2, fMid)),
                          f2,
                          alpha,
                        );
                        return compPtEqv(
                          cofiberPointedG(C1, B1, f1),
                          cofiberPointedG(C2, B2, fMid),
                          cofiberPointedG(C2, B2, f2),
                          step1,
                          step2,
                        );
                      },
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

  // --------------------------------------------------------------------------
  // 4.3 `Smash.wedge_universal_equiv` & `Smash.wedge_comm_equiv`
  // --------------------------------------------------------------------------
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.wedge_universal_equiv',
    (k) =>
      piG('Xpt', pointedGrpdG(0), (Xpt) =>
        piG('Ypt', pointedGrpdG(0), (Ypt) =>
          piG('Zpt', pointedGrpdG(0), (Zpt) => k([Xpt, Ypt, Zpt])),
        ),
      ),
    (k) =>
      lamG('Xpt', pointedGrpdG(0), (Xpt) =>
        lamG('Ypt', pointedGrpdG(0), (Ypt) =>
          lamG('Zpt', pointedGrpdG(0), (Zpt) => k([Xpt, Ypt, Zpt])),
        ),
      ),
    ([Xpt, Ypt, Zpt]) => {
      const X = fstG(Xpt!);
      const x0 = sndG(Xpt!);
      const Y = fstG(Ypt!);
      const y0 = sndG(Ypt!);
      const Z = fstG(Zpt!);
      const z0 = sndG(Zpt!);
      const cX0 = lamG('_u', unitG, () => x0);
      const cY0 = lamG('_u', unitG, () => y0);
      const W = wedgeG(Xpt!, Ypt!);
      const wBase = wedgeInl(Xpt!, Ypt!, x0);
      const wInrY0 = wedgeInr(Xpt!, Ypt!, y0);
      const wG = wedgeGlue(Xpt!, Ypt!);
      const lhsTy = pointedMapG(wedgePointedG(Xpt!, Ypt!), Zpt!);
      const pmXTy = pointedMapG(Xpt!, Zpt!);
      const pmYTy = pointedMapG(Ypt!, Zpt!);
      const rhsTy = prodG(pmXTy, pmYTy);

      const toFn = lamG('pm', lhsTy, (pm) => {
        const k = fstG(pm);
        const pt = sndG(pm);
        const hX = lamG('x', X, (x) => appG(k, wedgeInl(Xpt!, Ypt!, x)));
        const hY = lamG('y', Y, (y) => appG(k, wedgeInr(Xpt!, Ypt!, y)));
        const apG = eqAp(W, Z, k, wBase, wInrY0, wG);
        const pY = eqTrans(Z, appG(k, wInrY0), appG(k, wBase), z0, pt, eqSym(Z, appG(k, wBase), appG(k, wInrY0), apG));
        return pairNonDepG(
          pmXTy,
          pmYTy,
          pairG('fn', arrG(X, Z), (fn) => eqG(Z, appG(fn, x0), z0), hX, pt),
          pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), hY, pY),
        );
      });

      const fromFn = lamG('pr', rhsTy, (pr) => {
        const pmX = fstG(pr);
        const pmY = sndG(pr);
        const hX = fstG(pmX);
        const pX = sndG(pmX);
        const hY = fstG(pmY);
        const pY = sndG(pmY);
        const gPath = eqTrans(Z, appG(hX, x0), z0, appG(hY, y0), eqSym(Z, appG(hY, y0), z0, pY), pX);
        const kFn = lamG('w', W, (w) =>
          pushoutRecTerm(0, X, Y, unitG, cX0, cY0, Z, (x) => appG(hX, x), (y) => appG(hY, y), () => gPath, w),
        );
        return pairG('fn', arrG(W, Z), (fn) => eqG(Z, appG(fn, wBase), z0), kFn, pX);
      });

      const rightInv = lamG('pr', rhsTy, (pr) => {
        const pmX = fstG(pr);
        const pmY = sndG(pr);
        const hX = fstG(pmX);
        const pX = sndG(pmX);
        const hY = fstG(pmY);
        const pY = sndG(pmY);
        const hx0 = appG(hX, x0);
        const hy0 = appG(hY, y0);
        const gPath = eqTrans(Z, hx0, z0, hy0, eqSym(Z, hy0, z0, pY), pX);
        const kFn = fstG(appG(fromFn, pr));
        const apK = eqAp(W, Z, kFn, wBase, wInrY0, wG);
        const betaK = pushoutRecGlueEqApTerm(0, X, Y, unitG, cX0, cY0, Z, (x) => appG(hX, x), (y) => appG(hY, y), () => gPath, tt);
        const pYRound = eqTrans(Z, hy0, hx0, z0, pX, eqSym(Z, hx0, hy0, apK));
        const pYMid = eqTrans(Z, hy0, hx0, z0, pX, eqSym(Z, hx0, hy0, gPath));
        const stepBeta = eqAp(
          eqG(Z, hx0, hy0),
          eqG(Z, hy0, z0),
          lamG('q', eqG(Z, hx0, hy0), (q) => eqTrans(Z, hy0, hx0, z0, pX, eqSym(Z, hx0, hy0, q))),
          apK,
          gPath,
          betaK,
        );
        const stepCancel = eqAp(
          eqG(Z, z0, z0),
          eqG(Z, hy0, z0),
          lamG('r', eqG(Z, z0, z0), (r) => eqTrans(Z, hy0, z0, z0, r, pY)),
          eqTrans(Z, z0, hx0, z0, pX, eqSym(Z, hx0, z0, pX)),
          refl(Z, z0),
          pathRightInvCancel(Z, hx0, z0, pX),
        );
        return eqAp(
          eqG(Z, hy0, z0),
          rhsTy,
          lamG('qv', eqG(Z, hy0, z0), (qv) =>
            pairNonDepG(pmXTy, pmYTy, pmX, pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), hY, qv)),
          ),
          pYRound,
          pY,
          eqTrans(eqG(Z, hy0, z0), pYRound, pYMid, pY, stepCancel, stepBeta),
        );
      });

      const leftInv = lamG('pm', lhsTy, (pm) => {
        const k = fstG(pm);
        const pt = sndG(pm);
        const k0 = appG(k, wBase);
        const ky0 = appG(k, wInrY0);
        const apK = eqAp(W, Z, k, wBase, wInrY0, wG);
        const rFn0 = lamG('w', W, (w) =>
          pushoutRecTerm(0, X, Y, unitG, cX0, cY0, Z, (x) => appG(k, wedgeInl(Xpt!, Ypt!, x)), (y) => appG(k, wedgeInr(Xpt!, Ypt!, y)), () => apK, w),
        );
        const M0 = (w: Term): Term => eqG(Z, appG(rFn0, w), appG(k, w));
        const hom0 = lamG('w', W, (w) =>
          wedgeInd(
            0,
            X,
            Y,
            unitG,
            cX0,
            cY0,
            'w',
            M0,
            'x',
            (x) => refl(Z, appG(k, wedgeInl(Xpt!, Ypt!, x))),
            'y',
            (y) => refl(Z, appG(k, wedgeInr(Xpt!, Ypt!, y))),
            '_u',
            () => {
              const apR = eqAp(W, Z, rFn0, wBase, wInrY0, wG);
              const lhsTr = coeG(0, M0(wBase), M0(wInrY0), eqAp(W, grpdU(0), lamG('v', W, M0), wBase, wInrY0, wG), refl(Z, k0));
              const stepTr = coeHomotopyEqTerm(0, W, Z, rFn0, k, wBase, wInrY0, wG, refl(Z, k0));
              const betaR = pushoutRecGlueEqApTerm(0, X, Y, unitG, cX0, cY0, Z, (x) => appG(k, wedgeInl(Xpt!, Ypt!, x)), (y) => appG(k, wedgeInr(Xpt!, Ypt!, y)), () => apK, tt);
              const stepBeta = eqAp(
                eqG(Z, k0, ky0),
                eqG(Z, ky0, ky0),
                lamG('q', eqG(Z, k0, ky0), (q) => eqTrans(Z, ky0, k0, ky0, apK, eqSym(Z, k0, ky0, q))),
                apR,
                apK,
                betaR,
              );
              return eqTrans(
                eqG(Z, ky0, ky0),
                lhsTr,
                eqTrans(Z, ky0, k0, ky0, apK, eqSym(Z, k0, ky0, apK)),
                refl(Z, ky0),
                pathRightInvCancel(Z, k0, ky0, apK),
                eqTrans(eqG(Z, ky0, ky0), lhsTr, eqTrans(Z, ky0, k0, ky0, apK, eqSym(Z, k0, ky0, apR)), eqTrans(Z, ky0, k0, ky0, apK, eqSym(Z, k0, ky0, apK)), stepBeta, stepTr),
              );
            },
            w,
          ),
        );
        const alpha0 = piFunext('w', W, () => Z, rFn0, k, hom0);
        const reflCase0 = liftPointedMapEqTerm(W, wBase, Z, k0, rFn0, k, alpha0, refl(Z, k0));
        return eqJ(
          Z,
          k0,
          ['z', 'pz'],
          (z, pz) => {
            const pTyZ = pointedMapG(wedgePointedG(Xpt!, Ypt!), mkPointedGrpd(Z, z, 0));
            const pYZ = eqTrans(Z, ky0, k0, z, pz, eqSym(Z, k0, ky0, apK));
            const gZ = eqTrans(Z, k0, z, ky0, eqSym(Z, ky0, z, pYZ), pz);
            const kRound = lamG('w', W, (w) =>
              pushoutRecTerm(0, X, Y, unitG, cX0, cY0, Z, (x) => appG(k, wedgeInl(Xpt!, Ypt!, x)), (y) => appG(k, wedgeInr(Xpt!, Ypt!, y)), () => gZ, w),
            );
            return eqG(
              pTyZ,
              pairG('fn', arrG(W, Z), (fn) => eqG(Z, appG(fn, wBase), z), kRound, pz),
              pairG('fn', arrG(W, Z), (fn) => eqG(Z, appG(fn, wBase), z), k, pz),
            );
          },
          reflCase0,
          z0,
          pt,
        );
      });

      return { A: lhsTy, B: rhsTy, toFn, fromFn, leftInv, rightInv };
    },
  );

  // `Smash.__wedgeCommTypeEquiv` (`O(1)` opaque round-trips!) + `Smash.wedge_comm_equiv`
  const wedgeSwapMap = (Apt: Term, Bpt: Term): Term => {
    const A = fstG(Apt);
    const a0 = sndG(Apt);
    const B = fstG(Bpt);
    const b0 = sndG(Bpt);
    const WBA = wedgeG(Bpt, Apt);
    const gBA = wedgeGlue(Bpt, Apt);
    return lamG('w', wedgeG(Apt, Bpt), (w) =>
      pushoutRecTerm(
        0,
        A,
        B,
        unitG,
        lamG('_u', unitG, () => a0),
        lamG('_u', unitG, () => b0),
        WBA,
        (a) => wedgeInr(Bpt, Apt, a),
        (b) => wedgeInl(Bpt, Apt, b),
        () => eqSym(WBA, wedgeInl(Bpt, Apt, b0), wedgeInr(Bpt, Apt, a0), gBA),
        w,
      ),
    );
  };
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__wedgeCommTypeEquiv',
    (k) => piG('Xpt', pointedGrpdG(0), (Xpt) => piG('Ypt', pointedGrpdG(0), (Ypt) => k([Xpt, Ypt]))),
    (k) => lamG('Xpt', pointedGrpdG(0), (Xpt) => lamG('Ypt', pointedGrpdG(0), (Ypt) => k([Xpt, Ypt]))),
    ([Xpt, Ypt]) => {
      const toFn = wedgeSwapMap(Xpt!, Ypt!);
      const fromFn = wedgeSwapMap(Ypt!, Xpt!);
      const mkRound = (Apt: Term, Bpt: Term, fwd: Term, bwd: Term): Term => {
        const A = fstG(Apt);
        const a0 = sndG(Apt);
        const B = fstG(Bpt);
        const b0 = sndG(Bpt);
        const cA = lamG('_u', unitG, () => a0);
        const cB = lamG('_u', unitG, () => b0);
        const WAB = wedgeG(Apt, Bpt);
        const WBA = wedgeG(Bpt, Apt);
        const gAB = wedgeGlue(Apt, Bpt);
        const gBA = wedgeGlue(Bpt, Apt);
        const inlA0 = wedgeInl(Apt, Bpt, a0);
        const inrB0 = wedgeInr(Apt, Bpt, b0);
        const inlB0 = wedgeInl(Bpt, Apt, b0);
        const inrA0 = wedgeInr(Bpt, Apt, a0);
        const comp = lamG('w', WAB, (w) => appG(bwd, appG(fwd, w)));
        const M = (w: Term): Term => eqG(WAB, appG(comp, w), w);
        const betaFwd = pushoutRecGlueEqApTerm(0, A, B, unitG, cA, cB, WBA, (a) => wedgeInr(Bpt, Apt, a), (b) => wedgeInl(Bpt, Apt, b), () => eqSym(WBA, inlB0, inrA0, gBA), tt);
        const betaBwd = pushoutRecGlueEqApTerm(0, B, A, unitG, cB, cA, WAB, (b) => wedgeInr(Apt, Bpt, b), (a) => wedgeInl(Apt, Bpt, a), () => eqSym(WAB, inlA0, inrB0, gAB), tt);
        const apComp = eqAp(WAB, WAB, comp, inlA0, inrB0, gAB);
        const apBwdSymGBA = eqAp(WBA, WAB, bwd, inrA0, inlB0, eqSym(WBA, inlB0, inrA0, gBA));
        const step1 = eqAp(
          eqG(WBA, inrA0, inlB0),
          eqG(WAB, inlA0, inrB0),
          lamG('q', eqG(WBA, inrA0, inlB0), (q) => eqAp(WBA, WAB, bwd, inrA0, inlB0, q)),
          eqAp(WAB, WBA, fwd, inlA0, inrB0, gAB),
          eqSym(WBA, inlB0, inrA0, gBA),
          betaFwd,
        );
        const step2 = eqAp(
          eqG(WAB, inrB0, inlA0),
          eqG(WAB, inlA0, inrB0),
          lamG('r', eqG(WAB, inrB0, inlA0), (r) => eqSym(WAB, inrB0, inlA0, r)),
          eqAp(WBA, WAB, bwd, inlB0, inrA0, gBA),
          eqSym(WAB, inlA0, inrB0, gAB),
          betaBwd,
        );
        const apCompEqGAB = eqTrans(eqG(WAB, inlA0, inrB0), apComp, apBwdSymGBA, gAB, step2, step1);
        return lamG('w', WAB, (w) =>
          wedgeInd(
            0,
            A,
            B,
            unitG,
            cA,
            cB,
            'w',
            M,
            'a',
            (a) => refl(WAB, wedgeInl(Apt, Bpt, a)),
            'b',
            (b) => refl(WAB, wedgeInr(Apt, Bpt, b)),
            '_u',
            () => {
              const lhsTr = coeG(0, M(inlA0), M(inrB0), eqAp(WAB, grpdU(0), lamG('v', WAB, M), inlA0, inrB0, gAB), refl(WAB, inlA0));
              const stepTr = coeHomotopyEqTerm(0, WAB, WAB, comp, lamG('v', WAB, (v) => v), inlA0, inrB0, gAB, refl(WAB, inlA0));
              const stepAp = eqAp(
                eqG(WAB, inlA0, inrB0),
                eqG(WAB, inrB0, inrB0),
                lamG('q', eqG(WAB, inlA0, inrB0), (q) => eqTrans(WAB, inrB0, inlA0, inrB0, gAB, eqSym(WAB, inlA0, inrB0, q))),
                apComp,
                gAB,
                apCompEqGAB,
              );
              return eqTrans(
                eqG(WAB, inrB0, inrB0),
                lhsTr,
                eqTrans(WAB, inrB0, inlA0, inrB0, gAB, eqSym(WAB, inlA0, inrB0, gAB)),
                refl(WAB, inrB0),
                pathRightInvCancel(WAB, inlA0, inrB0, gAB),
                eqTrans(eqG(WAB, inrB0, inrB0), lhsTr, eqTrans(WAB, inrB0, inlA0, inrB0, gAB, eqSym(WAB, inlA0, inrB0, apComp)), eqTrans(WAB, inrB0, inlA0, inrB0, gAB, eqSym(WAB, inlA0, inrB0, gAB)), stepAp, stepTr),
              );
            },
            w,
          ),
        );
      };
      return {
        A: wedgeG(Xpt!, Ypt!),
        B: wedgeG(Ypt!, Xpt!),
        toFn,
        fromFn,
        leftInv: mkRound(Xpt!, Ypt!, toFn, fromFn),
        rightInv: mkRound(Ypt!, Xpt!, fromFn, toFn),
      };
    },
  );
  defCore(
    'Smash.wedge_comm_equiv',
    wedgeCommEquivTy,
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) => {
        const WXY = wedgeG(Xpt, Ypt);
        const WYX = wedgeG(Ypt, Xpt);
        return pairG(
          'eqv',
          inverseDataG(WXY, WYX),
          (eqv0) => eqG(WYX, appG(fstG(eqv0), wedgeInl(Xpt, Ypt, sndG(Xpt))), wedgeInl(Ypt, Xpt, sndG(Ypt))),
          appG(globalRef('Smash.__wedgeCommTypeEquiv'), Xpt, Ypt),
          eqSym(WYX, wedgeInl(Ypt, Xpt, sndG(Ypt)), wedgeInr(Ypt, Xpt, sndG(Xpt)), wedgeGlue(Ypt, Xpt)),
        );
      }),
    ),
  );

  // --------------------------------------------------------------------------
  // 4.4 `Smash.smash_comm_equiv`, `Smash.s0_smash_unit_equiv`, & `NC-14b` Part 1
  // --------------------------------------------------------------------------
  thmCore(
    'Smash.__smash_comm_sq',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Ypt', pointedGrpdG(0), (Ypt) => {
        const X = fstG(Xpt);
        const Y = fstG(Ypt);
        const WYX = wedgeG(Ypt, Xpt);
        const PXY = prodG(X, Y);
        const PYX = prodG(Y, X);
        const swapXY = lamG('p', PXY, (p) => pairNonDepG(Y, X, sndG(p), fstG(p)));
        const fromW = fstG(sndG(appG(globalRef('Smash.__wedgeCommTypeEquiv'), Xpt, Ypt)));
        return piG('w', WYX, (w) =>
          eqG(PYX, appG(swapXY, appG(wedgeInclFnTerm(Xpt, Ypt), appG(fromW, w))), appG(wedgeInclFnTerm(Ypt, Xpt), w)),
        );
      }),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) => {
        const X = fstG(Xpt);
        const x0 = sndG(Xpt);
        const Y = fstG(Ypt);
        const y0 = sndG(Ypt);
        const cX0 = lamG('_u', unitG, () => x0);
        const cY0 = lamG('_u', unitG, () => y0);
        const WXY = wedgeG(Xpt, Ypt);
        const WYX = wedgeG(Ypt, Xpt);
        const PXY = prodG(X, Y);
        const PYX = prodG(Y, X);
        const swapXY = lamG('p', PXY, (p) => pairNonDepG(Y, X, sndG(p), fstG(p)));
        const fromW = fstG(sndG(appG(globalRef('Smash.__wedgeCommTypeEquiv'), Xpt, Ypt)));
        const inclXY = wedgeInclFnTerm(Xpt, Ypt);
        const inclYX = wedgeInclFnTerm(Ypt, Xpt);
        const lhsSqFn = lamG('w', WYX, (w) => appG(swapXY, appG(inclXY, appG(fromW, w))));
        const M = (w: Term): Term => eqG(PYX, appG(lhsSqFn, w), appG(inclYX, w));
        const p0YX = pairNonDepG(Y, X, y0, x0);
        const p0XY = pairNonDepG(X, Y, x0, y0);
        const gYX = wedgeGlue(Ypt, Xpt);
        const gXY = wedgeGlue(Xpt, Ypt);
        const inlY0 = wedgeInl(Ypt, Xpt, y0);
        const inrX0 = wedgeInr(Ypt, Xpt, x0);

        const betaFromW = pushoutRecGlueEqApTerm(0, Y, X, unitG, cY0, cX0, WXY, (y) => wedgeInr(Xpt, Ypt, y), (x) => wedgeInl(Xpt, Ypt, x), () => eqSym(WXY, wedgeInl(Xpt, Ypt, x0), wedgeInr(Xpt, Ypt, y0), gXY), tt);
        const betaInclXY = pushoutRecGlueEqApTerm(0, X, Y, unitG, cX0, cY0, PXY, (x) => pairNonDepG(X, Y, x, y0), (y) => pairNonDepG(X, Y, x0, y), () => refl(PXY, p0XY), tt);
        const betaInclYX = pushoutRecGlueEqApTerm(0, Y, X, unitG, cY0, cX0, PYX, (y) => pairNonDepG(Y, X, y, x0), (x) => pairNonDepG(Y, X, y0, x), () => refl(PYX, p0YX), tt);

        const apLhs1 = eqAp(
          eqG(WXY, wedgeInr(Xpt, Ypt, y0), wedgeInl(Xpt, Ypt, x0)),
          eqG(PYX, p0YX, p0YX),
          lamG('q', eqG(WXY, wedgeInr(Xpt, Ypt, y0), wedgeInl(Xpt, Ypt, x0)), (q) =>
            eqAp(WXY, PYX, lamG('z', WXY, (z) => appG(swapXY, appG(inclXY, z))), wedgeInr(Xpt, Ypt, y0), wedgeInl(Xpt, Ypt, x0), q),
          ),
          eqAp(WYX, WXY, fromW, inlY0, inrX0, gYX),
          eqSym(WXY, wedgeInl(Xpt, Ypt, x0), wedgeInr(Xpt, Ypt, y0), gXY),
          betaFromW,
        );
        const apLhs2 = eqAp(
          eqG(PXY, p0XY, p0XY),
          eqG(PYX, p0YX, p0YX),
          lamG('r', eqG(PXY, p0XY, p0XY), (r) => eqSym(PYX, p0YX, p0YX, eqAp(PXY, PYX, swapXY, p0XY, p0XY, r))),
          eqAp(WXY, PXY, inclXY, wedgeInl(Xpt, Ypt, x0), wedgeInr(Xpt, Ypt, y0), gXY),
          refl(PXY, p0XY),
          betaInclXY,
        );
        const apLhsRefl = eqTrans(
          eqG(PYX, p0YX, p0YX),
          eqAp(WYX, PYX, lhsSqFn, inlY0, inrX0, gYX),
          eqSym(PYX, p0YX, p0YX, eqAp(PXY, PYX, swapXY, p0XY, p0XY, eqAp(WXY, PXY, inclXY, wedgeInl(Xpt, Ypt, x0), wedgeInr(Xpt, Ypt, y0), gXY))),
          refl(PYX, p0YX),
          apLhs2,
          apLhs1,
        );

        return lamG('w', WYX, (w) =>
          wedgeInd(
            0,
            Y,
            X,
            unitG,
            cY0,
            cX0,
            'w',
            M,
            'y',
            (y) => refl(PYX, pairNonDepG(Y, X, y, x0)),
            'x',
            (x) => refl(PYX, pairNonDepG(Y, X, y0, x)),
            '_u',
            () => {
              const lhsTr = coeG(0, M(inlY0), M(inrX0), eqAp(WYX, grpdU(0), lamG('v', WYX, M), inlY0, inrX0, gYX), refl(PYX, p0YX));
              const stepTr = coeHomotopyEqTerm(0, WYX, PYX, lhsSqFn, inclYX, inlY0, inrX0, gYX, refl(PYX, p0YX));
              const stepR = eqAp(
                eqG(PYX, p0YX, p0YX),
                eqG(PYX, p0YX, p0YX),
                lamG('a', eqG(PYX, p0YX, p0YX), (a) => eqTrans(PYX, p0YX, p0YX, p0YX, a, eqSym(PYX, p0YX, p0YX, eqAp(WYX, PYX, lhsSqFn, inlY0, inrX0, gYX)))),
                eqAp(WYX, PYX, inclYX, inlY0, inrX0, gYX),
                refl(PYX, p0YX),
                betaInclYX,
              );
              const stepL = eqAp(
                eqG(PYX, p0YX, p0YX),
                eqG(PYX, p0YX, p0YX),
                lamG('b', eqG(PYX, p0YX, p0YX), (b) => eqSym(PYX, p0YX, p0YX, b)),
                eqAp(WYX, PYX, lhsSqFn, inlY0, inrX0, gYX),
                refl(PYX, p0YX),
                apLhsRefl,
              );
              return eqTrans(
                eqG(PYX, p0YX, p0YX),
                lhsTr,
                eqSym(PYX, p0YX, p0YX, eqAp(WYX, PYX, lhsSqFn, inlY0, inrX0, gYX)),
                refl(PYX, p0YX),
                stepL,
                eqTrans(eqG(PYX, p0YX, p0YX), lhsTr, eqTrans(PYX, p0YX, p0YX, p0YX, eqAp(WYX, PYX, inclYX, inlY0, inrX0, gYX), eqSym(PYX, p0YX, p0YX, eqAp(WYX, PYX, lhsSqFn, inlY0, inrX0, gYX))), eqSym(PYX, p0YX, p0YX, eqAp(WYX, PYX, lhsSqFn, inlY0, inrX0, gYX)), stepR, stepTr),
              );
            },
            w,
          ),
        );
      }),
    ),
  );
  defCore(
    'Smash.smash_comm_equiv',
    smashCommEquivTy,
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) => {
        const X = fstG(Xpt);
        const Y = fstG(Ypt);
        const PXY = prodG(X, Y);
        const PYX = prodG(Y, X);
        const eqvP = mkInverseData(
          PXY,
          PYX,
          lamG('p', PXY, (p) => pairNonDepG(Y, X, sndG(p), fstG(p))),
          lamG('q', PYX, (q) => pairNonDepG(X, Y, sndG(q), fstG(q))),
          lamG('p', PXY, (p) => refl(PXY, p)),
          lamG('q', PYX, (q) => refl(PYX, q)),
        );
        return appG(
          globalRef('Smash.__cofiberFunctorialPointedEquiv'),
          wedgeG(Xpt, Ypt),
          wedgeG(Ypt, Xpt),
          PXY,
          PYX,
          appG(globalRef('Smash.__wedgeCommTypeEquiv'), Xpt, Ypt),
          eqvP,
          wedgeInclFnTerm(Xpt, Ypt),
          wedgeInclFnTerm(Ypt, Xpt),
          appG(globalRef('Smash.__smash_comm_sq'), Xpt, Ypt),
        );
      }),
    ),
  );

  // `Smash.s0_smash_unit_equiv` (split into 3 fast opaque-proof pieces!)
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__s0WedgeEquivOnePlusX',
    (k) => piG('Xpt', pointedGrpdG(0), (Xpt) => k([Xpt])),
    (k) => lamG('Xpt', pointedGrpdG(0), (Xpt) => k([Xpt])),
    ([Xpt]) => {
      const X = fstG(Xpt!);
      const x0 = sndG(Xpt!);
      const cFalse = lamG('_u', unitG, () => boolFalse);
      const cX0 = lamG('_u', unitG, () => x0);
      const W = wedgeG(s0PointedTerm, Xpt!);
      const C2 = sumG(unitG, X);
      const toW = lamG('w', W, (w) =>
        pushoutRecTerm(0, boolG, X, unitG, cFalse, cX0, C2, (b) => ifBool(C2, b, inl(unitG, X, tt), inr(unitG, X, x0)), (x) => inr(unitG, X, x), () => refl(C2, inr(unitG, X, x0)), w),
      );
      const fromW = lamG('s', C2, (s) =>
        sumElim(unitG, X, '_s', () => W, '_u', () => wedgeInl(s0PointedTerm, Xpt!, boolTrue), 'x', (x) => wedgeInr(s0PointedTerm, Xpt!, x), s),
      );
      const rightW = lamG('s', C2, (s) =>
        sumElim(unitG, X, 'sv', (sv) => eqG(C2, appG(toW, appG(fromW, sv)), sv), 'u',
          u => eqAp(unitG, C2, lamG('i', unitG, i => inl(unitG, X, i)), tt, u, unitPath(u)), 'x', (x) => refl(C2, inr(unitG, X, x)), s),
      );
      const compW = lamG('w', W, (w) => appG(fromW, appG(toW, w)));
      const MW = (w: Term): Term => eqG(W, appG(compW, w), w);
      const wInlFalse = wedgeInl(s0PointedTerm, Xpt!, boolFalse);
      const wInrX0 = wedgeInr(s0PointedTerm, Xpt!, x0);
      const gW = wedgeGlue(s0PointedTerm, Xpt!);
      const betaToW = pushoutRecGlueEqApTerm(0, boolG, X, unitG, cFalse, cX0, C2, (b) => ifBool(C2, b, inl(unitG, X, tt), inr(unitG, X, x0)), (x) => inr(unitG, X, x), () => refl(C2, inr(unitG, X, x0)), tt);
      const apCompWRefl = eqAp(
        eqG(C2, inr(unitG, X, x0), inr(unitG, X, x0)),
        eqG(W, wInrX0, wInrX0),
        lamG('q', eqG(C2, inr(unitG, X, x0), inr(unitG, X, x0)), (q) => eqAp(C2, W, fromW, inr(unitG, X, x0), inr(unitG, X, x0), q)),
        eqAp(W, C2, toW, wInlFalse, wInrX0, gW),
        refl(C2, inr(unitG, X, x0)),
        betaToW,
      );
      const leftW = lamG('w', W, (w) =>
        wedgeInd(
          0,
          boolG,
          X,
          unitG,
          cFalse,
          cX0,
          'w',
          MW,
          'b',
          (b) => boolElim('bv', (bv) => MW(wedgeInl(s0PointedTerm, Xpt!, bv)), eqSym(W, wInlFalse, wInrX0, gW), refl(W, wedgeInl(s0PointedTerm, Xpt!, boolTrue)), b),
          'x',
          (x) => refl(W, wedgeInr(s0PointedTerm, Xpt!, x)),
          '_u',
          () => {
            const symGW = eqSym(W, wInlFalse, wInrX0, gW);
            const lhsTr = coeG(0, MW(wInlFalse), MW(wInrX0), eqAp(W, grpdU(0), lamG('v', W, MW), wInlFalse, wInrX0, gW), symGW);
            const stepTr = coeHomotopyEqTerm(0, W, W, compW, lamG('v', W, (v) => v), wInlFalse, wInrX0, gW, symGW);
            const stepAp = eqAp(
              eqG(W, wInrX0, wInrX0),
              eqG(W, wInrX0, wInrX0),
              lamG('q', eqG(W, wInrX0, wInrX0), (q) => eqTrans(W, wInrX0, wInlFalse, wInrX0, gW, eqTrans(W, wInrX0, wInrX0, wInlFalse, symGW, eqSym(W, wInrX0, wInrX0, q)))),
              eqAp(W, W, compW, wInlFalse, wInrX0, gW),
              refl(W, wInrX0),
              apCompWRefl,
            );
            return eqTrans(
              eqG(W, wInrX0, wInrX0),
              lhsTr,
              eqTrans(W, wInrX0, wInlFalse, wInrX0, gW, symGW),
              refl(W, wInrX0),
              pathRightInvCancel(W, wInlFalse, wInrX0, gW),
              eqTrans(eqG(W, wInrX0, wInrX0), lhsTr, eqTrans(W, wInrX0, wInlFalse, wInrX0, gW, eqTrans(W, wInrX0, wInrX0, wInlFalse, symGW, eqSym(W, wInrX0, wInrX0, eqAp(W, W, compW, wInlFalse, wInrX0, gW)))), eqTrans(W, wInrX0, wInlFalse, wInrX0, gW, symGW), stepAp, stepTr),
            );
          },
          w,
        ),
      );
      return { A: W, B: C2, toFn: toW, fromFn: fromW, leftInv: leftW, rightInv: rightW };
    },
  );

  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__boolProdEquivSumXX',
    (k) => piG('X', grpdU(0), (X) => k([X])),
    (k) => lamG('X', grpdU(0), (X) => k([X])),
    ([X]) => {
      const B1 = prodG(boolG, X!);
      const B2 = sumG(X!, X!);
      const toP = lamG('p', B1, (p) => ifBool(B2, fstG(p), inl(X!, X!, sndG(p)), inr(X!, X!, sndG(p))));
      const fromP = lamG('s', B2, (s) =>
        sumElim(X!, X!, '_s', () => B1, 'x1', (x1) => pairNonDepG(boolG, X!, boolTrue, x1), 'x2', (x2) => pairNonDepG(boolG, X!, boolFalse, x2), s),
      );
      const leftP = lamG('p', B1, (p) =>
        boolElim(
          'bv',
          (bv) => eqG(B1, appG(fromP, appG(toP, pairNonDepG(boolG, X!, bv, sndG(p)))), pairNonDepG(boolG, X!, bv, sndG(p))),
          refl(B1, pairNonDepG(boolG, X!, boolFalse, sndG(p))),
          refl(B1, pairNonDepG(boolG, X!, boolTrue, sndG(p))),
          fstG(p),
        ),
      );
      const rightP = lamG('s', B2, (s) =>
        sumElim(X!, X!, 'sv', (sv) => eqG(B2, appG(toP, appG(fromP, sv)), sv), 'x1', (x1) => refl(B2, inl(X!, X!, x1)), 'x2', (x2) => refl(B2, inr(X!, X!, x2)), s),
      );
      return { A: B1, B: B2, toFn: toP, fromFn: fromP, leftInv: leftP, rightInv: rightP };
    },
  );

  const s0F2Term = (Xpt: Term): Term => {
    const X = fstG(Xpt);
    const x0 = sndG(Xpt);
    return lamG('c', sumG(unitG, X), (c) =>
      sumElim(unitG, X, '_c', () => sumG(X, X), '_u', () => inl(X, X, x0), 'x', (x) => inr(X, X, x), c),
    );
  };
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__s0Cof2EquivX',
    (k) => piG('Xpt', pointedGrpdG(0), (Xpt) => k([Xpt])),
    (k) => lamG('Xpt', pointedGrpdG(0), (Xpt) => k([Xpt])),
    ([Xpt]) => {
      const X = fstG(Xpt!);
      const x0 = sndG(Xpt!);
      const C2 = sumG(unitG, X);
      const B2 = sumG(X, X);
      const f2 = s0F2Term(Xpt!);
      const Cof2 = cofiberG(C2, B2, f2);
      const base2 = cofiberBase(C2, B2, f2);
      const cC2 = lamG('_c', C2, () => tt);
      const inrInl = (x: Term): Term => pushoutInr(unitG, B2, C2, cC2, f2, inl(X, X, x));
      const inrInr = (x: Term): Term => pushoutInr(unitG, B2, C2, cC2, f2, inr(X, X, x));
      const glueInl = pushoutGlue(unitG, B2, C2, cC2, f2, inl(unitG, X, tt));
      const glueInr = (x: Term): Term => pushoutGlue(unitG, B2, C2, cC2, f2, inr(unitG, X, x));

      const glueToX = (c: Term): Term =>
        sumElim(
          unitG,
          X,
          'cv',
          (cv) => eqG(X, x0, sumElim(X, X, '_b', () => X, 'x1', (x1) => x1, '_x2', () => x0, appG(f2, cv))),
          '_u',
          () => refl(X, x0),
          '_x',
          () => refl(X, x0),
          c,
        );
      const toX = lamG('u', Cof2, (u) =>
        pushoutRecTerm(0, unitG, B2, C2, cC2, f2, X, () => x0, (b) => sumElim(X, X, '_b', () => X, 'x1', (x1) => x1, '_x2', () => x0, b), glueToX, u),
      );
      const fromX = lamG('x', X, (x) => inrInl(x));
      const rightX = lamG('x', X, (x) => refl(X, x));

      const compX = lamG('u', Cof2, (u) => appG(fromX, appG(toX, u)));
      const MX = (u: Term): Term => eqG(Cof2, appG(compX, u), u);
      const symGlueInl = eqSym(Cof2, base2, inrInl(x0), glueInl);
      const betaToXInl = pushoutRecGlueEqApTerm(0, unitG, B2, C2, cC2, f2, X, () => x0, (b) => sumElim(X, X, '_b', () => X, 'x1', (x1) => x1, '_x2', () => x0, b), glueToX, inl(unitG, X, tt));
      const betaToXInr = (x: Term): Term =>
        pushoutRecGlueEqApTerm(0, unitG, B2, C2, cC2, f2, X, () => x0, (b) => sumElim(X, X, '_b', () => X, 'x1', (x1) => x1, '_x2', () => x0, b), glueToX, inr(unitG, X, x));

      const leftX = lamG('u', Cof2, (u) =>
        pushoutInd(
          0,
          unitG,
          B2,
          C2,
          cC2,
          f2,
          'u',
          MX,
          't',
          t => eqJ(unitG, tt, ['i', 'p'],
            i => MX(pushoutInl(unitG, B2, C2, cC2, f2, i)), symGlueInl, t, unitPath(t)),
          'b',
          (b) =>
            sumElim(X, X, 'bv', (bv) => MX(pushoutInr(unitG, B2, C2, cC2, f2, bv)), 'x1', (x1) => refl(Cof2, inrInl(x1)), 'x2', (x2) => eqTrans(Cof2, inrInl(x0), base2, inrInr(x2), glueInr(x2), symGlueInl), b),
          'c',
          (c) =>
            unitSumInd(
              unitG,
              X,
              'cv',
              (cv) => {
                const rhsPt = pushoutInr(unitG, B2, C2, cC2, f2, appG(f2, cv));
                const gCv = pushoutGlue(unitG, B2, C2, cC2, f2, cv);
                const targetInr = sumElim(X, X, 'bv', (bv) => MX(pushoutInr(unitG, B2, C2, cC2, f2, bv)), 'x1', (x1) => refl(Cof2, inrInl(x1)), 'x2', (x2) => eqTrans(Cof2, inrInl(x0), base2, inrInr(x2), glueInr(x2), symGlueInl), appG(f2, cv));
                return eqG(MX(rhsPt), coeG(0, MX(base2), MX(rhsPt), eqAp(Cof2, grpdU(0), lamG('v', Cof2, MX), base2, rhsPt, gCv), symGlueInl), targetInr);
              },
              '_u0',
              () => {
                const lhsTr = coeG(0, MX(base2), MX(inrInl(x0)), eqAp(Cof2, grpdU(0), lamG('v', Cof2, MX), base2, inrInl(x0), glueInl), symGlueInl);
                const stepTr = coeHomotopyEqTerm(0, Cof2, Cof2, compX, lamG('v', Cof2, (v) => v), base2, inrInl(x0), glueInl, symGlueInl);
                const apCompInl = eqAp(eqG(X, x0, x0), eqG(Cof2, inrInl(x0), inrInl(x0)), lamG('q', eqG(X, x0, x0), (q) => eqAp(X, Cof2, fromX, x0, x0, q)), eqAp(Cof2, X, toX, base2, inrInl(x0), glueInl), refl(X, x0), betaToXInl);
                const stepAp = eqAp(
                  eqG(Cof2, inrInl(x0), inrInl(x0)),
                  eqG(Cof2, inrInl(x0), inrInl(x0)),
                  lamG('r', eqG(Cof2, inrInl(x0), inrInl(x0)), (r) => eqTrans(Cof2, inrInl(x0), base2, inrInl(x0), glueInl, eqTrans(Cof2, inrInl(x0), inrInl(x0), base2, symGlueInl, eqSym(Cof2, inrInl(x0), inrInl(x0), r)))),
                  eqAp(Cof2, Cof2, compX, base2, inrInl(x0), glueInl),
                  refl(Cof2, inrInl(x0)),
                  apCompInl,
                );
                return eqTrans(
                  eqG(Cof2, inrInl(x0), inrInl(x0)),
                  lhsTr,
                  eqTrans(Cof2, inrInl(x0), base2, inrInl(x0), glueInl, symGlueInl),
                  refl(Cof2, inrInl(x0)),
                  pathRightInvCancel(Cof2, base2, inrInl(x0), glueInl),
                  eqTrans(eqG(Cof2, inrInl(x0), inrInl(x0)), lhsTr, eqTrans(Cof2, inrInl(x0), base2, inrInl(x0), glueInl, eqTrans(Cof2, inrInl(x0), inrInl(x0), base2, symGlueInl, eqSym(Cof2, inrInl(x0), inrInl(x0), eqAp(Cof2, Cof2, compX, base2, inrInl(x0), glueInl)))), eqTrans(Cof2, inrInl(x0), base2, inrInl(x0), glueInl, symGlueInl), stepAp, stepTr),
                );
              },
              'x',
              (x) => {
                const gX = glueInr(x);
                const target = eqTrans(Cof2, inrInl(x0), base2, inrInr(x), gX, symGlueInl);
                const lhsTr = coeG(0, MX(base2), MX(inrInr(x)), eqAp(Cof2, grpdU(0), lamG('v', Cof2, MX), base2, inrInr(x), gX), symGlueInl);
                const stepTr = coeHomotopyEqTerm(0, Cof2, Cof2, compX, lamG('v', Cof2, (v) => v), base2, inrInr(x), gX, symGlueInl);
                const apCompInr = eqAp(eqG(X, x0, x0), eqG(Cof2, inrInl(x0), inrInl(x0)), lamG('q', eqG(X, x0, x0), (q) => eqAp(X, Cof2, fromX, x0, x0, q)), eqAp(Cof2, X, toX, base2, inrInr(x), gX), refl(X, x0), betaToXInr(x));
                const stepAp = eqAp(
                  eqG(Cof2, inrInl(x0), inrInl(x0)),
                  eqG(Cof2, inrInl(x0), inrInr(x)),
                  lamG('r', eqG(Cof2, inrInl(x0), inrInl(x0)), (r) => eqTrans(Cof2, inrInl(x0), base2, inrInr(x), gX, eqTrans(Cof2, inrInl(x0), inrInl(x0), base2, symGlueInl, eqSym(Cof2, inrInl(x0), inrInl(x0), r)))),
                  eqAp(Cof2, Cof2, compX, base2, inrInr(x), gX),
                  refl(Cof2, inrInl(x0)),
                  apCompInr,
                );
                return eqTrans(
                  eqG(Cof2, inrInl(x0), inrInr(x)),
                  lhsTr,
                  eqTrans(Cof2, inrInl(x0), base2, inrInr(x), gX, eqTrans(Cof2, inrInl(x0), inrInl(x0), base2, symGlueInl, eqSym(Cof2, inrInl(x0), inrInl(x0), eqAp(Cof2, Cof2, compX, base2, inrInr(x), gX)))),
                  target,
                  stepAp,
                  stepTr,
                );
              },
              c,
            ),
          u,
        ),
      );
      return { A: Cof2, B: X, toFn: toX, fromFn: fromX, leftInv: leftX, rightInv: rightX };
    },
  );

  defCore(
    'Smash.s0_smash_unit_equiv',
    s0SmashUnitEquivTy,
    lamG('Xpt', pointedGrpdG(0), (Xpt) => {
      const X = fstG(Xpt);
      const x0 = sndG(Xpt);
      const W = wedgeG(s0PointedTerm, Xpt);
      const C2 = sumG(unitG, X);
      const B1 = prodG(boolG, X);
      const B2 = sumG(X, X);
      const f2 = s0F2Term(Xpt);
      const eqvW = appG(globalRef('Smash.__s0WedgeEquivOnePlusX'), Xpt);
      const eqvP = appG(globalRef('Smash.__boolProdEquivSumXX'), X);
      const incl1 = wedgeInclFnTerm(s0PointedTerm, Xpt);
      const sq2 = lamG('c', C2, (c) =>
        sumElim(
          unitG,
          X,
          'cv',
          (cv) => eqG(B2, appG(fstG(eqvP), appG(incl1, appG(fstG(sndG(eqvW)), cv))), appG(f2, cv)),
          '_u',
          () => refl(B2, inl(X, X, x0)),
          'x',
          (x) => refl(B2, inr(X, X, x)),
          c,
        ),
      );
      const stepCof = appG(globalRef('Smash.__cofiberFunctorialPointedEquiv'), W, C2, B1, B2, eqvW, eqvP, incl1, f2, sq2);
      const Cof2 = cofiberG(C2, B2, f2);
      const stepCofToX = pairG(
        'eqv',
        inverseDataG(Cof2, X),
        (eqv0) => eqG(X, appG(fstG(eqv0), cofiberBase(C2, B2, f2)), x0),
        appG(globalRef('Smash.__s0Cof2EquivX'), Xpt),
        refl(X, x0),
      );
      return compPtEqv(smashPointedG(s0PointedTerm, Xpt), cofiberPointedG(C2, B2, f2), Xpt, stepCof, stepCofToX);
    }),
  );

  // `NC-14b` Part 1: `(Prod Bool Bool ≃ Smash S^0_* S^0_*) -> Empty`
  thmCore(
    'Smash.s0_prod_not_equiv_s0_smash',
    s0ProdNotEquivS0SmashTy,
    lamG(
      'badEqv',
      inverseDataG(prodG(boolG, boolG), smashG(s0PointedTerm, s0PointedTerm)),
      (badEqv) => {
        const BB = prodG(boolG, boolG);
        const s0Unit = fstG(appG(globalRef('Smash.s0_smash_unit_equiv'), s0PointedTerm));
        const eqv4to2 = compEqvFast(BB, smashG(s0PointedTerm, s0PointedTerm), boolG, badEqv, s0Unit);
        const f = fstG(eqv4to2);
        const g = fstG(sndG(eqv4to2));
        const retr = fstG(sndG(sndG(eqv4to2)));

        const falseNeqTrue = (eqFT: Term): Term =>
          coeG(
            0,
            unitG,
            emptyG,
            eqAp(boolG, grpdU(0), lamG('b', boolG, (b) => boolElim('_b', () => grpdU(0), unitG, emptyG, b)), boolFalse, boolTrue, eqFT),
            tt,
          );

        const injRefute = (pA: Term, pB: Term, projFalseOnA: (q: Term) => Term, eqFp: Term): Term => {
          const pAEqPB = eqTrans(
            BB,
            pA,
            appG(g, appG(f, pB)),
            pB,
            appG(retr, pB),
            eqTrans(BB, pA, appG(g, appG(f, pA)), appG(g, appG(f, pB)), eqAp(boolG, BB, g, appG(f, pA), appG(f, pB), eqFp), eqSym(BB, appG(g, appG(f, pA)), pA, appG(retr, pA))),
          );
          return falseNeqTrue(eqAp(BB, boolG, lamG('q', BB, projFalseOnA), pA, pB, pAEqPB));
        };

        const p0 = pairNonDepG(boolG, boolG, boolFalse, boolFalse);
        const p1 = pairNonDepG(boolG, boolG, boolFalse, boolTrue);
        const p2 = pairNonDepG(boolG, boolG, boolTrue, boolFalse);
        const refute01 = (eq01: Term): Term => injRefute(p0, p1, (q) => sndG(q), eq01);
        const refute02 = (eq02: Term): Term => injRefute(p0, p2, (q) => fstG(q), eq02);
        const refute12 = (eq12: Term): Term => injRefute(p1, p2, (q) => fstG(q), eq12);
        const joinViaBool = (u: Term, v: Term, b: Term, eu: Term, ev: Term): Term =>
          eqTrans(boolG, u, b, v, eqSym(boolG, v, b, ev), eu);

        return appG(
          boolElim(
            'b0',
            (b0) => arrG(eqG(boolG, appG(f, p0), b0), emptyG),
            lamG('e0', eqG(boolG, appG(f, p0), boolFalse), (e0) =>
              appG(
                boolElim(
                  'b1',
                  (b1) => arrG(eqG(boolG, appG(f, p1), b1), emptyG),
                  lamG('e1', eqG(boolG, appG(f, p1), boolFalse), (e1) =>
                    refute01(joinViaBool(appG(f, p0), appG(f, p1), boolFalse, e0, e1)),
                  ),
                  lamG('e1', eqG(boolG, appG(f, p1), boolTrue), (e1) =>
                    appG(
                      boolElim(
                        'b2',
                        (b2) => arrG(eqG(boolG, appG(f, p2), b2), emptyG),
                        lamG('e2', eqG(boolG, appG(f, p2), boolFalse), (e2) =>
                          refute02(joinViaBool(appG(f, p0), appG(f, p2), boolFalse, e0, e2)),
                        ),
                        lamG('e2', eqG(boolG, appG(f, p2), boolTrue), (e2) =>
                          refute12(joinViaBool(appG(f, p1), appG(f, p2), boolTrue, e1, e2)),
                        ),
                        appG(f, p2),
                      ),
                      refl(boolG, appG(f, p2)),
                    ),
                  ),
                  appG(f, p1),
                ),
                refl(boolG, appG(f, p1)),
              ),
            ),
            lamG('e0', eqG(boolG, appG(f, p0), boolTrue), (e0) =>
              appG(
                boolElim(
                  'b1',
                  (b1) => arrG(eqG(boolG, appG(f, p1), b1), emptyG),
                  lamG('e1', eqG(boolG, appG(f, p1), boolFalse), (e1) =>
                    appG(
                      boolElim(
                        'b2',
                        (b2) => arrG(eqG(boolG, appG(f, p2), b2), emptyG),
                        lamG('e2', eqG(boolG, appG(f, p2), boolFalse), (e2) =>
                          refute12(joinViaBool(appG(f, p1), appG(f, p2), boolFalse, e1, e2)),
                        ),
                        lamG('e2', eqG(boolG, appG(f, p2), boolTrue), (e2) =>
                          refute02(joinViaBool(appG(f, p0), appG(f, p2), boolTrue, e0, e2)),
                        ),
                        appG(f, p2),
                      ),
                      refl(boolG, appG(f, p2)),
                    ),
                  ),
                  lamG('e1', eqG(boolG, appG(f, p1), boolTrue), (e1) =>
                    refute01(joinViaBool(appG(f, p0), appG(f, p1), boolTrue, e0, e1)),
                  ),
                  appG(f, p1),
                ),
                refl(boolG, appG(f, p1)),
              ),
            ),
            appG(f, p0),
          ),
          refl(boolG, appG(f, p0)),
        );
      },
    ),
  );

  // --------------------------------------------------------------------------
  // 4.5 `Smash.__pushoutDepSectionEquiv`, `Smash.__pointedMapPathEquiv`, & `Smash.smash_map_adj_equiv`
  // --------------------------------------------------------------------------
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__pushoutDepSectionEquiv',
    (k) =>
      piG('A', grpdU(0), (A) =>
        piG('B', grpdU(0), (B) =>
          piG('C', grpdU(0), (C) =>
            piG('f', arrG(C, A), (f) =>
              piG('g', arrG(C, B), (g) =>
                piG('M', arrG(pushoutG(A, B, C, f, g), grpdU(0)), (M) => k([A, B, C, f, g, M])),
              ),
            ),
          ),
        ),
      ),
    (k) =>
      lamG('A', grpdU(0), (A) =>
        lamG('B', grpdU(0), (B) =>
          lamG('C', grpdU(0), (C) =>
            lamG('f', arrG(C, A), (f) =>
              lamG('g', arrG(C, B), (g) =>
                lamG('M', arrG(pushoutG(A, B, C, f, g), grpdU(0)), (M) => k([A, B, C, f, g, M])),
              ),
            ),
          ),
        ),
      ),
    ([A, B, C, f, g, MFn]) => {
      const P = pushoutG(A!, B!, C!, f!, g!);
      const M = (u: Term): Term => appG(MFn!, u);
      const secTy = piG('u', P, M);
      const hATy = piG('a', A!, (a) => M(pushoutInl(A!, B!, C!, f!, g!, a)));
      const hBTy = piG('b', B!, (b) => M(pushoutInr(A!, B!, C!, f!, g!, b)));
      const pathOverAt = (hA: Term, hB: Term, c: Term): Term => {
        const fc = appG(f!, c);
        const gc = appG(g!, c);
        const inlFc = pushoutInl(A!, B!, C!, f!, g!, fc);
        const inrGc = pushoutInr(A!, B!, C!, f!, g!, gc);
        const glueC = pushoutGlue(A!, B!, C!, f!, g!, c);
        return eqG(M(inrGc), coeG(0, M(inlFc), M(inrGc), eqAp(P, grpdU(0), MFn!, inlFc, inrGc, glueC), appG(hA, fc)), appG(hB, gc));
      };
      const hGTy = (hA: Term, hB: Term): Term => piG('c', C!, (c) => pathOverAt(hA, hB, c));
      const dataTy = sigmaG('hA', hATy, (hA) => sigmaG('hB', hBTy, (hB) => hGTy(hA, hB)));

      const toFn = lamG('s', secTy, (s) => {
        const hA = lamG('a', A!, (a) => appG(s, pushoutInl(A!, B!, C!, f!, g!, a)));
        const hB = lamG('b', B!, (b) => appG(s, pushoutInr(A!, B!, C!, f!, g!, b)));
        const hG = lamG('c', C!, (c) =>
          apdTerm(P, M, s, pushoutInl(A!, B!, C!, f!, g!, appG(f!, c)), pushoutInr(A!, B!, C!, f!, g!, appG(g!, c)), pushoutGlue(A!, B!, C!, f!, g!, c)),
        );
        return pairG('hA', hATy, (hAv) => sigmaG('hB', hBTy, (hBv) => hGTy(hAv, hBv)), hA, pairG('hB', hBTy, (hBv) => hGTy(hA, hBv), hB, hG));
      });
      const fromFn = lamG('d', dataTy, (d) =>
        lamG('u', P, (u) =>
          pushoutInd(0, A!, B!, C!, f!, g!, 'u', M, 'a', (a) => appG(fstG(d), a), 'b', (b) => appG(fstG(sndG(d)), b), 'c', (c) => appG(sndG(sndG(d)), c), u),
        ),
      );
      const rightInv = lamG('d', dataTy, (d) => {
        const hA = fstG(d);
        const hB = fstG(sndG(d));
        const hG = sndG(sndG(d));
        const rSec = appG(fromFn, d);
        const apdRound = lamG('c', C!, (c) =>
          apdTerm(P, M, rSec, pushoutInl(A!, B!, C!, f!, g!, appG(f!, c)), pushoutInr(A!, B!, C!, f!, g!, appG(g!, c)), pushoutGlue(A!, B!, C!, f!, g!, c)),
        );
        const gEq = piFunext(
          'c',
          C!,
          (c) => pathOverAt(hA, hB, c),
          apdRound,
          hG,
          lamG('c', C!, (c) =>
            pushoutIndGlueBeta(0, A!, B!, C!, f!, g!, 'u', M, 'a', (a) => appG(hA, a), 'b', (b) => appG(hB, b), 'c0', (c0) => appG(hG, c0), c),
          ),
        );
        return eqAp(
          hGTy(hA, hB),
          dataTy,
          lamG('gv', hGTy(hA, hB), (gv) =>
            pairG('hA0', hATy, (hAv) => sigmaG('hB0', hBTy, (hBv) => hGTy(hAv, hBv)), hA, pairG('hB0', hBTy, (hBv) => hGTy(hA, hBv), hB, gv)),
          ),
          apdRound,
          hG,
          gEq,
        );
      });
      const leftInv = lamG('s', secTy, (s) => {
        const rSec = appG(fromFn, appG(toFn, s));
        const H = (u: Term): Term => eqG(M(u), appG(rSec, u), appG(s, u));
        const hom = lamG('u', P, (u) =>
          pushoutInd(
            0,
            A!,
            B!,
            C!,
            f!,
            g!,
            'u',
            H,
            'a',
            (a) => refl(M(pushoutInl(A!, B!, C!, f!, g!, a)), appG(s, pushoutInl(A!, B!, C!, f!, g!, a))),
            'b',
            (b) => refl(M(pushoutInr(A!, B!, C!, f!, g!, b)), appG(s, pushoutInr(A!, B!, C!, f!, g!, b))),
            'c',
            (c) => {
              const fc = appG(f!, c);
              const gc = appG(g!, c);
              const inlFc = pushoutInl(A!, B!, C!, f!, g!, fc);
              const inrGc = pushoutInr(A!, B!, C!, f!, g!, gc);
              const glueC = pushoutGlue(A!, B!, C!, f!, g!, c);
              const mInr = M(inrGc);
              const cVal = coeG(0, M(inlFc), mInr, eqAp(P, grpdU(0), MFn!, inlFc, inrGc, glueC), appG(s, inlFc));
              const sgc = appG(s, inrGc);
              const apdS = apdTerm(P, M, s, inlFc, inrGc, glueC);
              const apdR = apdTerm(P, M, rSec, inlFc, inrGc, glueC);
              const lhsTr = coeG(0, H(inlFc), H(inrGc), eqAp(P, grpdU(0), lamG('w', P, H), inlFc, inrGc, glueC), refl(M(inlFc), appG(s, inlFc)));
              const stepTr = depCoeHomotopyEqTerm(P, M, rSec, s, inlFc, inrGc, glueC, refl(M(inlFc), appG(s, inlFc)));
              const betaR = pushoutIndGlueBeta(
                0,
                A!,
                B!,
                C!,
                f!,
                g!,
                'u',
                M,
                'a0',
                (a0) => appG(s, pushoutInl(A!, B!, C!, f!, g!, a0)),
                'b0',
                (b0) => appG(s, pushoutInr(A!, B!, C!, f!, g!, b0)),
                'c0',
                (c0) => apdTerm(P, M, s, pushoutInl(A!, B!, C!, f!, g!, appG(f!, c0)), pushoutInr(A!, B!, C!, f!, g!, appG(g!, c0)), pushoutGlue(A!, B!, C!, f!, g!, c0)),
                c,
              );
              const stepBeta = eqAp(
                eqG(mInr, cVal, sgc),
                eqG(mInr, sgc, sgc),
                lamG('q', eqG(mInr, cVal, sgc), (q) => eqTrans(mInr, sgc, cVal, sgc, apdS, eqSym(mInr, cVal, sgc, q))),
                apdR,
                apdS,
                betaR,
              );
              return eqTrans(
                eqG(mInr, sgc, sgc),
                lhsTr,
                eqTrans(mInr, sgc, cVal, sgc, apdS, eqSym(mInr, cVal, sgc, apdS)),
                refl(mInr, sgc),
                pathRightInvCancel(mInr, cVal, sgc, apdS),
                eqTrans(eqG(mInr, sgc, sgc), lhsTr, eqTrans(mInr, sgc, cVal, sgc, apdS, eqSym(mInr, cVal, sgc, apdR)), eqTrans(mInr, sgc, cVal, sgc, apdS, eqSym(mInr, cVal, sgc, apdS)), stepBeta, stepTr),
              );
            },
            u,
          ),
        );
        return piFunext('u', P, M, rSec, s, hom);
      });
      return { A: secTy, B: dataTy, toFn, fromFn, leftInv, rightInv };
    },
  );

  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__pointedMapPathEquiv',
    (k) =>
      piG('Ypt', pointedGrpdG(0), (Ypt) =>
        piG('Zpt', pointedGrpdG(0), (Zpt) =>
          piG('pm1', pointedMapG(Ypt, Zpt), (pm1) =>
            piG('pm2', pointedMapG(Ypt, Zpt), (pm2) => k([Ypt, Zpt, pm1, pm2])),
          ),
        ),
      ),
    (k) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) =>
        lamG('Zpt', pointedGrpdG(0), (Zpt) =>
          lamG('pm1', pointedMapG(Ypt, Zpt), (pm1) =>
            lamG('pm2', pointedMapG(Ypt, Zpt), (pm2) => k([Ypt, Zpt, pm1, pm2])),
          ),
        ),
      ),
    ([Ypt, Zpt, pm1, pm2]) => {
      const Y = fstG(Ypt!);
      const y0 = sndG(Ypt!);
      const Z = fstG(Zpt!);
      const z0 = sndG(Zpt!);
      const mapTy = arrG(Y, Z);
      const pTy = pointedMapG(Ypt!, Zpt!);
      const f1 = fstG(pm1!);
      const r1 = sndG(pm1!);
      const f2 = fstG(pm2!);
      const r2 = sndG(pm2!);
      const cohTy = (fv: Term, rv: Term, bv: Term): Term =>
        eqG(eqG(Z, appG(f1, y0), z0), r1, eqTrans(Z, appG(f1, y0), appG(fv, y0), z0, rv, piHapply('_y', Y, () => Z, f1, fv, bv, y0)));
      const rhsFor = (pmv: Term): Term =>
        sigmaG('beta', eqG(mapTy, f1, fstG(pmv)), (beta) => cohTy(fstG(pmv), sndG(pmv), beta));
      const lhsTy = eqG(pTy, pm1!, pm2!);
      const rhsTy = rhsFor(pm2!);
      const reflRhs = pairG('beta', eqG(mapTy, f1, f1), (beta) => cohTy(f1, r1, beta), refl(mapTy, f1), refl(eqG(Z, appG(f1, y0), z0), r1));

      const toFn = lamG('P', lhsTy, (P) =>
        eqJ(pTy, pm1!, ['pmv', '_pv'], (pmv) => rhsFor(pmv), reflRhs, pm2!, P),
      );
      const fromAt = (fv: Term, bv: Term, rv: Term, tv: Term): Term =>
        appG(
          eqJ(
            mapTy,
            f1,
            ['g', 'bg'],
            (g, bg) =>
              piG('rg', eqG(Z, appG(g, y0), z0), (rg) =>
                arrG(cohTy(g, rg, bg), eqG(pTy, pm1!, pairG('fn', mapTy, (fn) => eqG(Z, appG(fn, y0), z0), g, rg))),
              ),
            lamG('rg', eqG(Z, appG(f1, y0), z0), (rg) =>
              lamG('tg', eqG(eqG(Z, appG(f1, y0), z0), r1, rg), (tg) =>
                eqAp(eqG(Z, appG(f1, y0), z0), pTy, lamG('q', eqG(Z, appG(f1, y0), z0), (q) => pairG('fn', mapTy, (fn) => eqG(Z, appG(fn, y0), z0), f1, q)), r1, rg, tg),
              ),
            ),
            fv,
            bv,
          ),
          rv,
          tv,
        );
      const fromFn = lamG('bt', rhsTy, (bt) => fromAt(f2, fstG(bt), r2, sndG(bt)));
      const leftInv = lamG('P', lhsTy, (P) =>
        eqJ(
          pTy,
          pm1!,
          ['pmv', 'pv'],
          (pmv, pv) => {
            const mapped = eqJ(pTy, pm1!, ['pmw', '_pw'], (pmw) => rhsFor(pmw), reflRhs, pmv, pv);
            return eqG(eqG(pTy, pm1!, pmv), fromAt(fstG(pmv), fstG(mapped), sndG(pmv), sndG(mapped)), pv);
          },
          refl(eqG(pTy, pm1!, pm1!), refl(pTy, pm1!)),
          pm2!,
          P,
        ),
      );
      const rightInv = lamG('bt', rhsTy, (bt) =>
        appG(
          eqJ(
            mapTy,
            f1,
            ['g', 'bg'],
            (g, bg) =>
              piG('rg', eqG(Z, appG(g, y0), z0), (rg) =>
                piG('tg', cohTy(g, rg, bg), (tg) => {
                  const pmG = pairG('fn', mapTy, (fn) => eqG(Z, appG(fn, y0), z0), g, rg);
                  const P = fromAt(g, bg, rg, tg);
                  const round = eqJ(pTy, pm1!, ['pmv', '_pv'], (pmv) => rhsFor(pmv), reflRhs, pmG, P);
                  return eqG(rhsFor(pmG), round, pairG('beta', eqG(mapTy, f1, g), (beta) => cohTy(g, rg, beta), bg, tg));
                }),
              ),
            lamG('rg', eqG(Z, appG(f1, y0), z0), (rg) =>
              lamG('tg', eqG(eqG(Z, appG(f1, y0), z0), r1, rg), (tg) =>
                eqJ(
                  eqG(Z, appG(f1, y0), z0),
                  r1,
                  ['rq', 'tq'],
                  (rq, tq) => {
                    const pmQ = pairG('fn', mapTy, (fn) => eqG(Z, appG(fn, y0), z0), f1, rq);
                    const PQ = fromAt(f1, refl(mapTy, f1), rq, tq);
                    const roundQ = eqJ(pTy, pm1!, ['pmv', '_pv'], (pmv) => rhsFor(pmv), reflRhs, pmQ, PQ);
                    return eqG(rhsFor(pmQ), roundQ, pairG('beta', eqG(mapTy, f1, f1), (beta) => cohTy(f1, rq, beta), refl(mapTy, f1), tq));
                  },
                  refl(rhsFor(pm1!), reflRhs),
                  rg,
                  tg,
                ),
              ),
            ),
            f2,
            fstG(bt),
          ),
          r2,
          sndG(bt),
        ),
      );
      return { A: lhsTy, B: rhsTy, toFn, fromFn, leftInv, rightInv };
    },
  );

  // `Smash.__wedgeNullTrEqId` (`thmCore`): `coe(..., p0) = p0` along `wedgeGlue`!
  thmCore(
    'Smash.__wedgeNullTrEqId',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Ypt', pointedGrpdG(0), (Ypt) =>
        piG('Zpt', pointedGrpdG(0), (Zpt) =>
          piG('hc', arrG(fstG(Xpt), arrG(fstG(Ypt), fstG(Zpt))), (hc) => {
            const z0 = sndG(Zpt);
            const W = wedgeG(Xpt, Ypt);
            const incl = wedgeInclFnTerm(Xpt, Ypt);
            const k2 = lamG('w', W, (w) => appG(hc, fstG(appG(incl, w)), sndG(appG(incl, w))));
            const M = lamG('w', W, (w) => eqG(fstG(Zpt), z0, appG(k2, w)));
            const wInlX0 = wedgeInl(Xpt, Ypt, sndG(Xpt));
            const wInrY0 = wedgeInr(Xpt, Ypt, sndG(Ypt));
            const h00 = appG(hc, sndG(Xpt), sndG(Ypt));
            return piG('p0', eqG(fstG(Zpt), z0, h00), (p0) =>
              eqG(
                eqG(fstG(Zpt), z0, h00),
                coeG(0, appG(M, wInlX0), appG(M, wInrY0), eqAp(W, grpdU(0), M, wInlX0, wInrY0, wedgeGlue(Xpt, Ypt)), p0),
                p0,
              ),
            );
          }),
        ),
      ),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) =>
        lamG('Zpt', pointedGrpdG(0), (Zpt) =>
          lamG('hc', arrG(fstG(Xpt), arrG(fstG(Ypt), fstG(Zpt))), (hc) =>
            lamG('p0', eqG(fstG(Zpt), sndG(Zpt), appG(hc, sndG(Xpt), sndG(Ypt))), (p0) => {
              const X = fstG(Xpt);
              const x0 = sndG(Xpt);
              const Y = fstG(Ypt);
              const y0 = sndG(Ypt);
              const Z = fstG(Zpt);
              const z0 = sndG(Zpt);
              const PXY = prodG(X, Y);
              const W = wedgeG(Xpt, Ypt);
              const incl = wedgeInclFnTerm(Xpt, Ypt);
              const wG = wedgeGlue(Xpt, Ypt);
              const k2 = lamG('w', W, (w) => appG(hc, fstG(appG(incl, w)), sndG(appG(incl, w))));
              const M = lamG('w', W, (w) => eqG(Z, z0, appG(k2, w)));
              const wInlX0 = wedgeInl(Xpt, Ypt, x0);
              const wInrY0 = wedgeInr(Xpt, Ypt, y0);
              const h00 = appG(hc, x0, y0);
              const trLhs = coeG(0, appG(M, wInlX0), appG(M, wInrY0), eqAp(W, grpdU(0), M, wInlX0, wInrY0, wG), p0);
              const betaIncl = pushoutRecGlueEqApTerm(0, X, Y, unitG, lamG('_u', unitG, () => x0), lamG('_u', unitG, () => y0), PXY, (x) => pairNonDepG(X, Y, x, y0), (y) => pairNonDepG(X, Y, x0, y), () => refl(PXY, pairNonDepG(X, Y, x0, y0)), tt);
              const apK2Refl = eqAp(
                eqG(PXY, pairNonDepG(X, Y, x0, y0), pairNonDepG(X, Y, x0, y0)),
                eqG(Z, h00, h00),
                lamG('r', eqG(PXY, pairNonDepG(X, Y, x0, y0), pairNonDepG(X, Y, x0, y0)), (r) =>
                  eqAp(PXY, Z, lamG('p', PXY, (p) => appG(hc, fstG(p), sndG(p))), pairNonDepG(X, Y, x0, y0), pairNonDepG(X, Y, x0, y0), r),
                ),
                eqAp(W, PXY, incl, wInlX0, wInrY0, wG),
                refl(PXY, pairNonDepG(X, Y, x0, y0)),
                betaIncl,
              );
              const step1 = coeHomotopyEqTerm(0, W, Z, lamG('_w', W, () => z0), k2, wInlX0, wInrY0, wG, p0);
              const stepConst = eqAp(
                eqG(Z, z0, z0),
                eqG(Z, z0, h00),
                lamG('c', eqG(Z, z0, z0), (c) => eqTrans(Z, z0, h00, h00, eqAp(W, Z, k2, wInlX0, wInrY0, wG), eqTrans(Z, z0, z0, h00, p0, eqSym(Z, z0, z0, c)))),
                eqAp(W, Z, lamG('_w', W, () => z0), wInlX0, wInrY0, wG),
                refl(Z, z0),
                apConstEqReflTerm(W, Z, z0, wInlX0, wInrY0, wG),
              );
              const stepK2 = eqAp(
                eqG(Z, h00, h00),
                eqG(Z, z0, h00),
                lamG('a', eqG(Z, h00, h00), (a) => eqTrans(Z, z0, h00, h00, a, p0)),
                eqAp(W, Z, k2, wInlX0, wInrY0, wG),
                refl(Z, h00),
                apK2Refl,
              );
              return eqTrans(
                eqG(Z, z0, h00),
                trLhs,
                eqTrans(Z, z0, h00, h00, eqAp(W, Z, k2, wInlX0, wInrY0, wG), p0),
                p0,
                stepK2,
                eqTrans(eqG(Z, z0, h00), trLhs, eqTrans(Z, z0, h00, h00, eqAp(W, Z, k2, wInlX0, wInrY0, wG), eqTrans(Z, z0, z0, h00, p0, eqSym(Z, z0, z0, eqAp(W, Z, lamG('_w', W, () => z0), wInlX0, wInrY0, wG)))), eqTrans(Z, z0, h00, h00, eqAp(W, Z, k2, wInlX0, wInrY0, wG), p0), stepConst, step1),
              );
            }),
          ),
        ),
      ),
    ),
  );

  // Direct `(Σ qY : (Π y, f y = z0), e0 = qY y0) ≃ Σ (β : f = constZ0), e0 = piHapply(β, y0)` without `uaG`!
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__funextUnderSigmaEquiv',
    (k) =>
      piG('Ypt', pointedGrpdG(0), (Ypt) =>
        piG('Zpt', pointedGrpdG(0), (Zpt) =>
          piG('f', arrG(fstG(Ypt), fstG(Zpt)), (f) =>
            piG('e0', eqG(fstG(Zpt), appG(f, sndG(Ypt)), sndG(Zpt)), (e0) => k([Ypt, Zpt, f, e0])),
          ),
        ),
      ),
    (k) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) =>
        lamG('Zpt', pointedGrpdG(0), (Zpt) =>
          lamG('f', arrG(fstG(Ypt), fstG(Zpt)), (f) =>
            lamG('e0', eqG(fstG(Zpt), appG(f, sndG(Ypt)), sndG(Zpt)), (e0) => k([Ypt, Zpt, f, e0])),
          ),
        ),
      ),
    ([Ypt, Zpt, f, e0]) => {
      const Y = fstG(Ypt!);
      const y0 = sndG(Ypt!);
      const Z = fstG(Zpt!);
      const z0 = sndG(Zpt!);
      const constZ0 = lamG('_y', Y, () => z0);
      const qYTy = piG('y', Y, (y) => eqG(Z, appG(f!, y), z0));
      const betaTy = eqG(arrG(Y, Z), f!, constZ0);
      const domQ = sigmaG('qY', qYTy, (qY) => eqG(eqG(Z, appG(f!, y0), z0), e0!, appG(qY, y0)));
      const codB = sigmaG('beta', betaTy, (beta) => eqG(eqG(Z, appG(f!, y0), z0), e0!, piHapply('_y', Y, () => Z, f!, constZ0, beta, y0)));

      // Note `piHapply(piFunext(qY), y0) ≡ qY y0` JUDGMENTALLY!
      const toFn = lamG('qt', domQ, (qt) =>
        pairG(
          'beta',
          betaTy,
          (beta) => eqG(eqG(Z, appG(f!, y0), z0), e0!, piHapply('_y', Y, () => Z, f!, constZ0, beta, y0)),
          piFunext('y', Y, () => Z, f!, constZ0, fstG(qt)),
          sndG(qt),
        ),
      );
      const fromFn = lamG('bt', codB, (bt) =>
        pairG(
          'qY',
          qYTy,
          (qY) => eqG(eqG(Z, appG(f!, y0), z0), e0!, appG(qY, y0)),
          lamG('y', Y, (y) => piHapply('_y', Y, () => Z, f!, constZ0, fstG(bt), y)),
          sndG(bt),
        ),
      );
      const leftInv = lamG('qt', domQ, (qt) => refl(domQ, qt));
      const rightInv = lamG('bt', codB, (bt) => {
        const beta = fstG(bt);
        const th = sndG(bt);
        // Generalize `(constZ0, beta : f = g)`? Even simpler: use `leftInv` of `Spectra.__funextEquiv`!
        const fEqv = appG(globalRef('Spectra.__funextEquiv'), Y, Z, f!, constZ0);
        const leftFunext = fstG(sndG(sndG(fEqv))); // `Π (p : f = constZ0), piFunext(y => piHapply(p, y)) = p`!
        // Still easier: by `eqJ` on `(g, beta : f = g)` carrying `e0` and `th : e0 = piHapply(beta, y0)`!
        return appG(
          eqJ(
            arrG(Y, Z),
            f!,
            ['g', 'bg'],
            (g, bg) => {
              const codG = sigmaG('bv', eqG(arrG(Y, Z), f!, g), (bv) =>
                eqG(eqG(Z, appG(f!, y0), appG(g, y0)), piHapply('_y', Y, () => Z, f!, g, bg, y0), piHapply('_y', Y, () => Z, f!, g, bv, y0)),
              );
              void codG;
              return piG('ev', eqG(Z, appG(f!, y0), appG(g, y0)), (ev) =>
                piG('tv', eqG(eqG(Z, appG(f!, y0), appG(g, y0)), ev, piHapply('_y', Y, () => Z, f!, g, bg, y0)), (tv) => {
                  const sG = sigmaG('bv', eqG(arrG(Y, Z), f!, g), (bv) =>
                    eqG(eqG(Z, appG(f!, y0), appG(g, y0)), ev, piHapply('_y', Y, () => Z, f!, g, bv, y0)),
                  );
                  const bRound = piFunext('y', Y, () => Z, f!, g, lamG('y', Y, (y) => piHapply('_y', Y, () => Z, f!, g, bg, y)));
                  return eqG(
                    sG,
                    pairG('bv', eqG(arrG(Y, Z), f!, g), (bv) => eqG(eqG(Z, appG(f!, y0), appG(g, y0)), ev, piHapply('_y', Y, () => Z, f!, g, bv, y0)), bRound, tv),
                    pairG('bv', eqG(arrG(Y, Z), f!, g), (bv) => eqG(eqG(Z, appG(f!, y0), appG(g, y0)), ev, piHapply('_y', Y, () => Z, f!, g, bv, y0)), bg, tv),
                  );
                }),
              );
            },
            lamG('ev', eqG(Z, appG(f!, y0), appG(f!, y0)), (ev) =>
              lamG('tv', eqG(eqG(Z, appG(f!, y0), appG(f!, y0)), ev, refl(Z, appG(f!, y0))), (tv) => {
                const sF = sigmaG('bv', eqG(arrG(Y, Z), f!, f!), (bv) =>
                  eqG(eqG(Z, appG(f!, y0), appG(f!, y0)), ev, piHapply('_y', Y, () => Z, f!, f!, bv, y0)),
                );
                return refl(
                  sF,
                  pairG('bv', eqG(arrG(Y, Z), f!, f!), (bv) => eqG(eqG(Z, appG(f!, y0), appG(f!, y0)), ev, piHapply('_y', Y, () => Z, f!, f!, bv, y0)), refl(arrG(Y, Z), f!), tv),
                );
              }),
            ),
            constZ0,
            beta,
          ),
          e0!,
          th,
        );
        void leftFunext;
      });
      return { A: domQ, B: codB, toFn, fromFn, leftInv, rightInv };
    },
  );

  // `Smash.smash_map_adj_equiv`
  defCore(
    'Smash.smash_map_adj_equiv',
    smashMapAdjEquivTy,
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) =>
        lamG('Zpt', pointedGrpdG(0), (Zpt) => {
          const X = fstG(Xpt);
          const x0 = sndG(Xpt);
          const Y = fstG(Ypt);
          const y0 = sndG(Ypt);
          const Z = fstG(Zpt);
          const z0 = sndG(Zpt);
          const cX0 = lamG('_u', unitG, () => x0);
          const cY0 = lamG('_u', unitG, () => y0);
          const W = wedgeG(Xpt, Ypt);
          const PXY = prodG(X, Y);
          const incl = wedgeInclFnTerm(Xpt, Ypt);
          const wG = wedgeGlue(Xpt, Ypt);

          const lhsTy = pointedMapG(smashPointedG(Xpt, Ypt), Zpt);
          const uncurriedNullTy = sigmaG('h', arrG(PXY, Z), (h) =>
            piG('w', W, (w) => eqG(Z, z0, appG(h, appG(incl, w)))),
          );
          const curriedTy = arrG(X, arrG(Y, Z));
          const curriedNullTy = sigmaG('hc', curriedTy, (hc) =>
            piG('w', W, (w) => eqG(Z, z0, appG(hc, fstG(appG(incl, w)), sndG(appG(incl, w))))),
          );
          const constZ0 = lamG('_y', Y, () => z0);
          const pmYZ = pointedMapG(Ypt, Zpt);
          const baseMapYZ = pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), constZ0, refl(Z, z0));
          const rhsSplitTy = sigmaG('hc', curriedTy, (hc) =>
            sigmaG(
              'qX',
              piG('x', X, (x) => eqG(Z, appG(hc, x, y0), z0)),
              (qX) => eqG(pmYZ, pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), appG(hc, x0), appG(qX, x0)), baseMapYZ),
            ),
          );
          const rhsTy = pointedMapG(Xpt, pointedMapSpaceG(Ypt, Zpt));

          const eq1 = appG(globalRef('Spectra.cofiber_map_equiv'), W, PXY, incl, Zpt);
          const eq2 = mkInverseData(
            uncurriedNullTy,
            curriedNullTy,
            lamG('un', uncurriedNullTy, (un) =>
              pairG(
                'hc0',
                curriedTy,
                (hcv) => piG('w', W, (w) => eqG(Z, z0, appG(hcv, fstG(appG(incl, w)), sndG(appG(incl, w))))),
                lamG('x', X, (x) => lamG('y', Y, (y) => appG(fstG(un), pairNonDepG(X, Y, x, y)))),
                sndG(un),
              ),
            ),
            lamG('cn', curriedNullTy, (cn) =>
              pairG(
                'h0',
                arrG(PXY, Z),
                (hv) => piG('w', W, (w) => eqG(Z, z0, appG(hv, appG(incl, w)))),
                lamG('p', PXY, (p) => appG(fstG(cn), fstG(p), sndG(p))),
                sndG(cn),
              ),
            ),
            lamG('un', uncurriedNullTy, (un) => refl(uncurriedNullTy, un)),
            lamG('cn', curriedNullTy, (cn) => refl(curriedNullTy, cn)),
          );

          const eq3 = sigmaFiberFast(
            curriedTy,
            (hc) => piG('w', W, (w) => eqG(Z, z0, appG(hc, fstG(appG(incl, w)), sndG(appG(incl, w))))),
            (hc) =>
              sigmaG(
                'qX',
                piG('x', X, (x) => eqG(Z, appG(hc, x, y0), z0)),
                (qX) => eqG(pmYZ, pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), appG(hc, x0), appG(qX, x0)), baseMapYZ),
              ),
            (hc) => {
              const k2 = lamG('w', W, (w) => appG(hc, fstG(appG(incl, w)), sndG(appG(incl, w))));
              const MFn = lamG('w', W, (w) => eqG(Z, z0, appG(k2, w)));
              const h00 = appG(hc, x0, y0);
              const pXTy = piG('x', X, (x) => eqG(Z, z0, appG(hc, x, y0)));
              const pYTy = piG('y', Y, (y) => eqG(Z, z0, appG(hc, x0, y)));
              const qXTy = piG('x', X, (x) => eqG(Z, appG(hc, x, y0), z0));
              const qYTy = piG('y', Y, (y) => eqG(Z, appG(hc, x0, y), z0));
              const wInlX0 = wedgeInl(Xpt, Ypt, x0);
              const wInrY0 = wedgeInr(Xpt, Ypt, y0);
              const trLhs = (p0: Term): Term =>
                coeG(0, appG(MFn, wInlX0), appG(MFn, wInrY0), eqAp(W, grpdU(0), MFn, wInlX0, wInrY0, wG), p0);

              const eqDep = appG(globalRef('Smash.__pushoutDepSectionEquiv'), X, Y, unitG, cX0, cY0, MFn);
              const depTargetTy = sigmaG('pX', pXTy, (pX) =>
                sigmaG('pY', pYTy, (pY) => piG('_u', unitG, () => eqG(eqG(Z, z0, h00), trLhs(appG(pX, x0)), appG(pY, y0)))),
              );
              const corePTy = sigmaG('pX', pXTy, (pX) =>
                sigmaG('pY', pYTy, (pY) => eqG(eqG(Z, z0, h00), appG(pX, x0), appG(pY, y0))),
              );
              const coreQTy = sigmaG('qX', qXTy, (qX) =>
                sigmaG('qY', qYTy, (qY) => eqG(eqG(Z, h00, z0), appG(qX, x0), appG(qY, y0))),
              );
              const finalFibTy = sigmaG('qX', qXTy, (qX) =>
                eqG(pmYZ, pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), appG(hc, x0), appG(qX, x0)), baseMapYZ),
              );

              const eqStrip = sigmaFiberFast(
                pXTy,
                (pX) => sigmaG('pY', pYTy, (pY) => piG('_u', unitG, () => eqG(eqG(Z, z0, h00), trLhs(appG(pX, x0)), appG(pY, y0)))),
                (pX) => sigmaG('pY', pYTy, (pY) => eqG(eqG(Z, z0, h00), appG(pX, x0), appG(pY, y0))),
                (pX) =>
                  sigmaFiberFast(
                    pYTy,
                    (pY) => piG('_u', unitG, () => eqG(eqG(Z, z0, h00), trLhs(appG(pX, x0)), appG(pY, y0))),
                    (pY) => eqG(eqG(Z, z0, h00), appG(pX, x0), appG(pY, y0)),
                    (pY) => {
                      const e1Ty = piG('_u', unitG, () => eqG(eqG(Z, z0, h00), trLhs(appG(pX, x0)), appG(pY, y0)));
                      const e2Ty = eqG(eqG(Z, z0, h00), trLhs(appG(pX, x0)), appG(pY, y0));
                      const e3Ty = eqG(eqG(Z, z0, h00), appG(pX, x0), appG(pY, y0));
                      const dropUnit = mkInverseData(
                        e1Ty,
                        e2Ty,
                        lamG('f0', e1Ty, (f0) => appG(f0, tt)),
                        lamG('v0', e2Ty, (v0) => lamG('_u', unitG, () => v0)),
                        lamG('f0', e1Ty, f0 => piFunext('u', unitG, () => e2Ty,
                          lamG('_', unitG, () => appG(f0, tt)), f0,
                          lamG('u', unitG, u => eqAp(unitG, e2Ty, f0, tt, u, unitPath(u))))),
                        lamG('v0', e2Ty, (v0) => refl(e2Ty, v0)),
                      );
                      return compEqvFast(
                        e1Ty,
                        e2Ty,
                        e3Ty,
                        dropUnit,
                        eqLhsRewriteEquivTerm(
                          eqG(Z, z0, h00),
                          trLhs(appG(pX, x0)),
                          appG(pX, x0),
                          appG(globalRef('Smash.__wedgeNullTrEqId'), Xpt, Ypt, Zpt, hc, appG(pX, x0)),
                          appG(pY, y0),
                        ),
                      );
                    },
                  ),
              );

              const eqFlip = mkInverseData(
                corePTy,
                coreQTy,
                lamG('cp', corePTy, (cp) => {
                  const pX = fstG(cp);
                  const pY = fstG(sndG(cp));
                  const th = sndG(sndG(cp));
                  const qX = lamG('x', X, (x) => eqSym(Z, z0, appG(hc, x, y0), appG(pX, x)));
                  const qY = lamG('y', Y, (y) => eqSym(Z, z0, appG(hc, x0, y), appG(pY, y)));
                  const thQ = eqAp(eqG(Z, z0, h00), eqG(Z, h00, z0), lamG('r', eqG(Z, z0, h00), (r) => eqSym(Z, z0, h00, r)), appG(pX, x0), appG(pY, y0), th);
                  return pairG('qX0', qXTy, (qXv) => sigmaG('qY0', qYTy, (qYv) => eqG(eqG(Z, h00, z0), appG(qXv, x0), appG(qYv, y0))), qX, pairG('qY0', qYTy, (qYv) => eqG(eqG(Z, h00, z0), appG(qX, x0), appG(qYv, y0)), qY, thQ));
                }),
                lamG('cq', coreQTy, (cq) => {
                  const qX = fstG(cq);
                  const qY = fstG(sndG(cq));
                  const thQ = sndG(sndG(cq));
                  const pX = lamG('x', X, (x) => eqSym(Z, appG(hc, x, y0), z0, appG(qX, x)));
                  const pY = lamG('y', Y, (y) => eqSym(Z, appG(hc, x0, y), z0, appG(qY, y)));
                  const th = eqAp(eqG(Z, h00, z0), eqG(Z, z0, h00), lamG('r', eqG(Z, h00, z0), (r) => eqSym(Z, h00, z0, r)), appG(qX, x0), appG(qY, y0), thQ);
                  return pairG('pX0', pXTy, (pXv) => sigmaG('pY0', pYTy, (pYv) => eqG(eqG(Z, z0, h00), appG(pXv, x0), appG(pYv, y0))), pX, pairG('pY0', pYTy, (pYv) => eqG(eqG(Z, z0, h00), appG(pX, x0), appG(pYv, y0)), pY, th));
                }),
                lamG('cp', corePTy, (cp) =>
                  eqAp(
                    eqG(eqG(Z, z0, h00), appG(fstG(cp), x0), appG(fstG(sndG(cp)), y0)),
                    corePTy,
                    lamG('tv', eqG(eqG(Z, z0, h00), appG(fstG(cp), x0), appG(fstG(sndG(cp)), y0)), (tv) =>
                      pairG('pX0', pXTy, (pXv) => sigmaG('pY0', pYTy, (pYv) => eqG(eqG(Z, z0, h00), appG(pXv, x0), appG(pYv, y0))), fstG(cp), pairG('pY0', pYTy, (pYv) => eqG(eqG(Z, z0, h00), appG(fstG(cp), x0), appG(pYv, y0)), fstG(sndG(cp)), tv)),
                    ),
                    eqAp(eqG(Z, z0, h00), eqG(Z, z0, h00), lamG('r', eqG(Z, z0, h00), (r) => r), appG(fstG(cp), x0), appG(fstG(sndG(cp)), y0), sndG(sndG(cp))),
                    sndG(sndG(cp)),
                    apIdEqTerm(eqG(Z, z0, h00), appG(fstG(cp), x0), appG(fstG(sndG(cp)), y0), sndG(sndG(cp))),
                  ),
                ),
                lamG('cq', coreQTy, (cq) =>
                  eqAp(
                    eqG(eqG(Z, h00, z0), appG(fstG(cq), x0), appG(fstG(sndG(cq)), y0)),
                    coreQTy,
                    lamG('tv', eqG(eqG(Z, h00, z0), appG(fstG(cq), x0), appG(fstG(sndG(cq)), y0)), (tv) =>
                      pairG('qX0', qXTy, (qXv) => sigmaG('qY0', qYTy, (qYv) => eqG(eqG(Z, h00, z0), appG(qXv, x0), appG(qYv, y0))), fstG(cq), pairG('qY0', qYTy, (qYv) => eqG(eqG(Z, h00, z0), appG(fstG(cq), x0), appG(qYv, y0)), fstG(sndG(cq)), tv)),
                    ),
                    eqAp(eqG(Z, h00, z0), eqG(Z, h00, z0), lamG('r', eqG(Z, h00, z0), (r) => r), appG(fstG(cq), x0), appG(fstG(sndG(cq)), y0), sndG(sndG(cq))),
                    sndG(sndG(cq)),
                    apIdEqTerm(eqG(Z, h00, z0), appG(fstG(cq), x0), appG(fstG(sndG(cq)), y0), sndG(sndG(cq))),
                  ),
                ),
              );

              const eqToPmPath = sigmaFiberFast(
                qXTy,
                (qX) => sigmaG('qY', qYTy, (qY) => eqG(eqG(Z, h00, z0), appG(qX, x0), appG(qY, y0))),
                (qX) => eqG(pmYZ, pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), appG(hc, x0), appG(qX, x0)), baseMapYZ),
                (qX) => {
                  const domQ = sigmaG('qY', qYTy, (qY) => eqG(eqG(Z, h00, z0), appG(qX, x0), appG(qY, y0)));
                  const midBeta = sigmaG('beta', eqG(arrG(Y, Z), appG(hc, x0), constZ0), (beta) => eqG(eqG(Z, h00, z0), appG(qX, x0), piHapply('_y', Y, () => Z, appG(hc, x0), constZ0, beta, y0)));
                  const pmL = pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), appG(hc, x0), appG(qX, x0));
                  const codPm = eqG(pmYZ, pmL, baseMapYZ);
                  const stepBeta = appG(globalRef('Smash.__funextUnderSigmaEquiv'), Ypt, Zpt, appG(hc, x0), appG(qX, x0));
                  const pmPathEqv = appG(globalRef('Smash.__pointedMapPathEquiv'), Ypt, Zpt, pmL, baseMapYZ);
                  return compEqvFast(domQ, midBeta, codPm, stepBeta, symTypeEquiv(codPm, midBeta, pmPathEqv));
                },
              );

              const eA = compEqvFast(piG('w', W, (w) => appG(MFn, w)), depTargetTy, corePTy, eqDep, eqStrip);
              const eB = compEqvFast(corePTy, coreQTy, finalFibTy, eqFlip, eqToPmPath);
              return compEqvFast(piG('w', W, (w) => appG(MFn, w)), corePTy, finalFibTy, eA, eB);
            },
          );

          const eq4 = mkInverseData(
            rhsSplitTy,
            rhsTy,
            lamG('sp', rhsSplitTy, (sp) =>
              pairG(
                'F0',
                arrG(X, pmYZ),
                (Fv) => eqG(pmYZ, appG(Fv, x0), baseMapYZ),
                lamG('x', X, (x) => pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), appG(fstG(sp), x), appG(fstG(sndG(sp)), x))),
                sndG(sndG(sp)),
              ),
            ),
            lamG('pm', rhsTy, (pm) => {
              const hc = lamG('x', X, (x) => fstG(appG(fstG(pm), x)));
              const qX = lamG('x', X, (x) => sndG(appG(fstG(pm), x)));
              return pairG(
                'hc0',
                curriedTy,
                (hcv) => sigmaG('qX0', piG('x', X, (x) => eqG(Z, appG(hcv, x, y0), z0)), (qXv) => eqG(pmYZ, pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), appG(hcv, x0), appG(qXv, x0)), baseMapYZ)),
                hc,
                pairG('qX0', piG('x', X, (x) => eqG(Z, appG(hc, x, y0), z0)), (qXv) => eqG(pmYZ, pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), appG(hc, x0), appG(qXv, x0)), baseMapYZ), qX, sndG(pm)),
              );
            }),
            lamG('sp', rhsSplitTy, (sp) => refl(rhsSplitTy, sp)),
            lamG('pm', rhsTy, (pm) => refl(rhsTy, pm)),
          );

          const eq12 = compEqvFast(lhsTy, uncurriedNullTy, curriedNullTy, eq1, eq2);
          const eq123 = compEqvFast(lhsTy, curriedNullTy, rhsSplitTy, eq12, eq3);
          return compEqvFast(lhsTy, rhsSplitTy, rhsTy, eq123, eq4);
        }),
      ),
    ),
  );

  // --------------------------------------------------------------------------
  // 4.6 `Smash.s1_smash_map_equiv_susp_map` & `Smash.susp_equiv_circle_smash`
  // --------------------------------------------------------------------------
  // The inverse acts on pointed maps. It is part of the data that
  // the subsequent composite uses, alongside the two inverse laws.
  defCore(
    'Smash.__postcompPointedEquivIsEquiv',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Upt', pointedGrpdG(0), (Upt) =>
        piG('Vpt', pointedGrpdG(0), (Vpt) =>
          piG('pe', pointedEquivG(Upt, Vpt), (pe) => {
            const domM = pointedMapG(Xpt, Upt);
            const codM = pointedMapG(Xpt, Vpt);
            const toFn = lamG('pm', domM, (pm) =>
              pCompTerm(Xpt, Upt, Vpt, pairG('fn', arrG(fstG(Upt), fstG(Vpt)), (fn) => eqG(fstG(Vpt), appG(fn, sndG(Upt)), sndG(Vpt)), fstG(fstG(pe)), sndG(pe)), pm),
            );
            return sigmaG('inv', arrG(codM, domM), (inv) =>
              prodG(
                piG('x', domM, (x) => eqG(domM, appG(inv, appG(toFn, x)), x)),
                piG('y', codM, (y) => eqG(codM, appG(toFn, appG(inv, y)), y)),
              ),
            );
          }),
        ),
      ),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Upt', pointedGrpdG(0), (Upt) =>
        lamG('Vpt', pointedGrpdG(0), (Vpt) =>
          lamG('pe', pointedEquivG(Upt, Vpt), (pe) => {
            const X = fstG(Xpt);
            const x0 = sndG(Xpt);
            const U = fstG(Upt);
            const u0 = sndG(Upt);
            const V = fstG(Vpt);
            const v0 = sndG(Vpt);
            const domM = pointedMapG(Xpt, Upt);
            const codM = pointedMapG(Xpt, Vpt);
            const pUV = pathFromInverseData(U, V, fstG(pe));
            const ptUV = sndG(pe);
            const toFn = lamG('pm', domM, (pm) =>
              pCompTerm(Xpt, Upt, Vpt, pairG('fn', arrG(U, V), (fn) => eqG(V, appG(fn, u0), v0), fstG(fstG(pe)), ptUV), pm),
            );
            const toFnGen = (W: Term, qW: Term, w0: Term, ptW: Term): Term =>
              lamG('pm', domM, (pm) =>
                pCompTerm(Xpt, Upt, mkPointedGrpd(W, w0, 0), pairG('fn', arrG(U, W), (fn) => eqG(W, appG(fn, u0), w0), lamG('u', U, (u) => coeG(0, U, W, qW, u)), ptW), pm),
              );
            const eGen = (W: Term, qW: Term, w0: Term, ptW: Term): Term =>
              appG(
                eqJ(
                  grpdU(0),
                  U,
                  ['W1', 'qW1'],
                  (W1, qW1) =>
                    piG('w1', W1, (w1) =>
                      arrG(eqG(W1, coeG(0, U, W1, qW1, u0), w1), inverseDataG(domM, pointedMapG(Xpt, mkPointedGrpd(W1, w1, 0)))),
                    ),
                  lamG('u1', U, (u1) =>
                    lamG('pu1', eqG(U, u0, u1), (pu1) =>
                      eqJ(U, u0, ['u2', '_pu2'], (u2) => inverseDataG(domM, pointedMapG(Xpt, mkPointedGrpd(U, u2, 0))), idTypeEquivTerm(domM), u1, pu1),
                    ),
                  ),
                  W,
                  qW,
                ),
                w0,
                ptW,
              );
            const eViaUa = eGen(V, pUV, v0, ptUV);
            const homEq = appG(
              eqJ(
                grpdU(0),
                U,
                ['W', 'qW'],
                (W, qW) =>
                  piG('w0', W, (w0) =>
                    piG('ptW', eqG(W, coeG(0, U, W, qW, u0), w0), (ptW) =>
                      eqG(arrG(domM, pointedMapG(Xpt, mkPointedGrpd(W, w0, 0))), fstG(eGen(W, qW, w0, ptW)), toFnGen(W, qW, w0, ptW)),
                    ),
                  ),
                lamG('u1', U, (u1) =>
                  lamG('pu1', eqG(U, u0, u1), (pu1) =>
                    eqJ(
                      U,
                      u0,
                      ['u2', 'pu2'],
                      (u2, pu2) => eqG(arrG(domM, pointedMapG(Xpt, mkPointedGrpd(U, u2, 0))), fstG(eGen(U, refl(grpdU(0), U), u2, pu2)), toFnGen(U, refl(grpdU(0), U), u2, pu2)),
                      piFunext('pm', domM, () => domM, lamG('pm', domM, (pm) => pm), toFnGen(U, refl(grpdU(0), U), u0, refl(U, u0)), lamG('pm', domM, (pm) =>
                        eqSym(
                          domM,
                          appG(toFnGen(U, refl(grpdU(0), U), u0, refl(U, u0)), pm),
                          pm,
                          eqAp(eqG(U, appG(fstG(pm), x0), u0), domM, lamG('q', eqG(U, appG(fstG(pm), x0), u0), (q) => pairG('fn', arrG(X, U), (fn) => eqG(U, appG(fn, x0), u0), fstG(pm), q)), eqAp(U, U, lamG('u', U, (u) => u), appG(fstG(pm), x0), u0, sndG(pm)), sndG(pm), apIdEqTerm(U, appG(fstG(pm), x0), u0, sndG(pm))),
                        ),
                      )),
                      u1,
                      pu1,
                    ),
                  ),
                ),
                V,
                pUV,
              ),
              v0,
              ptUV,
            );
            return eqJ(
              arrG(domM, codM),
              fstG(eViaUa),
              ['tf', '_ht'],
              (tf) =>
                sigmaG('inv', arrG(codM, domM), (inv) =>
                  prodG(
                    piG('x', domM, (x) => eqG(domM, appG(inv, appG(tf, x)), x)),
                    piG('y', codM, (y) => eqG(codM, appG(tf, appG(inv, y)), y)),
                  ),
                ),
              sndG(eViaUa),
              toFn,
              homEq,
            );
          }),
        ),
      ),
    ),
  );
  defCore(
    'Smash.__postcompPointedEquivOnMap',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Upt', pointedGrpdG(0), (Upt) =>
        piG('Vpt', pointedGrpdG(0), (Vpt) =>
          arrG(pointedEquivG(Upt, Vpt), inverseDataG(pointedMapG(Xpt, Upt), pointedMapG(Xpt, Vpt))),
        ),
      ),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Upt', pointedGrpdG(0), (Upt) =>
        lamG('Vpt', pointedGrpdG(0), (Vpt) =>
          lamG('pe', pointedEquivG(Upt, Vpt), (pe) => {
            const domM = pointedMapG(Xpt, Upt);
            const codM = pointedMapG(Xpt, Vpt);
            const toFn = lamG('pm', domM, (pm) =>
              pCompTerm(Xpt, Upt, Vpt, pairG('fn', arrG(fstG(Upt), fstG(Vpt)), (fn) => eqG(fstG(Vpt), appG(fn, sndG(Upt)), sndG(Vpt)), fstG(fstG(pe)), sndG(pe)), pm),
            );
            return pairG(
              'to',
              arrG(domM, codM),
              (tf) =>
                sigmaG('inv', arrG(codM, domM), (inv) =>
                  prodG(
                    piG('x', domM, (x) => eqG(domM, appG(inv, appG(tf, x)), x)),
                    piG('y', codM, (y) => eqG(codM, appG(tf, appG(inv, y)), y)),
                  ),
                ),
              toFn,
              appG(globalRef('Smash.__postcompPointedEquivIsEquiv'), Xpt, Upt, Vpt, pe),
            );
          }),
        ),
      ),
    ),
  );

  // `Smash.__xSmashS1MapEquivSuspMap` (`defCore`, fast!)
  defCore(
    'Smash.__xSmashS1MapEquivSuspMap',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Zpt', pointedGrpdG(0), (Zpt) =>
        inverseDataG(pointedMapG(smashPointedG(Xpt, pointedCircleTerm), Zpt), pointedMapG(suspPointedG(Xpt), Zpt)),
      ),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Zpt', pointedGrpdG(0), (Zpt) => {
        const Z = fstG(Zpt);
        const z0 = sndG(Zpt);
        const step1 = appG(globalRef('Smash.smash_map_adj_equiv'), Xpt, pointedCircleTerm, Zpt);
        const circEqv = appG(globalRef('JoinSpectra.pointed_circle_map_equiv_loop'), Z, z0);
        const circPt = apConstEqReflTerm(circleG, Z, z0, circleBase, circleBase, circleLoop);
        const peCirc = pairG(
          'eqv',
          inverseDataG(pointedMapG(pointedCircleTerm, Zpt), eqG(Z, z0, z0)),
          (e) => eqG(eqG(Z, z0, z0), appG(fstG(e), sndG(pointedMapSpaceG(pointedCircleTerm, Zpt))), refl(Z, z0)),
          circEqv,
          circPt,
        );
        const step2 = appG(globalRef('Smash.__postcompPointedEquivOnMap'), Xpt, pointedMapSpaceG(pointedCircleTerm, Zpt), loopPointedG(Zpt, 0), peCirc);
        const step3 = symTypeEquiv(
          pointedMapG(suspPointedG(Xpt), Zpt),
          pointedMapG(Xpt, loopPointedG(Zpt, 0)),
          appG(globalRef('Spectra.susp_loop_adj_equiv'), Xpt, Zpt),
        );
        const e12 = compEqvFast(
          pointedMapG(smashPointedG(Xpt, pointedCircleTerm), Zpt),
          pointedMapG(Xpt, pointedMapSpaceG(pointedCircleTerm, Zpt)),
          pointedMapG(Xpt, loopPointedG(Zpt, 0)),
          step1,
          step2,
        );
        return compEqvFast(
          pointedMapG(smashPointedG(Xpt, pointedCircleTerm), Zpt),
          pointedMapG(Xpt, loopPointedG(Zpt, 0)),
          pointedMapG(suspPointedG(Xpt), Zpt),
          e12,
          step3,
        );
      }),
    ),
  );

  // `Smash.s1_smash_map_equiv_susp_map`
  defCore(
    'Smash.s1_smash_map_equiv_susp_map',
    s1SmashMapEquivSuspMapTy,
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Zpt', pointedGrpdG(0), (Zpt) => {
        const S1X = smashPointedG(pointedCircleTerm, Xpt);
        const XS1 = smashPointedG(Xpt, pointedCircleTerm);
        const swapPe = appG(globalRef('Smash.smash_comm_equiv'), pointedCircleTerm, Xpt);
        const pSwap = pathFromInverseData(fstG(S1X), fstG(XS1), fstG(swapPe));
        const preSwapEqv = appG(
          eqJ(
            grpdU(0),
            fstG(S1X),
            ['W', 'qW'],
            (W, qW) =>
              piG('w0', W, (w0) =>
                arrG(eqG(W, coeG(0, fstG(S1X), W, qW, sndG(S1X)), w0), inverseDataG(pointedMapG(S1X, Zpt), pointedMapG(mkPointedGrpd(W, w0, 0), Zpt))),
              ),
            lamG('u1', fstG(S1X), (u1) =>
              lamG('pu1', eqG(fstG(S1X), sndG(S1X), u1), (pu1) =>
                eqJ(fstG(S1X), sndG(S1X), ['u2', '_pu2'], (u2) => inverseDataG(pointedMapG(S1X, Zpt), pointedMapG(mkPointedGrpd(fstG(S1X), u2, 0), Zpt)), idTypeEquivTerm(pointedMapG(S1X, Zpt)), u1, pu1),
              ),
            ),
            fstG(XS1),
            pSwap,
          ),
          sndG(XS1),
          sndG(swapPe),
        );
        return compEqvFast(
          pointedMapG(S1X, Zpt),
          pointedMapG(XS1, Zpt),
          pointedMapG(suspPointedG(Xpt), Zpt),
          preSwapEqv,
          appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, Zpt),
        );
      }),
    ),
  );

  // `Smash.__suspRecPostcompEq` (`defCore` so `piHapply(..., suspNorth X) ≡ refl`!, checked ONCE in 13ms!)
  defCore(
    'Smash.__suspRecPostcompEq',
    piG('X', grpdU(0), (X) =>
      piG('Y', grpdU(0), (Y) =>
        piG('Z', grpdU(0), (Z) =>
          piG('y0', Y, (y0) =>
            piG('h', arrG(Y, Z), (h) =>
              piG('m', arrG(X, eqG(Y, y0, y0)), (m) => {
                const cU = lamG('_x', X, () => tt);
                const SX = suspG(X);
                const recY = lamG('u', SX, (u) => pushoutRecTerm(0, unitG, unitG, X, cU, cU, Y, () => y0, () => y0, (x) => appG(m, x), u));
                const lhsFn = lamG('u', SX, (u) => appG(h, appG(recY, u)));
                const rhsFn = lamG('u', SX, (u) =>
                  pushoutRecTerm(0, unitG, unitG, X, cU, cU, Z, () => appG(h, y0), () => appG(h, y0), (x) => eqAp(Y, Z, h, y0, y0, appG(m, x)), u),
                );
                return eqG(arrG(SX, Z), lhsFn, rhsFn);
              }),
            ),
          ),
        ),
      ),
    ),
    lamG('X', grpdU(0), (X) =>
      lamG('Y', grpdU(0), (Y) =>
        lamG('Z', grpdU(0), (Z) =>
          lamG('y0', Y, (y0) =>
            lamG('h', arrG(Y, Z), (h) =>
              lamG('m', arrG(X, eqG(Y, y0, y0)), (m) => {
                const cU = lamG('_x', X, () => tt);
                const SX = suspG(X);
                const z0 = appG(h, y0);
                const N = suspNorth(X);
                const S = pushoutInr(unitG, unitG, X, cU, cU, tt);
                const recY = lamG('u', SX, (u) => pushoutRecTerm(0, unitG, unitG, X, cU, cU, Y, () => y0, () => y0, (x) => appG(m, x), u));
                const lhsFn = lamG('u', SX, (u) => appG(h, appG(recY, u)));
                const rhsFn = lamG('u', SX, (u) =>
                  pushoutRecTerm(0, unitG, unitG, X, cU, cU, Z, () => z0, () => z0, (x) => eqAp(Y, Z, h, y0, y0, appG(m, x)), u),
                );
                const M = (u: Term): Term => eqG(Z, appG(lhsFn, u), appG(rhsFn, u));
                const hom = lamG('u', SX, (u) =>
                  pushoutInd(
                    0,
                    unitG,
                    unitG,
                    X,
                    cU,
                    cU,
                    'u',
                    M,
                    '_a',
                    () => refl(Z, z0),
                    '_b',
                    () => refl(Z, z0),
                    'x',
                    (x) => {
                      const gx = pushoutGlue(unitG, unitG, X, cU, cU, x);
                      const apG = eqAp(Y, Z, h, y0, y0, appG(m, x));
                      const apL = eqAp(SX, Z, lhsFn, N, S, gx);
                      const apR = eqAp(SX, Z, rhsFn, N, S, gx);
                      const lhsTr = coeG(0, M(N), M(S), eqAp(SX, grpdU(0), lamG('w', SX, M), N, S, gx), refl(Z, z0));
                      const stepTr = coeHomotopyEqTerm(0, SX, Z, lhsFn, rhsFn, N, S, gx, refl(Z, z0));
                      const betaY = pushoutRecGlueEqApTerm(0, unitG, unitG, X, cU, cU, Y, () => y0, () => y0, (x0) => appG(m, x0), x);
                      const apLEq = eqAp(eqG(Y, y0, y0), eqG(Z, z0, z0), lamG('q', eqG(Y, y0, y0), (q) => eqAp(Y, Z, h, y0, y0, q)), eqAp(SX, Y, recY, N, S, gx), appG(m, x), betaY);
                      const betaZ = pushoutRecGlueEqApTerm(0, unitG, unitG, X, cU, cU, Z, () => z0, () => z0, (x0) => eqAp(Y, Z, h, y0, y0, appG(m, x0)), x);
                      const stepR = eqAp(eqG(Z, z0, z0), eqG(Z, z0, z0), lamG('r', eqG(Z, z0, z0), (r) => eqTrans(Z, z0, z0, z0, r, eqSym(Z, z0, z0, apL))), apR, apG, betaZ);
                      const stepL = eqAp(eqG(Z, z0, z0), eqG(Z, z0, z0), lamG('l', eqG(Z, z0, z0), (l) => eqTrans(Z, z0, z0, z0, apG, eqSym(Z, z0, z0, l))), apL, apG, apLEq);
                      return eqTrans(
                        eqG(Z, z0, z0),
                        lhsTr,
                        eqTrans(Z, z0, z0, z0, apG, eqSym(Z, z0, z0, apG)),
                        refl(Z, z0),
                        pathRightInvCancel(Z, z0, z0, apG),
                        eqTrans(eqG(Z, z0, z0), lhsTr, eqTrans(Z, z0, z0, z0, apG, eqSym(Z, z0, z0, apL)), eqTrans(Z, z0, z0, z0, apG, eqSym(Z, z0, z0, apG)), stepL, eqTrans(eqG(Z, z0, z0), lhsTr, eqTrans(Z, z0, z0, z0, apR, eqSym(Z, z0, z0, apL)), eqTrans(Z, z0, z0, z0, apG, eqSym(Z, z0, z0, apL)), stepR, stepTr)),
                      );
                    },
                    u,
                  ),
                );
                return piFunext('u', SX, () => Z, lhsFn, rhsFn, hom);
              }),
            ),
          ),
        ),
      ),
    ),
  );

  // `Smash.__xSmashS1NatToE` (`thmCore`, checked ONCE in < 50ms!)
  thmCore(
    'Smash.__xSmashS1NatToE',
    piG('Xpt', pointedGrpdG(0), (Xpt) =>
      piG('Ypt', pointedGrpdG(0), (Ypt) =>
        piG('Zpt', pointedGrpdG(0), (Zpt) =>
          piG('gPt', pointedMapG(Ypt, Zpt), (gPt) =>
            piG('fPt', pointedMapG(smashPointedG(Xpt, pointedCircleTerm), Ypt), (fPt) => {
              const XS1 = smashPointedG(Xpt, pointedCircleTerm);
              const SX = suspPointedG(Xpt);
              const toEY = fstG(appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, Ypt));
              const toEZ = fstG(appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, Zpt));
              return eqG(
                pointedMapG(SX, Zpt),
                appG(toEZ, pCompTerm(XS1, Ypt, Zpt, gPt, fPt)),
                pCompTerm(SX, Ypt, Zpt, gPt, appG(toEY, fPt)),
              );
            }),
          ),
        ),
      ),
    ),
    lamG('Xpt', pointedGrpdG(0), (Xpt) =>
      lamG('Ypt', pointedGrpdG(0), (Ypt) =>
        lamG('Zpt', pointedGrpdG(0), (Zpt) =>
          lamG('gPt', pointedMapG(Ypt, Zpt), (gPt) =>
            lamG('fPt', pointedMapG(smashPointedG(Xpt, pointedCircleTerm), Ypt), (fPt) => {
              const X = fstG(Xpt);
              const XS1 = smashPointedG(Xpt, pointedCircleTerm);
              const SX = suspPointedG(Xpt);
              const A = fstG(XS1);
              const a0 = sndG(XS1);
              const Y = fstG(Ypt);
              const y0 = sndG(Ypt);
              const Z = fstG(Zpt);
              const z0 = sndG(Zpt);
              const f = fstG(fPt);
              const pf = sndG(fPt);
              const g = fstG(gPt);
              const pg = sndG(gPt);

              const strictCase = (k: Term, h: Term): Term => {
                const yBase = appG(k, a0);
                const zBase = appG(h, yBase);
                const Y0 = mkPointedGrpd(Y, yBase, 0);
                const Z0 = mkPointedGrpd(Z, zBase, 0);
                const kPt = pairG('fn', arrG(A, Y), (fn) => eqG(Y, appG(fn, a0), yBase), k, refl(Y, yBase));
                const hk = lamG('a', A, (a) => appG(h, appG(k, a)));
                const hkPt = pairG('fn', arrG(A, Z), (fn) => eqG(Z, appG(fn, a0), zBase), hk, refl(Z, zBase));
                const hPt = pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, yBase), zBase), h, refl(Z, zBase));

                const toEY0 = fstG(appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, Y0));
                const toEZ0 = fstG(appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, Z0));
                const step1Y = fstG(appG(globalRef('Smash.smash_map_adj_equiv'), Xpt, pointedCircleTerm, Y0));
                const toLoopY = fstG(appG(globalRef('JoinSpectra.pointed_circle_map_equiv_loop'), Y, yBase));
                const mK = lamG('x', X, (x) => appG(toLoopY, appG(fstG(appG(step1Y, kPt)), x)));

                const lhsPm = appG(toEZ0, hkPt);
                const rhsPm = pCompTerm(SX, Y0, Z0, hPt, appG(toEY0, kPt));
                const fnEqSym = eqSym(
                  arrG(suspG(X), Z),
                  fstG(rhsPm),
                  fstG(lhsPm),
                  appG(globalRef('Smash.__suspRecPostcompEq'), X, Y, Z, yBase, h, mK),
                );
                return liftPointedMapEqTerm(suspG(X), suspNorth(X), Z, zBase, fstG(lhsPm), fstG(rhsPm), fnEqSym, refl(Z, zBase));
              };

              return appG(
                eqJ(
                  Y,
                  appG(f, a0),
                  ['yv', 'pyv'],
                  (yv, pyv) =>
                    piG('gv', arrG(Y, Z), (gv) =>
                      piG('zv', Z, (zv) =>
                        piG('pzv', eqG(Z, appG(gv, yv), zv), (pzv) => {
                          const YptV = mkPointedGrpd(Y, yv, 0);
                          const ZptV = mkPointedGrpd(Z, zv, 0);
                          const fPtV = pairG('fn', arrG(A, Y), (fn) => eqG(Y, appG(fn, a0), yv), f, pyv);
                          const gPtV = pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, yv), zv), gv, pzv);
                          const toEY = fstG(appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, YptV));
                          const toEZ = fstG(appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, ZptV));
                          return eqG(pointedMapG(SX, ZptV), appG(toEZ, pCompTerm(XS1, YptV, ZptV, gPtV, fPtV)), pCompTerm(SX, YptV, ZptV, gPtV, appG(toEY, fPtV)));
                        }),
                      ),
                    ),
                  lamG('gv', arrG(Y, Z), (gv) =>
                    lamG('zv', Z, (zv) =>
                      lamG('pzv', eqG(Z, appG(gv, appG(f, a0)), zv), (pzv) =>
                        eqJ(
                          Z,
                          appG(gv, appG(f, a0)),
                          ['zw', 'pzw'],
                          (zw, pzw) => {
                            const Ypt0 = mkPointedGrpd(Y, appG(f, a0), 0);
                            const ZptW = mkPointedGrpd(Z, zw, 0);
                            const fPt0 = pairG('fn', arrG(A, Y), (fn) => eqG(Y, appG(fn, a0), appG(f, a0)), f, refl(Y, appG(f, a0)));
                            const gPtW = pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, appG(f, a0)), zw), gv, pzw);
                            const toEY = fstG(appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, Ypt0));
                            const toEZ = fstG(appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt, ZptW));
                            return eqG(pointedMapG(SX, ZptW), appG(toEZ, pCompTerm(XS1, Ypt0, ZptW, gPtW, fPt0)), pCompTerm(SX, Ypt0, ZptW, gPtW, appG(toEY, fPt0)));
                          },
                          strictCase(f, gv),
                          zv,
                          pzv,
                        ),
                      ),
                    ),
                  ),
                  y0,
                  pf,
                ),
                g,
                z0,
                pg,
              );
            }),
          ),
        ),
      ),
    ),
  );

  // `Smash.__pointedYonedaEquiv` (`defCore` with opaque `thmCore` round-trips!)
  declareFastTypeEquiv(
    defCore,
    thmCore,
    'Smash.__pointedYonedaTypeEquiv',
    (k) =>
      piG('Apt', pointedGrpdG(0), (Apt) =>
        piG('Bpt', pointedGrpdG(0), (Bpt) =>
          piG('E', piG('Zpt', pointedGrpdG(0), (Zpt) => inverseDataG(pointedMapG(Apt, Zpt), pointedMapG(Bpt, Zpt))), (E) =>
            piG(
              'natE',
              piG('Ypt', pointedGrpdG(0), (Ypt) =>
                piG('Zpt', pointedGrpdG(0), (Zpt) =>
                  piG('gPt', pointedMapG(Ypt, Zpt), (gPt) =>
                    piG('fPt', pointedMapG(Apt, Ypt), (fPt) =>
                      eqG(
                        pointedMapG(Bpt, Zpt),
                        appG(fstG(appG(E, Zpt)), pCompTerm(Apt, Ypt, Zpt, gPt, fPt)),
                        pCompTerm(Bpt, Ypt, Zpt, gPt, appG(fstG(appG(E, Ypt)), fPt)),
                      ),
                    ),
                  ),
                ),
              ),
              (natE) => k([Apt, Bpt, E, natE]),
            ),
          ),
        ),
      ),
    (k) =>
      lamG('Apt', pointedGrpdG(0), (Apt) =>
        lamG('Bpt', pointedGrpdG(0), (Bpt) =>
          lamG('E', piG('Zpt', pointedGrpdG(0), (Zpt) => inverseDataG(pointedMapG(Apt, Zpt), pointedMapG(Bpt, Zpt))), (E) =>
            lamG(
              'natE',
              piG('Ypt', pointedGrpdG(0), (Ypt) =>
                piG('Zpt', pointedGrpdG(0), (Zpt) =>
                  piG('gPt', pointedMapG(Ypt, Zpt), (gPt) =>
                    piG('fPt', pointedMapG(Apt, Ypt), (fPt) =>
                      eqG(
                        pointedMapG(Bpt, Zpt),
                        appG(fstG(appG(E, Zpt)), pCompTerm(Apt, Ypt, Zpt, gPt, fPt)),
                        pCompTerm(Bpt, Ypt, Zpt, gPt, appG(fstG(appG(E, Ypt)), fPt)),
                      ),
                    ),
                  ),
                ),
              ),
              (natE) => k([Apt, Bpt, E, natE]),
            ),
          ),
        ),
      ),
    ([Apt, Bpt, E, natE]) => {
      const A = fstG(Apt!);
      const B = fstG(Bpt!);
      const EA = appG(E!, Apt!);
      const EB = appG(E!, Bpt!);
      const toEA = fstG(EA);
      const fromEA = fstG(sndG(EA));
      const leftEA = fstG(sndG(sndG(EA)));
      const toEB = fstG(EB);
      const fromEB = fstG(sndG(EB));
      const rightEB = sndG(sndG(sndG(EB)));
      const idA = pIdTerm(Apt!);
      const idB = pIdTerm(Bpt!);
      const psiPt = appG(toEA, idA);
      const phiPt = appG(fromEB, idB);
      const pmAA = pointedMapG(Apt!, Apt!);
      const pmBB = pointedMapG(Bpt!, Bpt!);

      const nat1 = appG(natE!, Apt!, Bpt!, phiPt, idA);
      const toEBPhi = appG(rightEB, idB);
      const compBAEqId = eqTrans(pmBB, pCompTerm(Bpt!, Apt!, Bpt!, phiPt, psiPt), appG(toEB, phiPt), idB, toEBPhi, eqSym(pmBB, appG(toEB, phiPt), pCompTerm(Bpt!, Apt!, Bpt!, phiPt, psiPt), nat1));
      const fnBAEq = eqAp(pmBB, arrG(B, B), lamG('m', pmBB, (m) => fstG(m)), pCompTerm(Bpt!, Apt!, Bpt!, phiPt, psiPt), idB, compBAEqId);
      const leftB = lamG('b', B, (b) => piHapply('_b', B, () => B, fstG(pCompTerm(Bpt!, Apt!, Bpt!, phiPt, psiPt)), lamG('z', B, (z) => z), fnBAEq, b));

      const compAB = pCompTerm(Apt!, Bpt!, Apt!, psiPt, phiPt);
      const nat2 = appG(natE!, Bpt!, Apt!, psiPt, phiPt);
      const stepPsiId = eqAp(pmBB, pointedMapG(Bpt!, Apt!), lamG('m', pmBB, (m) => pCompTerm(Bpt!, Bpt!, Apt!, psiPt, m)), appG(toEB, phiPt), idB, toEBPhi);
      const toEACompEq = eqTrans(pointedMapG(Bpt!, Apt!), appG(toEA, compAB), pCompTerm(Bpt!, Bpt!, Apt!, psiPt, appG(toEB, phiPt)), psiPt, stepPsiId, nat2);
      const apFrom = eqAp(pointedMapG(Bpt!, Apt!), pmAA, fromEA, appG(toEA, compAB), appG(toEA, idA), toEACompEq);
      const compABEqId = eqTrans(pmAA, compAB, appG(fromEA, appG(toEA, idA)), idA, appG(leftEA, idA), eqTrans(pmAA, compAB, appG(fromEA, appG(toEA, compAB)), appG(fromEA, appG(toEA, idA)), apFrom, eqSym(pmAA, appG(fromEA, appG(toEA, compAB)), compAB, appG(leftEA, compAB))));
      const fnABEq = eqAp(pmAA, arrG(A, A), lamG('m', pmAA, (m) => fstG(m)), compAB, idA, compABEqId);
      const rightA = lamG('a', A, (a) => piHapply('_a', A, () => A, fstG(compAB), lamG('z', A, (z) => z), fnABEq, a));

      return { A: B, B: A, toFn: fstG(psiPt), fromFn: fstG(phiPt), leftInv: leftB, rightInv: rightA };
    },
  );

  defCore(
    'Smash.susp_equiv_circle_smash',
    suspEquivCircleSmashTy,
    lamG('Xpt', pointedGrpdG(0), (Xpt) => {
      const XS1 = smashPointedG(Xpt, pointedCircleTerm);
      const SX = suspPointedG(Xpt);
      const E = appG(globalRef('Smash.__xSmashS1MapEquivSuspMap'), Xpt);
      const natE = appG(globalRef('Smash.__xSmashS1NatToE'), Xpt);
      const eqvBA = appG(globalRef('Smash.__pointedYonedaTypeEquiv'), XS1, SX, E, natE);
      const psiPt = appG(fstG(appG(E, XS1)), pIdTerm(XS1));
      const peSXToXS1 = pairG(
        'eqv',
        inverseDataG(fstG(SX), fstG(XS1)),
        (eqv0) => eqG(fstG(XS1), appG(fstG(eqv0), sndG(SX)), sndG(XS1)),
        eqvBA,
        sndG(psiPt),
      );
      return compPtEqv(
        SX,
        XS1,
        smashPointedG(pointedCircleTerm, Xpt),
        peSXToXS1,
        appG(globalRef('Smash.smash_comm_equiv'), Xpt, pointedCircleTerm),
      );
    }),
  );

  return env;
}

export function installExtAlgebraBridge(env: ElabEnv): ElabEnv {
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

  if (!env.tryGetDeclExact('ExtAlg.YonedaNonzeroCert')) {
    installExtAlgebraDefsWithCallback(defCore);

    const dualRes = computeYonedaCupProduct2(buildF2DualNumbersYonedaInput());
    const dualCert = buildYonedaCupCertWitnessTerm(dualRes);
    thmCore('ExtAlg.f2_dual_v_sq_nonzero_cert', dualCert.certTypeTerm, dualCert.certProofTerm);

    const k11Res = computeYonedaCupProduct2(buildKoszulF2xyYonedaInput(1, 1));
    const k11Cert = buildYonedaCupCertWitnessTerm(k11Res);
    thmCore('ExtAlg.koszul_f2xy_e1_sq_zero_cert', k11Cert.certTypeTerm, k11Cert.certProofTerm);

    const k22Res = computeYonedaCupProduct2(buildKoszulF2xyYonedaInput(2, 2));
    const k22Cert = buildYonedaCupCertWitnessTerm(k22Res);
    thmCore('ExtAlg.koszul_f2xy_e2_sq_zero_cert', k22Cert.certTypeTerm, k22Cert.certProofTerm);

    const k12Res = computeYonedaCupProduct2(buildKoszulF2xyYonedaInput(1, 2));
    const k12Cert = buildYonedaCupCertWitnessTerm(k12Res);
    thmCore('ExtAlg.koszul_f2xy_e1_e2_nonzero_cert', k12Cert.certTypeTerm, k12Cert.certProofTerm);
  }

  installExtAlgebraTacticOnly(env);
  return env;
}
