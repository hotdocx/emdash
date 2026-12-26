/**
 * Phase S1 Standard Library (`HoTT.Spectra` — Benchmark B1 & `NC-13a`):
 *   1. HoTT `Pushout(A, B, C, f, g)` Universal Mapping Equivalence (`0` axioms),
 *   2. Unreduced/Reduced Suspension `Susp(X)`, `Circle ≃ Susp(Bool)`, Pointed Suspension–Loop
 *      Adjunction `Map_*(Σ_* X_*, Y_*) ≃ Map_*(X_*, Ω_* Y_*)`, Cofiber Sequences & Puppe Map,
 *   3. Disjoint Basepoints `T_+ := (T + 1, inr tt)` & `(T_+ ->_* Y_*) ≃ (T -> Y)`,
 *   4. `Trunc0(X)` (`||X||_0` / `π_0`) Universal Property, `Trunc0(Circle) ≃ Unit`,
 *      `π_1(S^1) := Trunc0(base = base) ≃ Int`,
 *   5. `Prespectrum`, `OmegaSpectrum` (`Sp`), Shifts `Σ^n E`, Mapping Spectrum
 *      `map_Sp(Σ^∞ T_+, E) : OmegaSpectrum`, Homotopy Classes `[Σ^∞ T_+, Σ^n E]_Sp`,
 *      Master Cohomology Equivalence
 *        `E^n(T) := [Σ^∞ T_+, Σ^n E]_Sp ≃ π_{-n} map_Sp(Σ^∞ T_+, E) ≃ Trunc0(T -> E_n)`,
 *      and Concrete Eilenberg–MacLane Computations `H^0(1; Z) ≃ Z`, `H^0(S^0; Z) ≃ Z × Z`,
 *      `H^0(S^1; Z) ≃ Z`, `H^1(1; Z) ≃ 1`, `H^1(S^0; Z) ≃ 1`, `H^1(S^1; Z) ≃ Z`,
 *      `H^2(S^1; Z) ≃ 1` (`0` axioms!),
 *   6. Mandatory Soundness Controls `NC-13a`:
 *      - `eqAp` composition fusion preserved on `pushout-glue`,
 *      - `¬IsSetGrpd(Susp Bool)`,
 *      - `¬IsGroupoidGrpd(Susp Circle)` & `¬IsSetGrpd(Susp Circle)` (2-sphere has nontrivial `π_2`!),
 *      - Pointed vs. unpointed basepoint separation `H^0(1; Z) ≃ Z ≄ H^0(∅; Z) ≃ 1`.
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
  circleInd,
  circleIndLoopBeta,
  circleLoop,
  coeG,
  emptyElim,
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
  natElim,
  natG,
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
  succ,
  sumElim,
  sumG,
  trunc0G,
  trunc0In,
  trunc0Ind,
  trunc0IsSet,
  tt,
  uaIdLoop,
  uaIdLoopBeta,
  unitG,
  zero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  isSetFromInverseData,
  isSetGrpdG,
  mkInverseData,
  pathRightInvCancel,
  inverseDataG,
} from './equiv';
import { isGroupoidGrpdG } from './groupoidification';
import { unitIsSetProof } from './univalent_sip_dagger';
import { circleLoopSpaceG, installHottCircle, pathLeftInvCancel } from './hott_circle';
import {
  installJoinConesAndSpectra,
  loopPointedG,
  omegaSpectrumG,
  pointedEquivG,
  pointedGrpdG,
  pointedIntTerm,
  pointedMapG,
  shiftOmegaSpectrumFn,
} from './join_cones_spectra';
import { natZeroNeqSuccProof } from './nat_set';
import { installNatLemmas } from './nat_lemmas';
import { installPrelude } from './prelude';
import { intCarrierG, intZeroTerm } from './presented_modules_bridge';
import {
  compTypeEquiv,
  eqInSetIsProp,
  isPropGrpdG,
  piOfPropIsProp,
} from './weighted_limits';

const mkPt = (X: Term, x0: Term, level = 0): Term =>
  pairG('X', grpdU(level), (Xv) => Xv, X, x0);

export const symTypeEquiv = (A: Term, B: Term, eqv: Term): Term =>
  mkInverseData(
    B,
    A,
    fstG(sndG(eqv)),
    fstG(eqv),
    sndG(sndG(sndG(eqv))),
    fstG(sndG(sndG(eqv))),
  );

/**
 * Universe-polymorphic homotopy-transport lemma (`__coeHomotopyEqU`):
 * For `A : Grpd uA`, `B : Grpd uB`, `k1, k2 : A -> B`, `p : s0 =_A s1`, `q0 : k1 s0 =_B k2 s0`:
 *   `coe(uB, k1 s0 = k2 s0, k1 s1 = k2 s1, ap (s => k1 s = k2 s) p, q0)`
 *   `= eqTrans(B, k1 s1, k2 s0, k2 s1, ap k2 p, eqTrans(B, k1 s1, k1 s0, k2 s0, q0, sym(ap k1 p)))`.
 */
export function coeHomotopyEqTerm(
  uB: number,
  A: Term,
  B: Term,
  k1: Term,
  k2: Term,
  s0: Term,
  s1: Term,
  p: Term,
  q0: Term,
): Term {
  const fam = lamG('s', A, (s) => eqG(B, appG(k1, s), appG(k2, s)));
  return eqJ(
    A,
    s0,
    ['y', 'py'],
    (y, py) => {
      const lhs = coeG(
        uB,
        eqG(B, appG(k1, s0), appG(k2, s0)),
        eqG(B, appG(k1, y), appG(k2, y)),
        eqAp(A, grpdU(uB), fam, s0, y, py),
        q0,
      );
      const symAp1 = eqSym(B, appG(k1, s0), appG(k1, y), eqAp(A, B, k1, s0, y, py));
      const rhs = eqTrans(
        B,
        appG(k1, y),
        appG(k2, s0),
        appG(k2, y),
        eqAp(A, B, k2, s0, y, py),
        eqTrans(B, appG(k1, y), appG(k1, s0), appG(k2, s0), q0, symAp1),
      );
      return eqG(eqG(B, appG(k1, y), appG(k2, y)), lhs, rhs);
    },
    refl(eqG(B, appG(k1, s0), appG(k2, s0)), q0),
    s1,
    p,
  );
}

/** At a constant motive `_ => B`, `apd` equals `eqAp` (1-step `eqJ`). */
export function apdConstEqApTerm(
  uB: number,
  A: Term,
  B: Term,
  f: Term,
  x: Term,
  y: Term,
  p: Term,
): Term {
  const apdAt = (y0: Term, p0: Term): Term =>
    eqJ(
      A,
      x,
      ['y1', 'p1'],
      (y1, p1) =>
        eqG(
          B,
          coeG(uB, B, B, eqAp(A, grpdU(uB), lamG('_', A, () => B), x, y1, p1), appG(f, x)),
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
 * Lift a function equality `alpha : h1 =_{X -> G} h2` into pointed maps `Σ (fn : X -> G), fn x0 = z`
 * using `piHapply` (1-step `eqJ`, valid for ALL groupoids `X, G` at all homotopy levels!).
 */
function liftPointedMapEq(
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
  const pTyZ = pointedMapG(mkPt(X, x0, 0), mkPt(G, z, 0));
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

// ============================================================================
// 1. HoTT `Pushout` Recursor & Universal Mapping Property (`0` axioms)
// ============================================================================

export function pushoutRecTerm(
  uZ: number,
  A: Term,
  B: Term,
  C: Term,
  f: Term,
  g: Term,
  Z: Term,
  hA: (a: Term) => Term,
  hB: (b: Term) => Term,
  hGlue: (c: Term) => Term,
  scrutinee: Term,
): Term {
  return pushoutInd(uZ, A, B, C, f, g, '_u', () => Z, 'a', hA, 'b', hB, 'c', hGlue, scrutinee);
}

export function pushoutRecGlueEqApTerm(
  uZ: number,
  A: Term,
  B: Term,
  C: Term,
  f: Term,
  g: Term,
  Z: Term,
  hA: (a: Term) => Term,
  hB: (b: Term) => Term,
  hGlue: (c: Term) => Term,
  c: Term,
): Term {
  const P = pushoutG(A, B, C, f, g);
  const recFn = lamG('u', P, (u) => pushoutRecTerm(uZ, A, B, C, f, g, Z, hA, hB, hGlue, u));
  const fc = appG(f, c);
  const gc = appG(g, c);
  const inlFc = pushoutInl(A, B, C, f, g, fc);
  const inrGc = pushoutInr(A, B, C, f, g, gc);
  const glueC = pushoutGlue(A, B, C, f, g, c);
  const eqTy = eqG(Z, hA(fc), hB(gc));
  const rawBeta = pushoutIndGlueBeta(
    uZ,
    A,
    B,
    C,
    f,
    g,
    '_u',
    () => Z,
    'a',
    hA,
    'b',
    hB,
    'c0',
    hGlue,
    c,
  );
  const apdVal = eqJ(
    P,
    inlFc,
    ['y1', 'p1'],
    (y1, p1) =>
      eqG(
        Z,
        coeG(uZ, Z, Z, eqAp(P, grpdU(uZ), lamG('_', P, () => Z), inlFc, y1, p1), hA(fc)),
        appG(recFn, y1),
      ),
    refl(Z, hA(fc)),
    inrGc,
    glueC,
  );
  const apdEq = apdConstEqApTerm(uZ, P, Z, recFn, inlFc, inrGc, glueC);
  const apRec = eqAp(P, Z, recFn, inlFc, inrGc, glueC);
  return eqTrans(eqTy, apRec, apdVal, hGlue(c), rawBeta, eqSym(eqTy, apdVal, apRec, apdEq));
}

export function pushoutCoconeG(
  A: Term,
  B: Term,
  C: Term,
  f: Term,
  g: Term,
  Z: Term,
): Term {
  return sigmaG('hA', arrG(A, Z), (hA) =>
    sigmaG('hB', arrG(B, Z), (hB) =>
      piG('c', C, (c) => eqG(Z, appG(hA, appG(f, c)), appG(hB, appG(g, c)))),
    ),
  );
}

export const pushoutUniversalEquivTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', grpdU(0), (B) =>
    piG('C', grpdU(0), (C) =>
      piG('Z', grpdU(0), (Z) =>
        piG('f', arrG(C, A), (f) =>
          piG('g', arrG(C, B), (g) =>
            inverseDataG(arrG(pushoutG(A, B, C, f, g), Z), pushoutCoconeG(A, B, C, f, g, Z)),
          ),
        ),
      ),
    ),
  ),
);

export const pushoutUniversalEquivProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('C', grpdU(0), (C) =>
      lamG('Z', grpdU(0), (Z) =>
        lamG('f', arrG(C, A), (f) =>
          lamG('g', arrG(C, B), (g) => {
            const P = pushoutG(A, B, C, f, g);
            const mapTy = arrG(P, Z);
            const coconeTy = pushoutCoconeG(A, B, C, f, g, Z);
            const gluePiTy = (hA: Term, hB: Term): Term =>
              piG('c', C, (c) => eqG(Z, appG(hA, appG(f, c)), appG(hB, appG(g, c))));

            const toFn = lamG('k', mapTy, (k) => {
              const hA = lamG('a', A, (a) => appG(k, pushoutInl(A, B, C, f, g, a)));
              const hB = lamG('b', B, (b) => appG(k, pushoutInr(A, B, C, f, g, b)));
              const hG = lamG('c', C, (c) =>
                eqAp(
                  P,
                  Z,
                  k,
                  pushoutInl(A, B, C, f, g, appG(f, c)),
                  pushoutInr(A, B, C, f, g, appG(g, c)),
                  pushoutGlue(A, B, C, f, g, c),
                ),
              );
              return pairG(
                'hA',
                arrG(A, Z),
                (hAv) => sigmaG('hB', arrG(B, Z), (hBv) => gluePiTy(hAv, hBv)),
                hA,
                pairG('hB', arrG(B, Z), (hBv) => gluePiTy(hA, hBv), hB, hG),
              );
            });

            const fromFn = lamG('cc', coconeTy, (cc) => {
              const hA = fstG(cc);
              const hB = fstG(sndG(cc));
              const hG = sndG(sndG(cc));
              return lamG('u', P, (u) =>
                pushoutRecTerm(
                  0,
                  A,
                  B,
                  C,
                  f,
                  g,
                  Z,
                  (a) => appG(hA, a),
                  (b) => appG(hB, b),
                  (c) => appG(hG, c),
                  u,
                ),
              );
            });

            const rightInv = lamG('cc', coconeTy, (cc) => {
              const hA = fstG(cc);
              const hB = fstG(sndG(cc));
              const hG = sndG(sndG(cc));
              const recFn = appG(fromFn, cc);
              const apGlueFn = lamG('c', C, (c) =>
                eqAp(
                  P,
                  Z,
                  recFn,
                  pushoutInl(A, B, C, f, g, appG(f, c)),
                  pushoutInr(A, B, C, f, g, appG(g, c)),
                  pushoutGlue(A, B, C, f, g, c),
                ),
              );
              const gEq = piFunext(
                'c',
                C,
                (c) => eqG(Z, appG(hA, appG(f, c)), appG(hB, appG(g, c))),
                apGlueFn,
                hG,
                lamG('c', C, (c) =>
                  pushoutRecGlueEqApTerm(
                    0,
                    A,
                    B,
                    C,
                    f,
                    g,
                    Z,
                    (a) => appG(hA, a),
                    (b) => appG(hB, b),
                    (c0) => appG(hG, c0),
                    c,
                  ),
                ),
              );
              return eqAp(
                gluePiTy(hA, hB),
                coconeTy,
                lamG('hg', gluePiTy(hA, hB), (hg) =>
                  pairG(
                    'hA0',
                    arrG(A, Z),
                    (hAv) => sigmaG('hB0', arrG(B, Z), (hBv) => gluePiTy(hAv, hBv)),
                    hA,
                    pairG('hB0', arrG(B, Z), (hBv) => gluePiTy(hA, hBv), hB, hg),
                  ),
                ),
                apGlueFn,
                hG,
                gEq,
              );
            });

            const leftInv = lamG('k', mapTy, (k) => {
              const rFn = appG(fromFn, appG(toFn, k));
              const M = (u: Term): Term => eqG(Z, appG(rFn, u), appG(k, u));
              const hom = lamG('u', P, (u) =>
                pushoutInd(
                  0,
                  A,
                  B,
                  C,
                  f,
                  g,
                  'u',
                  M,
                  'a',
                  (a) => refl(Z, appG(k, pushoutInl(A, B, C, f, g, a))),
                  'b',
                  (b) => refl(Z, appG(k, pushoutInr(A, B, C, f, g, b))),
                  'c',
                  (c) => {
                    const fc = appG(f, c);
                    const gc = appG(g, c);
                    const inlFc = pushoutInl(A, B, C, f, g, fc);
                    const inrGc = pushoutInr(A, B, C, f, g, gc);
                    const glueC = pushoutGlue(A, B, C, f, g, c);
                    const kfc = appG(k, inlFc);
                    const kgc = appG(k, inrGc);
                    const apK = eqAp(P, Z, k, inlFc, inrGc, glueC);
                    const apR = eqAp(P, Z, rFn, inlFc, inrGc, glueC);
                    const lhsTr = coeG(
                      0,
                      M(inlFc),
                      M(inrGc),
                      eqAp(P, grpdU(0), lamG('w', P, M), inlFc, inrGc, glueC),
                      refl(Z, kfc),
                    );
                    const stepTr = coeHomotopyEqTerm(0, P, Z, rFn, k, inlFc, inrGc, glueC, refl(Z, kfc));
                    const betaR = pushoutRecGlueEqApTerm(
                      0,
                      A,
                      B,
                      C,
                      f,
                      g,
                      Z,
                      (a0) => appG(k, pushoutInl(A, B, C, f, g, a0)),
                      (b0) => appG(k, pushoutInr(A, B, C, f, g, b0)),
                      (c0) =>
                        eqAp(
                          P,
                          Z,
                          k,
                          pushoutInl(A, B, C, f, g, appG(f, c0)),
                          pushoutInr(A, B, C, f, g, appG(g, c0)),
                          pushoutGlue(A, B, C, f, g, c0),
                        ),
                      c,
                    );
                    const stepBeta = eqAp(
                      eqG(Z, kfc, kgc),
                      eqG(Z, kgc, kgc),
                      lamG('q', eqG(Z, kfc, kgc), (q) => eqTrans(Z, kgc, kfc, kgc, apK, eqSym(Z, kfc, kgc, q))),
                      apR,
                      apK,
                      betaR,
                    );
                    const cancel = pathRightInvCancel(Z, kfc, kgc, apK);
                    return eqTrans(
                      eqG(Z, kgc, kgc),
                      lhsTr,
                      eqTrans(Z, kgc, kfc, kgc, apK, eqSym(Z, kfc, kgc, apK)),
                      refl(Z, kgc),
                      cancel,
                      eqTrans(
                        eqG(Z, kgc, kgc),
                        lhsTr,
                        eqTrans(Z, kgc, kfc, kgc, apK, eqSym(Z, kfc, kgc, apR)),
                        eqTrans(Z, kgc, kfc, kgc, apK, eqSym(Z, kfc, kgc, apK)),
                        stepBeta,
                        stepTr,
                      ),
                    );
                  },
                  u,
                ),
              );
              return piFunext('u', P, () => Z, rFn, k, hom);
            });

            return mkInverseData(mapTy, coconeTy, toFn, fromFn, leftInv, rightInv);
          }),
        ),
      ),
    ),
  ),
);

// ============================================================================
// 2. Suspension `Susp(X)`, `Circle ≃ Susp(Bool)`, `Σ_* ⊣ Ω_*`, Cofibers, & `T_+`
// ============================================================================

export function suspG(X: Term): Term {
  const cUnit = lamG('_x', X, () => tt);
  return pushoutG(unitG, unitG, X, cUnit, cUnit);
}

export function suspNorth(X: Term): Term {
  const cUnit = lamG('_x', X, () => tt);
  return pushoutInl(unitG, unitG, X, cUnit, cUnit, tt);
}

export function suspSouth(X: Term): Term {
  const cUnit = lamG('_x', X, () => tt);
  return pushoutInr(unitG, unitG, X, cUnit, cUnit, tt);
}

export function suspMerid(X: Term, x: Term): Term {
  const cUnit = lamG('_x', X, () => tt);
  return pushoutGlue(unitG, unitG, X, cUnit, cUnit, x);
}

export function suspPointedG(Xpt: Term): Term {
  const X = fstG(Xpt);
  return mkPt(suspG(X), suspNorth(X), 0);
}

/**
 * **`Circle ≃ Susp(Bool)` (`circleEquivSuspBoolProof`, `0` axioms!)**:
 * `S^1` is equivalent to the suspension `Σ S^0 = Susp(Bool)`!
 */
export const circleEquivSuspBoolTy: Term = inverseDataG(circleG, suspG(boolG));

export const circleEquivSuspBoolProof: Term = (() => {
  const SB = suspG(boolG);
  const N = suspNorth(boolG);
  const S = suspSouth(boolG);
  const mTrue = suspMerid(boolG, boolTrue);
  const mFalse = suspMerid(boolG, boolFalse);
  const cUnit = lamG('_b', boolG, () => tt);

  // `loopS1 := mTrue ∙ mFalse⁻¹ : N =_{Susp Bool} N`
  const loopSB = eqTrans(SB, N, S, N, eqSym(SB, N, S, mFalse), mTrue);
  const toFn = lamG('x', circleG, (x) => circleInd(0, '_x', () => SB, N, loopSB, x));

  const glueToCircle = (b: Term): Term =>
    ifBool(circleLoopSpaceG, b, circleLoop, refl(circleG, circleBase));
  const fromFn = lamG('u', SB, (u) =>
    pushoutRecTerm(0, unitG, unitG, boolG, cUnit, cUnit, circleG, () => circleBase, () => circleBase, glueToCircle, u),
  );

  // `fromFn(toFn x) = x`:
  // At `base`: `refl`. On `loop`: `ap fromFn (ap toFn loop) = ap fromFn (mTrue ∙ mFalse⁻¹) = loop`!
  const compL = lamG('x', circleG, (x) => appG(fromFn, appG(toFn, x)));
  const ML = (x: Term): Term => eqG(circleG, appG(compL, x), x);
  const apToLoop = appG(globalRef('JoinSpectra.__circleRecLoopEqAp'), SB, N, loopSB); // `ap toFn loop = loopSB`
  const apFromOnLoopSB = (() => {
    const betaTrue = pushoutRecGlueEqApTerm(
      0,
      unitG,
      unitG,
      boolG,
      cUnit,
      cUnit,
      circleG,
      () => circleBase,
      () => circleBase,
      glueToCircle,
      boolTrue,
    );
    const betaFalse = pushoutRecGlueEqApTerm(
      0,
      unitG,
      unitG,
      boolG,
      cUnit,
      cUnit,
      circleG,
      () => circleBase,
      () => circleBase,
      glueToCircle,
      boolFalse,
    );
    const apFromMTrue = eqAp(SB, circleG, fromFn, N, S, mTrue);
    const apFromMFalse = eqAp(SB, circleG, fromFn, N, S, mFalse);
    // In `endash`, `eqAp(fromFn, eqTrans(eqSym mFalse, mTrue))` ≡ `eqTrans(eqSym(ap fromFn mFalse), ap fromFn mTrue)`!
    const stepFalse = eqAp(
      circleLoopSpaceG,
      circleLoopSpaceG,
      lamG('q', circleLoopSpaceG, (q) =>
        eqTrans(circleG, circleBase, circleBase, circleBase, eqSym(circleG, circleBase, circleBase, q), apFromMTrue),
      ),
      apFromMFalse,
      refl(circleG, circleBase),
      betaFalse,
    );
    return eqTrans(
      circleLoopSpaceG,
      eqAp(SB, circleG, fromFn, N, N, loopSB),
      apFromMTrue,
      circleLoop,
      betaTrue,
      stepFalse,
    );
  })();
  const apCompLLoop = eqTrans(
    circleLoopSpaceG,
    eqAp(circleG, circleG, compL, circleBase, circleBase, circleLoop),
    eqAp(SB, circleG, fromFn, N, N, loopSB),
    circleLoop,
    apFromOnLoopSB,
    eqAp(
      eqG(SB, N, N),
      circleLoopSpaceG,
      lamG('p', eqG(SB, N, N), (p) => eqAp(SB, circleG, fromFn, N, N, p)),
      eqAp(circleG, SB, toFn, circleBase, circleBase, circleLoop),
      loopSB,
      apToLoop,
    ),
  );
  const leftInv = lamG('x', circleG, (x) =>
    circleInd(
      0,
      'x',
      ML,
      refl(circleG, circleBase),
      (() => {
        const lhsTr = coeG(
          0,
          ML(circleBase),
          ML(circleBase),
          eqAp(circleG, grpdU(0), lamG('w', circleG, ML), circleBase, circleBase, circleLoop),
          refl(circleG, circleBase),
        );
        const stepTr = coeHomotopyEqTerm(
          0,
          circleG,
          circleG,
          compL,
          lamG('w', circleG, (w) => w),
          circleBase,
          circleBase,
          circleLoop,
          refl(circleG, circleBase),
        );
        const stepAp = eqAp(
          circleLoopSpaceG,
          circleLoopSpaceG,
          lamG('q', circleLoopSpaceG, (q) =>
            eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, eqSym(circleG, circleBase, circleBase, q)),
          ),
          eqAp(circleG, circleG, compL, circleBase, circleBase, circleLoop),
          circleLoop,
          apCompLLoop,
        );
        const cancel = pathRightInvCancel(circleG, circleBase, circleBase, circleLoop);
        return eqTrans(
          circleLoopSpaceG,
          lhsTr,
          eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, eqSym(circleG, circleBase, circleBase, circleLoop)),
          refl(circleG, circleBase),
          cancel,
          eqTrans(
            circleLoopSpaceG,
            lhsTr,
            eqTrans(
              circleG,
              circleBase,
              circleBase,
              circleBase,
              circleLoop,
              eqSym(circleG, circleBase, circleBase, eqAp(circleG, circleG, compL, circleBase, circleBase, circleLoop)),
            ),
            eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, eqSym(circleG, circleBase, circleBase, circleLoop)),
            stepAp,
            stepTr,
          ),
        );
      })(),
      x,
    ),
  );

  // `toFn(fromFn u) = u`:
  // `inl tt` (`N`): `refl(SB, N)`
  // `inr tt` (`S`): `mFalse : N = S`
  // `glue(b)` (`b : Bool`):
  //   - `b = false`: `ap compR mFalse = ap toFn (ap fromFn mFalse) = ap toFn refl = refl`,
  //     and `coe(..., refl) = mFalse ∙ refl ∙ refl⁻¹ = mFalse`!
  //   - `b = true`: `ap compR mTrue = ap toFn circleLoop = mTrue ∙ mFalse⁻¹`,
  //     and `coe(..., refl) = mTrue ∙ (mTrue ∙ mFalse⁻¹)⁻¹ = mTrue ∙ (mFalse ∙ mTrue⁻¹)` -> wait:
  //     in `M_R(u) = (compR u = u)`, at `u = N`, `h(N) = refl(SB, N)`, at `u = S`, `h(S) = mFalse : N = S`!
  //     So `pushoutPathOverGlueType` requires `coe(..., refl(SB, N)) = mFalse`!
  //     And by `coeHomotopyEqTerm`: `coe(..., refl(SB, N))` = `eqTrans(glue b, sym(ap compR (glue b)))`!
  //     - At `b = false`: `mFalse ∙ sym(ap compR mFalse) = mFalse ∙ refl = mFalse`!
  //     - At `b = true`: `mTrue ∙ sym(mTrue ∙ mFalse⁻¹) = mTrue ∙ (mFalse ∙ mTrue⁻¹)`? Wait: in `endash` `eqTrans(second, first)`:
  //       `loopSB = eqTrans(eqSym mFalse, mTrue)` has `first = mTrue : N = S` followed by `second = eqSym mFalse : S = N`!
  //       Its inverse `eqSym(loopSB)` has `first = mFalse : N = S` followed by `second = eqSym mTrue : S = N`!
  //       Followed by `mTrue : N = S`: `[mFalse, eqSym mTrue, mTrue]`!
  //       And `[eqSym mTrue, mTrue]` cancels by `pathRightInvCancel(SB, N, S, mTrue)` (`first = mTrue`? No: `eqTrans(second = mTrue, first = eqSym mTrue)` is `pathLeftInvCancel(SB, N, S, mTrue) : eqSym(mTrue) ∙ mTrue`? Check `pathLeftInvCancel` in `hott_circle.ts` line 89: `eqTrans(A, u, v0, u, eqSym(r0), r0)` has `first = r0 : u = v0`, `second = eqSym r0 : v0 = u`! Whereas here `first = eqSym mTrue : S = N` and `second = mTrue : N = S`! By `eqJ` on `r0 : N = S`, `eqTrans(SB, S, N, S, r0, eqSym(SB, N, S, r0)) = refl(SB, S)`!)
  //       Leaving `mFalse`!!
  const compR = lamG('u', SB, (u) => appG(toFn, appG(fromFn, u)));
  const MR = (u: Term): Term => eqG(SB, appG(compR, u), u);
  const invLeftThenRight = (r0: Term): Term =>
    eqJ(
      SB,
      N,
      ['y0', 'p0'],
      (y0, p0) => eqG(eqG(SB, y0, y0), eqTrans(SB, y0, N, y0, p0, eqSym(SB, N, y0, p0)), refl(SB, y0)),
      refl(eqG(SB, N, N), refl(SB, N)),
      S,
      r0,
    );
  const betaFromTrue = pushoutRecGlueEqApTerm(
    0,
    unitG,
    unitG,
    boolG,
    cUnit,
    cUnit,
    circleG,
    () => circleBase,
    () => circleBase,
    glueToCircle,
    boolTrue,
  );
  const betaFromFalse = pushoutRecGlueEqApTerm(
    0,
    unitG,
    unitG,
    boolG,
    cUnit,
    cUnit,
    circleG,
    () => circleBase,
    () => circleBase,
    glueToCircle,
    boolFalse,
  );
  const apCompRFalse = eqAp(
    circleLoopSpaceG,
    eqG(SB, N, N),
    lamG('q', circleLoopSpaceG, (q) => eqAp(circleG, SB, toFn, circleBase, circleBase, q)),
    eqAp(SB, circleG, fromFn, N, S, mFalse),
    refl(circleG, circleBase),
    betaFromFalse,
  );
  const apCompRTrue = eqTrans(
    eqG(SB, N, N),
    eqAp(SB, SB, compR, N, S, mTrue),
    eqAp(circleG, SB, toFn, circleBase, circleBase, circleLoop),
    loopSB,
    apToLoop,
    eqAp(
      circleLoopSpaceG,
      eqG(SB, N, N),
      lamG('q', circleLoopSpaceG, (q) => eqAp(circleG, SB, toFn, circleBase, circleBase, q)),
      eqAp(SB, circleG, fromFn, N, S, mTrue),
      circleLoop,
      betaFromTrue,
    ),
  );

  const rightInv = lamG('u', SB, (u) =>
    pushoutInd(
      0,
      unitG,
      unitG,
      boolG,
      cUnit,
      cUnit,
      'u',
      MR,
      '_a',
      () => refl(SB, N),
      '_b',
      () => mFalse,
      'b',
      (b) =>
        boolElim(
          'bv',
          (bv) =>
            eqG(
              eqG(SB, N, S),
              coeG(
                0,
                MR(N),
                MR(S),
                eqAp(SB, grpdU(0), lamG('w', SB, MR), N, S, suspMerid(boolG, bv)),
                refl(SB, N),
              ),
              mFalse,
            ),
          // `b = false`
          (() => {
            const lhsTr = coeG(
              0,
              MR(N),
              MR(S),
              eqAp(SB, grpdU(0), lamG('w', SB, MR), N, S, mFalse),
              refl(SB, N),
            );
            const stepTr = coeHomotopyEqTerm(0, SB, SB, compR, lamG('w', SB, (w) => w), N, S, mFalse, refl(SB, N));
            const stepAp = eqAp(
              eqG(SB, N, N),
              eqG(SB, N, S),
              lamG('q', eqG(SB, N, N), (q) => eqTrans(SB, N, N, S, mFalse, eqSym(SB, N, N, q))),
              eqAp(SB, SB, compR, N, S, mFalse),
              refl(SB, N),
              apCompRFalse,
            );
            return eqTrans(eqG(SB, N, S), lhsTr, eqTrans(SB, N, N, S, mFalse, eqSym(SB, N, N, eqAp(SB, SB, compR, N, S, mFalse))), mFalse, stepAp, stepTr);
          })(),
          // `b = true`
          (() => {
            const lhsTr = coeG(
              0,
              MR(N),
              MR(S),
              eqAp(SB, grpdU(0), lamG('w', SB, MR), N, S, mTrue),
              refl(SB, N),
            );
            const stepTr = coeHomotopyEqTerm(0, SB, SB, compR, lamG('w', SB, (w) => w), N, S, mTrue, refl(SB, N));
            const stepAp = eqAp(
              eqG(SB, N, N),
              eqG(SB, N, S),
              lamG('q', eqG(SB, N, N), (q) => eqTrans(SB, N, N, S, mTrue, eqSym(SB, N, N, q))),
              eqAp(SB, SB, compR, N, S, mTrue),
              loopSB,
              apCompRTrue,
            );
            // `eqTrans(mTrue, eqSym(loopSB))` ≡ `eqTrans(eqTrans(mTrue, eqSym mTrue), mFalse)` by VPathSpine associativity!
            const stepCancel = eqAp(
              eqG(SB, S, S),
              eqG(SB, N, S),
              lamG('r', eqG(SB, S, S), (r) => eqTrans(SB, N, S, S, r, mFalse)),
              eqTrans(SB, S, N, S, mTrue, eqSym(SB, N, S, mTrue)),
              refl(SB, S),
              invLeftThenRight(mTrue),
            );
            return eqTrans(
              eqG(SB, N, S),
              lhsTr,
              eqTrans(SB, N, N, S, mTrue, eqSym(SB, N, N, loopSB)),
              mFalse,
              stepCancel,
              eqTrans(
                eqG(SB, N, S),
                lhsTr,
                eqTrans(SB, N, N, S, mTrue, eqSym(SB, N, N, eqAp(SB, SB, compR, N, S, mTrue))),
                eqTrans(SB, N, N, S, mTrue, eqSym(SB, N, N, loopSB)),
                stepAp,
                stepTr,
              ),
            );
          })(),
          b,
        ),
      u,
    ),
  );

  return mkInverseData(circleG, SB, toFn, fromFn, leftInv, rightInv);
})();

/**
 * **Pointed Suspension–Loop Adjunction (`suspLoopAdjEquivProof`, `0` axioms!)**:
 * For ANY pointed groupoids `Xpt = (X, x0)` and `Ypt = (Y, y0)` in `PointedGrpd 0`
 * (at all homotopy dimensions, with zero truncation assumptions!):
 *   `PointedMap(SuspPointed Xpt, Ypt) ≃ PointedMap(Xpt, LoopPointed Ypt)`!
 */
export const suspLoopAdjEquivTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  piG('Ypt', pointedGrpdG(0), (Ypt) =>
    inverseDataG(pointedMapG(suspPointedG(Xpt), Ypt), pointedMapG(Xpt, loopPointedG(Ypt, 0))),
  ),
);

export const suspLoopAdjEquivProof: Term = lamG('Xpt', pointedGrpdG(0), (Xpt) =>
  lamG('Ypt', pointedGrpdG(0), (Ypt) => {
    const X = fstG(Xpt);
    const x0 = sndG(Xpt);
    const Y = fstG(Ypt);
    const y0 = sndG(Ypt);
    const SX = suspG(X);
    const N = suspNorth(X);
    const S = suspSouth(X);
    const cUnit = lamG('_x', X, () => tt);

    const pSuspTy = pointedMapG(suspPointedG(Xpt), Ypt);
    const spanTy = sigmaG('yS', Y, (yS) => arrG(X, eqG(Y, y0, yS)));
    const pLoopTy = pointedMapG(Xpt, loopPointedG(Ypt, 0));

    // Equivalence 1: `pSuspTy ≃ spanTy` (`Σ (yS : Y), X -> (y0 = yS)`)
    const toSpan = lamG('pm', pSuspTy, (pm) => {
      const k = fstG(pm);
      const pt = sndG(pm); // `k N = y0`
      const yS = appG(k, S);
      const meridFn = lamG('x', X, (x) =>
        eqTrans(Y, y0, appG(k, N), yS, eqAp(SX, Y, k, N, S, suspMerid(X, x)), eqSym(Y, appG(k, N), y0, pt)),
      );
      return pairG('yS', Y, (yv) => arrG(X, eqG(Y, y0, yv)), yS, meridFn);
    });

    const fromSpan = lamG('sp', spanTy, (sp) => {
      const yS = fstG(sp);
      const m = sndG(sp);
      const kFn = lamG('u', SX, (u) =>
        pushoutRecTerm(0, unitG, unitG, X, cUnit, cUnit, Y, () => y0, () => yS, (x) => appG(m, x), u),
      );
      return pairG('fn', arrG(SX, Y), (fn) => eqG(Y, appG(fn, N), y0), kFn, refl(Y, y0));
    });

    const rightSpan = lamG('sp', spanTy, (sp) => {
      const yS = fstG(sp);
      const m = sndG(sp);
      const kFn = fstG(appG(fromSpan, sp));
      const mRound = lamG('x', X, (x) => eqAp(SX, Y, kFn, N, S, suspMerid(X, x)));
      const mEq = piFunext(
        'x',
        X,
        () => eqG(Y, y0, yS),
        mRound,
        m,
        lamG('x', X, (x) =>
          pushoutRecGlueEqApTerm(0, unitG, unitG, X, cUnit, cUnit, Y, () => y0, () => yS, (x1) => appG(m, x1), x),
        ),
      );
      return eqAp(
        arrG(X, eqG(Y, y0, yS)),
        spanTy,
        lamG('mv', arrG(X, eqG(Y, y0, yS)), (mv) => pairG('yS0', Y, (yv) => arrG(X, eqG(Y, y0, yv)), yS, mv)),
        mRound,
        m,
        mEq,
      );
    });

    const leftSpan = lamG('pm', pSuspTy, (pm) => {
      const k = fstG(pm);
      const pt = sndG(pm);
      const kN = appG(k, N);
      const kS = appG(k, S);
      // Refl case at `y0' = kN, pt' = refl(Y, kN)`:
      const rFn0 = lamG('u', SX, (u) =>
        pushoutRecTerm(
          0,
          unitG,
          unitG,
          X,
          cUnit,
          cUnit,
          Y,
          () => kN,
          () => kS,
          (x) => eqAp(SX, Y, k, N, S, suspMerid(X, x)),
          u,
        ),
      );
      const M0 = (u: Term): Term => eqG(Y, appG(rFn0, u), appG(k, u));
      const hom0 = lamG('u', SX, (u) =>
        pushoutInd(
          0,
          unitG,
          unitG,
          X,
          cUnit,
          cUnit,
          'u',
          M0,
          '_a',
          () => refl(Y, kN),
          '_b',
          () => refl(Y, kS),
          'x',
          (x) => {
            const mx = suspMerid(X, x);
            const apK = eqAp(SX, Y, k, N, S, mx);
            const apR = eqAp(SX, Y, rFn0, N, S, mx);
            const lhsTr = coeG(
              0,
              M0(N),
              M0(S),
              eqAp(SX, grpdU(0), lamG('w', SX, M0), N, S, mx),
              refl(Y, kN),
            );
            const stepTr = coeHomotopyEqTerm(0, SX, Y, rFn0, k, N, S, mx, refl(Y, kN));
            const betaR = pushoutRecGlueEqApTerm(
              0,
              unitG,
              unitG,
              X,
              cUnit,
              cUnit,
              Y,
              () => kN,
              () => kS,
              (x1) => eqAp(SX, Y, k, N, S, suspMerid(X, x1)),
              x,
            );
            const stepBeta = eqAp(
              eqG(Y, kN, kS),
              eqG(Y, kS, kS),
              lamG('q', eqG(Y, kN, kS), (q) => eqTrans(Y, kS, kN, kS, apK, eqSym(Y, kN, kS, q))),
              apR,
              apK,
              betaR,
            );
            return eqTrans(
              eqG(Y, kS, kS),
              lhsTr,
              eqTrans(Y, kS, kN, kS, apK, eqSym(Y, kN, kS, apK)),
              refl(Y, kS),
              pathRightInvCancel(Y, kN, kS, apK),
              eqTrans(
                eqG(Y, kS, kS),
                lhsTr,
                eqTrans(Y, kS, kN, kS, apK, eqSym(Y, kN, kS, apR)),
                eqTrans(Y, kS, kN, kS, apK, eqSym(Y, kN, kS, apK)),
                stepBeta,
                stepTr,
              ),
            );
          },
          u,
        ),
      );
      const alpha0 = piFunext('u', SX, () => Y, rFn0, k, hom0);
      const reflCase0 = liftPointedMapEq(SX, N, Y, kN, rFn0, k, alpha0, refl(Y, kN));

      return eqJ(
        Y,
        kN,
        ['z', 'pz'],
        (z, pz) => {
          const pTyZ = pointedMapG(suspPointedG(Xpt), mkPt(Y, z, 0));
          const mZ = lamG('x', X, (x) =>
            eqTrans(Y, z, kN, kS, eqAp(SX, Y, k, N, S, suspMerid(X, x)), eqSym(Y, kN, z, pz)),
          );
          const kRound = lamG('u', SX, (u) =>
            pushoutRecTerm(0, unitG, unitG, X, cUnit, cUnit, Y, () => z, () => kS, (x) => appG(mZ, x), u),
          );
          return eqG(
            pTyZ,
            pairG('fn', arrG(SX, Y), (fn) => eqG(Y, appG(fn, N), z), kRound, refl(Y, z)),
            pairG('fn', arrG(SX, Y), (fn) => eqG(Y, appG(fn, N), z), k, pz),
          );
        },
        reflCase0,
        y0,
        pt,
      );
    });

    const eq1 = mkInverseData(pSuspTy, spanTy, toSpan, fromSpan, leftSpan, rightSpan);

    // Equivalence 2 & 3 via double based-singleton contraction (`spanTy ≃ midNTy ≃ pLoopTy`):
    const fiberF = (yS: Term, p0: Term): Term =>
      sigmaG('m', arrG(X, eqG(Y, y0, yS)), (m) => eqG(eqG(Y, y0, yS), appG(m, x0), p0));
    const midNTy = sigmaG('yS', Y, (yS) => sigmaG('p0', eqG(Y, y0, yS), (p0) => fiberF(yS, p0)));

    const spanToMid = lamG('sp', spanTy, (sp) => {
      const yS = fstG(sp);
      const m = sndG(sp);
      const mx0 = appG(m, x0);
      return pairG(
        'yS',
        Y,
        (yv) => sigmaG('p0', eqG(Y, y0, yv), (p0) => fiberF(yv, p0)),
        yS,
        pairG(
          'p0',
          eqG(Y, y0, yS),
          (p0) => fiberF(yS, p0),
          mx0,
          pairG('m', arrG(X, eqG(Y, y0, yS)), (mv) => eqG(eqG(Y, y0, yS), appG(mv, x0), mx0), m, refl(eqG(Y, y0, yS), mx0)),
        ),
      );
    });

    const midToSpan = lamG('n', midNTy, (n) =>
      pairG('yS', Y, (yv) => arrG(X, eqG(Y, y0, yv)), fstG(n), fstG(sndG(sndG(n)))),
    );

    const leftSpanMid = lamG('sp', spanTy, (sp) => refl(spanTy, sp));
    const rightSpanMid = lamG('n', midNTy, (n) => {
      const yS = fstG(n);
      const p0 = fstG(sndG(n));
      const m = fstG(sndG(sndG(n)));
      const q = sndG(sndG(sndG(n))); // `m x0 = p0`
      const innerTy = sigmaG('p1', eqG(Y, y0, yS), (p1) => fiberF(yS, p1));
      const mx0 = appG(m, x0);
      const innerEq = eqJ(
        eqG(Y, y0, yS),
        mx0,
        ['p1', 'q1'],
        (p1, q1) =>
          eqG(
            innerTy,
            pairG(
              'p',
              eqG(Y, y0, yS),
              (pv) => fiberF(yS, pv),
              mx0,
              pairG('mv', arrG(X, eqG(Y, y0, yS)), (mv) => eqG(eqG(Y, y0, yS), appG(mv, x0), mx0), m, refl(eqG(Y, y0, yS), mx0)),
            ),
            pairG(
              'p',
              eqG(Y, y0, yS),
              (pv) => fiberF(yS, pv),
              p1,
              pairG('mv', arrG(X, eqG(Y, y0, yS)), (mv) => eqG(eqG(Y, y0, yS), appG(mv, x0), p1), m, q1),
            ),
          ),
        refl(
          innerTy,
          pairG(
            'p',
            eqG(Y, y0, yS),
            (pv) => fiberF(yS, pv),
            mx0,
            pairG('mv', arrG(X, eqG(Y, y0, yS)), (mv) => eqG(eqG(Y, y0, yS), appG(mv, x0), mx0), m, refl(eqG(Y, y0, yS), mx0)),
          ),
        ),
        p0,
        q,
      );
      return eqAp(
        innerTy,
        midNTy,
        lamG('w', innerTy, (w) => pairG('yv', Y, (yv) => sigmaG('p', eqG(Y, y0, yv), (pv) => fiberF(yv, pv)), yS, w)),
        sndG(appG(spanToMid, appG(midToSpan, n))),
        sndG(n),
        innerEq,
      );
    });
    const eq2 = mkInverseData(spanTy, midNTy, spanToMid, midToSpan, leftSpanMid, rightSpanMid);

    // Contract `(yS : Y, p0 : y0 =_Y yS)` onto `(y0, refl(Y, y0))`:
    // Note `fiberF(y0, refl(Y, y0)) ≡ pLoopTy` judgmentally!
    const midToLoop = lamG('n', midNTy, (n) => {
      const yS = fstG(n);
      const p0 = fstG(sndG(n));
      const mq = sndG(sndG(n));
      return appG(
        eqJ(
          Y,
          y0,
          ['y1', 'p1'],
          (y1, p1) => arrG(fiberF(y1, p1), pLoopTy),
          lamG('w', pLoopTy, (w) => w),
          yS,
          p0,
        ),
        mq,
      );
    });

    const loopToMid = lamG('w', pLoopTy, (w) =>
      pairG(
        'yS',
        Y,
        (yv) => sigmaG('p0', eqG(Y, y0, yv), (p0) => fiberF(yv, p0)),
        y0,
        pairG('p0', eqG(Y, y0, y0), (p0) => fiberF(y0, p0), refl(Y, y0), w),
      ),
    );

    const rightMidLoop = lamG('w', pLoopTy, (w) => refl(pLoopTy, w));
    const leftMidLoop = lamG('n', midNTy, (n) => {
      const yS = fstG(n);
      const p0 = fstG(sndG(n));
      const mq = sndG(sndG(n));
      return appG(
        eqJ(
          Y,
          y0,
          ['y1', 'p1'],
          (y1, p1) =>
            piG('mq1', fiberF(y1, p1), (mq1) => {
              const n1 = pairG(
                'yv',
                Y,
                (yv) => sigmaG('pv', eqG(Y, y0, yv), (pv) => fiberF(yv, pv)),
                y1,
                pairG('pv', eqG(Y, y0, y1), (pv) => fiberF(y1, pv), p1, mq1),
              );
              return eqG(midNTy, appG(loopToMid, appG(midToLoop, n1)), n1);
            }),
          lamG('w', pLoopTy, (w) => refl(midNTy, appG(loopToMid, w))),
          yS,
          p0,
        ),
        mq,
      );
    });
    const eq3 = mkInverseData(midNTy, pLoopTy, midToLoop, loopToMid, leftMidLoop, rightMidLoop);

    return compTypeEquiv(pSuspTy, midNTy, pLoopTy, compTypeEquiv(pSuspTy, spanTy, midNTy, eq1, eq2), eq3);
  }),
);

/**
 * **Cofiber `Cofib(f) := Pushout(Unit, B, A, _ => tt, f)` & Puppe Map `Cofib(f) -> Susp(A)` (`0` axioms!)**.
 */
export function cofiberG(A: Term, B: Term, f: Term): Term {
  return pushoutG(unitG, B, A, lamG('_a', A, () => tt), f);
}

export function cofiberBase(A: Term, B: Term, f: Term): Term {
  return pushoutInl(unitG, B, A, lamG('_a', A, () => tt), f, tt);
}

export function cofiberIncl(A: Term, B: Term, f: Term): Term {
  return lamG('b', B, (b) => pushoutInr(unitG, B, A, lamG('_a', A, () => tt), f, b));
}

export function cofiberPointedG(A: Term, B: Term, f: Term): Term {
  return mkPt(cofiberG(A, B, f), cofiberBase(A, B, f), 0);
}

export const cofiberPuppeToSuspTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', grpdU(0), (B) =>
    piG('f', arrG(A, B), (f) => pointedMapG(cofiberPointedG(A, B, f), mkPt(suspG(A), suspNorth(A), 0))),
  ),
);

export const cofiberPuppeToSuspDef: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('f', arrG(A, B), (f) => {
      const Cof = cofiberG(A, B, f);
      const SA = suspG(A);
      const cA = lamG('_a', A, () => tt);
      const fn = lamG('u', Cof, (u) =>
        pushoutRecTerm(
          0,
          unitG,
          B,
          A,
          cA,
          f,
          SA,
          () => suspNorth(A),
          () => suspSouth(A),
          (a) => suspMerid(A, a),
          u,
        ),
      );
      return pairG('fn', arrG(Cof, SA), (fnv) => eqG(SA, appG(fnv, cofiberBase(A, B, f)), suspNorth(A)), fn, refl(SA, suspNorth(A)));
    }),
  ),
);

/**
 * **Cofiber Exactness / Nullhomotopy Universal Property (`cofiberMapEquivProof`, `0` axioms!)**:
 *   `PointedMap(CofiberPointed(A, B, f), (Z, z0)) ≃ Σ (hB : B -> Z), Π (a : A), z0 =_Z hB(f a)`.
 */
export const cofiberMapEquivTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', grpdU(0), (B) =>
    piG('f', arrG(A, B), (f) =>
      piG('Zpt', pointedGrpdG(0), (Zpt) =>
        inverseDataG(
          pointedMapG(cofiberPointedG(A, B, f), Zpt),
          sigmaG('hB', arrG(B, fstG(Zpt)), (hB) =>
            piG('a', A, (a) => eqG(fstG(Zpt), sndG(Zpt), appG(hB, appG(f, a)))),
          ),
        ),
      ),
    ),
  ),
);

export const cofiberMapEquivProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('f', arrG(A, B), (f) =>
      lamG('Zpt', pointedGrpdG(0), (Zpt) => {
        const Z = fstG(Zpt);
        const z0 = sndG(Zpt);
        const cA = lamG('_a', A, () => tt);
        const Cof = cofiberG(A, B, f);
        const baseC = cofiberBase(A, B, f);
        const pMapTy = pointedMapG(cofiberPointedG(A, B, f), Zpt);
        const nullTy = sigmaG('hB', arrG(B, Z), (hB) =>
          piG('a', A, (a) => eqG(Z, z0, appG(hB, appG(f, a)))),
        );

        const toFn = lamG('pm', pMapTy, (pm) => {
          const k = fstG(pm);
          const pt = sndG(pm); // `k baseC = z0`
          const hB = lamG('b', B, (b) => appG(k, pushoutInr(unitG, B, A, cA, f, b)));
          const nh = lamG('a', A, (a) =>
            eqTrans(
              Z,
              z0,
              appG(k, baseC),
              appG(hB, appG(f, a)),
              eqAp(Cof, Z, k, baseC, pushoutInr(unitG, B, A, cA, f, appG(f, a)), pushoutGlue(unitG, B, A, cA, f, a)),
              eqSym(Z, appG(k, baseC), z0, pt),
            ),
          );
          return pairG('hB', arrG(B, Z), (hv) => piG('a', A, (a) => eqG(Z, z0, appG(hv, appG(f, a)))), hB, nh);
        });

        const fromFn = lamG('nd', nullTy, (nd) => {
          const hB = fstG(nd);
          const nh = sndG(nd);
          const kFn = lamG('u', Cof, (u) =>
            pushoutRecTerm(0, unitG, B, A, cA, f, Z, () => z0, (b) => appG(hB, b), (a) => appG(nh, a), u),
          );
          return pairG('fn', arrG(Cof, Z), (fn) => eqG(Z, appG(fn, baseC), z0), kFn, refl(Z, z0));
        });

        const rightInv = lamG('nd', nullTy, (nd) => {
          const hB = fstG(nd);
          const nh = sndG(nd);
          const kFn = fstG(appG(fromFn, nd));
          const nhRound = lamG('a', A, (a) =>
            eqAp(Cof, Z, kFn, baseC, pushoutInr(unitG, B, A, cA, f, appG(f, a)), pushoutGlue(unitG, B, A, cA, f, a)),
          );
          const nhEq = piFunext(
            'a',
            A,
            (a) => eqG(Z, z0, appG(hB, appG(f, a))),
            nhRound,
            nh,
            lamG('a', A, (a) =>
              pushoutRecGlueEqApTerm(0, unitG, B, A, cA, f, Z, () => z0, (b) => appG(hB, b), (a1) => appG(nh, a1), a),
            ),
          );
          return eqAp(
            piG('a', A, (a) => eqG(Z, z0, appG(hB, appG(f, a)))),
            nullTy,
            lamG('nhv', piG('a', A, (a) => eqG(Z, z0, appG(hB, appG(f, a)))), (nhv) =>
              pairG('hB0', arrG(B, Z), (hv) => piG('a', A, (a) => eqG(Z, z0, appG(hv, appG(f, a)))), hB, nhv),
            ),
            nhRound,
            nh,
            nhEq,
          );
        });

        const leftInv = lamG('pm', pMapTy, (pm) => {
          const k = fstG(pm);
          const pt = sndG(pm);
          const k0 = appG(k, baseC);
          const rFn0 = lamG('u', Cof, (u) =>
            pushoutRecTerm(
              0,
              unitG,
              B,
              A,
              cA,
              f,
              Z,
              () => k0,
              (b) => appG(k, pushoutInr(unitG, B, A, cA, f, b)),
              (a) => eqAp(Cof, Z, k, baseC, pushoutInr(unitG, B, A, cA, f, appG(f, a)), pushoutGlue(unitG, B, A, cA, f, a)),
              u,
            ),
          );
          const M0 = (u: Term): Term => eqG(Z, appG(rFn0, u), appG(k, u));
          const hom0 = lamG('u', Cof, (u) =>
            pushoutInd(
              0,
              unitG,
              B,
              A,
              cA,
              f,
              'u',
              M0,
              '_u',
              () => refl(Z, k0),
              'b',
              (b) => refl(Z, appG(k, pushoutInr(unitG, B, A, cA, f, b))),
              'a',
              (a) => {
                const inrFa = pushoutInr(unitG, B, A, cA, f, appG(f, a));
                const ga = pushoutGlue(unitG, B, A, cA, f, a);
                const kfa = appG(k, inrFa);
                const apK = eqAp(Cof, Z, k, baseC, inrFa, ga);
                const apR = eqAp(Cof, Z, rFn0, baseC, inrFa, ga);
                const lhsTr = coeG(0, M0(baseC), M0(inrFa), eqAp(Cof, grpdU(0), lamG('w', Cof, M0), baseC, inrFa, ga), refl(Z, k0));
                const stepTr = coeHomotopyEqTerm(0, Cof, Z, rFn0, k, baseC, inrFa, ga, refl(Z, k0));
                const betaR = pushoutRecGlueEqApTerm(
                  0,
                  unitG,
                  B,
                  A,
                  cA,
                  f,
                  Z,
                  () => k0,
                  (b0) => appG(k, pushoutInr(unitG, B, A, cA, f, b0)),
                  (a0) => eqAp(Cof, Z, k, baseC, pushoutInr(unitG, B, A, cA, f, appG(f, a0)), pushoutGlue(unitG, B, A, cA, f, a0)),
                  a,
                );
                const stepBeta = eqAp(
                  eqG(Z, k0, kfa),
                  eqG(Z, kfa, kfa),
                  lamG('q', eqG(Z, k0, kfa), (q) => eqTrans(Z, kfa, k0, kfa, apK, eqSym(Z, k0, kfa, q))),
                  apR,
                  apK,
                  betaR,
                );
                return eqTrans(
                  eqG(Z, kfa, kfa),
                  lhsTr,
                  eqTrans(Z, kfa, k0, kfa, apK, eqSym(Z, k0, kfa, apK)),
                  refl(Z, kfa),
                  pathRightInvCancel(Z, k0, kfa, apK),
                  eqTrans(
                    eqG(Z, kfa, kfa),
                    lhsTr,
                    eqTrans(Z, kfa, k0, kfa, apK, eqSym(Z, k0, kfa, apR)),
                    eqTrans(Z, kfa, k0, kfa, apK, eqSym(Z, k0, kfa, apK)),
                    stepBeta,
                    stepTr,
                  ),
                );
              },
              u,
            ),
          );
          const alpha0 = piFunext('u', Cof, () => Z, rFn0, k, hom0);
          const reflCase0 = liftPointedMapEq(Cof, baseC, Z, k0, rFn0, k, alpha0, refl(Z, k0));
          return eqJ(
            Z,
            k0,
            ['z', 'pz'],
            (z, pz) => {
              const pTyZ = pointedMapG(cofiberPointedG(A, B, f), mkPt(Z, z, 0));
              const nhZ = lamG('a', A, (a) =>
                eqTrans(
                  Z,
                  z,
                  k0,
                  appG(k, pushoutInr(unitG, B, A, cA, f, appG(f, a))),
                  eqAp(Cof, Z, k, baseC, pushoutInr(unitG, B, A, cA, f, appG(f, a)), pushoutGlue(unitG, B, A, cA, f, a)),
                  eqSym(Z, k0, z, pz),
                ),
              );
              const kRound = lamG('u', Cof, (u) =>
                pushoutRecTerm(
                  0,
                  unitG,
                  B,
                  A,
                  cA,
                  f,
                  Z,
                  () => z,
                  (b) => appG(k, pushoutInr(unitG, B, A, cA, f, b)),
                  (a) => appG(nhZ, a),
                  u,
                ),
              );
              return eqG(
                pTyZ,
                pairG('fn', arrG(Cof, Z), (fn) => eqG(Z, appG(fn, baseC), z), kRound, refl(Z, z)),
                pairG('fn', arrG(Cof, Z), (fn) => eqG(Z, appG(fn, baseC), z), k, pz),
              );
            },
            reflCase0,
            z0,
            pt,
          );
        });

        return mkInverseData(pMapTy, nullTy, toFn, fromFn, leftInv, rightInv);
      }),
    ),
  ),
);

/**
 * **Disjoint Basepoint `T_+ := (T + 1, inr tt)` & `(T_+ ->_* Y_*) ≃ (T -> Y)` (`0` axioms!)**.
 */
export function addDisjointBasepointG(T: Term): Term {
  return mkPt(sumG(T, unitG), inr(T, unitG, tt), 0);
}

export const disjointBasepointAdjEquivTy: Term = piG('T', grpdU(0), (T) =>
  piG('Ypt', pointedGrpdG(0), (Ypt) =>
    inverseDataG(pointedMapG(addDisjointBasepointG(T), Ypt), arrG(T, fstG(Ypt))),
  ),
);

export const disjointBasepointAdjEquivProof: Term = lamG('T', grpdU(0), (T) =>
  lamG('Ypt', pointedGrpdG(0), (Ypt) => {
    const Y = fstG(Ypt);
    const y0 = sndG(Ypt);
    const Tplus = sumG(T, unitG);
    const basePt = inr(T, unitG, tt);
    const pMapTy = pointedMapG(addDisjointBasepointG(T), Ypt);
    const unptTy = arrG(T, Y);

    const toFn = lamG('pm', pMapTy, (pm) => lamG('t', T, (t) => appG(fstG(pm), inl(T, unitG, t))));
    const fromFn = lamG('h', unptTy, (h) => {
      const kFn = lamG('s', Tplus, (s) =>
        sumElim(T, unitG, '_s', () => Y, 't', (t) => appG(h, t), '_u', () => y0, s),
      );
      return pairG('fn', arrG(Tplus, Y), (fn) => eqG(Y, appG(fn, basePt), y0), kFn, refl(Y, y0));
    });

    const rightInv = lamG('h', unptTy, (h) => refl(unptTy, h));
    const leftInv = lamG('pm', pMapTy, (pm) => {
      const k = fstG(pm);
      const pt = sndG(pm);
      const k0 = appG(k, basePt);
      const rFn0 = lamG('s', Tplus, (s) =>
        sumElim(T, unitG, '_s', () => Y, 't', (t) => appG(k, inl(T, unitG, t)), '_u', () => k0, s),
      );
      const hom0 = lamG('s', Tplus, (s) =>
        sumElim(
          T,
          unitG,
          'sv',
          (sv) => eqG(Y, appG(rFn0, sv), appG(k, sv)),
          't',
          (t) => refl(Y, appG(k, inl(T, unitG, t))),
          '_u',
          () => refl(Y, k0),
          s,
        ),
      );
      const alpha0 = piFunext('s', Tplus, () => Y, rFn0, k, hom0);
      const reflCase0 = liftPointedMapEq(Tplus, basePt, Y, k0, rFn0, k, alpha0, refl(Y, k0));
      return eqJ(
        Y,
        k0,
        ['z', 'pz'],
        (z, pz) => {
          const pTyZ = pointedMapG(addDisjointBasepointG(T), mkPt(Y, z, 0));
          const kRound = lamG('s', Tplus, (s) =>
            sumElim(T, unitG, '_s', () => Y, 't', (t) => appG(k, inl(T, unitG, t)), '_u', () => z, s),
          );
          return eqG(
            pTyZ,
            pairG('fn', arrG(Tplus, Y), (fn) => eqG(Y, appG(fn, basePt), z), kRound, refl(Y, z)),
            pairG('fn', arrG(Tplus, Y), (fn) => eqG(Y, appG(fn, basePt), z), k, pz),
          );
        },
        reflCase0,
        y0,
        pt,
      );
    });

    return mkInverseData(pMapTy, unptTy, toFn, fromFn, leftInv, rightInv);
  }),
);

// ============================================================================
// 3. `Trunc0(X)` (`π_0`) Universal Property, Functoriality, & `π_0(S^1) ≃ 1`, `π_1(S^1) ≃ Z`
// ============================================================================

export const trunc0UniversalEquivTy: Term = piG('X', grpdU(0), (X) =>
  piG('S', grpdU(0), (S) => arrG(isSetGrpdG(S), inverseDataG(arrG(trunc0G(X), S), arrG(X, S)))),
);

export const trunc0UniversalEquivProof: Term = lamG('X', grpdU(0), (X) =>
  lamG('S', grpdU(0), (S) =>
    lamG('hSetS', isSetGrpdG(S), (hSetS) => {
      const TX = trunc0G(X);
      const mapTX = arrG(TX, S);
      const mapX = arrG(X, S);

      const toFn = lamG('g', mapTX, (g) => lamG('x', X, (x) => appG(g, trunc0In(X, x))));
      const fromFn = lamG('f', mapX, (f) =>
        lamG('u', TX, (u) => trunc0Ind(0, X, '_u', () => S, lamG('_u', TX, () => hSetS), 'x', (x) => appG(f, x), u)),
      );

      const rightInv = lamG('f', mapX, (f) => refl(mapX, f));
      const leftInv = lamG('g', mapTX, (g) => {
        const rFn = appG(fromFn, appG(toFn, g));
        const M = (u: Term): Term => eqG(S, appG(rFn, u), appG(g, u));
        const isSetM = lamG('u', TX, (u) =>
          appG(
            globalRef('JoinSpectra.__propIsSet'),
            M(u),
            eqInSetIsProp(S, hSetS, appG(rFn, u), appG(g, u)),
          ),
        );
        const hom = lamG('u', TX, (u) =>
          trunc0Ind(0, X, 'u', M, isSetM, 'x', (x) => refl(S, appG(g, trunc0In(X, x))), u),
        );
        return piFunext('u', TX, () => S, rFn, g, hom);
      });

      return mkInverseData(mapTX, mapX, toFn, fromFn, leftInv, rightInv);
    }),
  ),
);

/** Functoriality of `Trunc0`: an equivalence `A ≃ B` induces `Trunc0(A) ≃ Trunc0(B)` (`0` axioms). */
export const trunc0MapFn: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('f', arrG(A, B), (f) =>
      lamG('u', trunc0G(A), (u) =>
        trunc0Ind(
          0,
          A,
          '_u',
          () => trunc0G(B),
          lamG('_u', trunc0G(A), () => trunc0IsSet(B)),
          'a',
          (a) => trunc0In(B, appG(f, a)),
          u,
        ),
      ),
    ),
  ),
);

export const trunc0EquivCongTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', grpdU(0), (B) => arrG(inverseDataG(A, B), inverseDataG(trunc0G(A), trunc0G(B)))),
);

export const trunc0EquivCongProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('eqv', inverseDataG(A, B), (eqv) => {
      const TA = trunc0G(A);
      const TB = trunc0G(B);
      const toAB = fstG(eqv);
      const fromAB = fstG(sndG(eqv));
      const leftAB = fstG(sndG(sndG(eqv)));
      const rightAB = sndG(sndG(sndG(eqv)));
      const toT = appG(trunc0MapFn, A, B, toAB);
      const fromT = appG(trunc0MapFn, B, A, fromAB);

      const leftT = lamG('u', TA, (u) => {
        const M = (w: Term): Term => eqG(TA, appG(fromT, appG(toT, w)), w);
        const isSetM = lamG('w', TA, (w) =>
          appG(
            globalRef('JoinSpectra.__propIsSet'),
            M(w),
            eqInSetIsProp(TA, trunc0IsSet(A), appG(fromT, appG(toT, w)), w),
          ),
        );
        return trunc0Ind(
          0,
          A,
          'w',
          M,
          isSetM,
          'a',
          (a) => eqAp(A, TA, lamG('x', A, (x) => trunc0In(A, x)), appG(fromAB, appG(toAB, a)), a, appG(leftAB, a)),
          u,
        );
      });

      const rightT = lamG('v', TB, (v) => {
        const M = (w: Term): Term => eqG(TB, appG(toT, appG(fromT, w)), w);
        const isSetM = lamG('w', TB, (w) =>
          appG(
            globalRef('JoinSpectra.__propIsSet'),
            M(w),
            eqInSetIsProp(TB, trunc0IsSet(B), appG(toT, appG(fromT, w)), w),
          ),
        );
        return trunc0Ind(
          0,
          B,
          'w',
          M,
          isSetM,
          'b',
          (b) => eqAp(B, TB, lamG('y', B, (y) => trunc0In(B, y)), appG(toAB, appG(fromAB, b)), b, appG(rightAB, b)),
          v,
        );
      });

      return mkInverseData(TA, TB, toT, fromT, leftT, rightT);
    }),
  ),
);

/** Every `hSet` `S` satisfies `Trunc0(S) ≃ S` (`0` axioms). */
export const setEquivTrunc0Ty: Term = piG('S', grpdU(0), (S) =>
  arrG(isSetGrpdG(S), inverseDataG(trunc0G(S), S)),
);

export const setEquivTrunc0Proof: Term = lamG('S', grpdU(0), (S) =>
  lamG('hSetS', isSetGrpdG(S), (hSetS) => {
    const TS = trunc0G(S);
    const toS = lamG('u', TS, (u) =>
      trunc0Ind(0, S, '_u', () => S, lamG('_u', TS, () => hSetS), 'x', (x) => x, u),
    );
    const fromS = lamG('x', S, (x) => trunc0In(S, x));
    const rightInv = lamG('x', S, (x) => refl(S, x));
    const leftInv = lamG('u', TS, (u) => {
      const M = (w: Term): Term => eqG(TS, appG(fromS, appG(toS, w)), w);
      const isSetM = lamG('w', TS, (w) =>
        appG(
          globalRef('JoinSpectra.__propIsSet'),
          M(w),
          eqInSetIsProp(TS, trunc0IsSet(S), appG(fromS, appG(toS, w)), w),
        ),
      );
      return trunc0Ind(0, S, 'w', M, isSetM, 'x', (x) => refl(TS, trunc0In(S, x)), u);
    });
    return mkInverseData(TS, S, toS, fromS, leftInv, rightInv);
  }),
);

/** `Trunc0(Circle) ≃ Unit` (`π_0(S^1) ≃ 1`, `0` axioms). */
export const trunc0CircleEquivUnitTy: Term = inverseDataG(trunc0G(circleG), unitG);

export const trunc0CircleEquivUnitProof: Term = (() => {
  const TC = trunc0G(circleG);
  const b0 = trunc0In(circleG, circleBase);
  const toFn = lamG('_u', TC, () => tt);
  const fromFn = lamG('_t', unitG, () => b0);
  const rightInv = lamG('_t', unitG, () => refl(unitG, tt));
  const leftInv = lamG('u', TC, (u) => {
    const M = (w: Term): Term => eqG(TC, b0, w);
    const isSetM = lamG('w', TC, (w) =>
      appG(globalRef('JoinSpectra.__propIsSet'), M(w), eqInSetIsProp(TC, trunc0IsSet(circleG), b0, w)),
    );
    return trunc0Ind(
      0,
      circleG,
      'w',
      M,
      isSetM,
      'x',
      (x) => {
        const MC = (y: Term): Term => eqG(TC, b0, trunc0In(circleG, y));
        const loopTy = coeG(
          0,
          MC(circleBase),
          MC(circleBase),
          eqAp(circleG, grpdU(0), lamG('y', circleG, MC), circleBase, circleBase, circleLoop),
          refl(TC, b0),
        );
        // `MC(base) = (b0 =_{TC} b0)` is a proposition because `TC = Trunc0(Circle)` is a set!
        const loopCase = appG(eqInSetIsProp(TC, trunc0IsSet(circleG), b0, b0), loopTy, refl(TC, b0));
        return circleInd(0, 'y', MC, refl(TC, b0), loopCase, x);
      },
      u,
    );
  });
  return mkInverseData(TC, unitG, toFn, fromFn, leftInv, rightInv);
})();

/** `π_1(S^1, base) := Trunc0(base = base) ≃ Int` (`0` axioms). */
export const pi1CircleEquivIntTy: Term = inverseDataG(trunc0G(circleLoopSpaceG), intCarrierG);

export const pi1CircleEquivIntProof: Term = compTypeEquiv(
  trunc0G(circleLoopSpaceG),
  trunc0G(intCarrierG),
  intCarrierG,
  appG(trunc0EquivCongProof, circleLoopSpaceG, intCarrierG, globalRef('Circle.loopSpaceEquivInt')),
  appG(setEquivTrunc0Proof, intCarrierG, globalRef('Int.isSet')),
);

// ============================================================================
// 4. Benchmark B1: Spectra (`Sp`), `Σ^n E`, `map_Sp(Σ^∞ T_+, E)`, & `E^n(T)` (`0` axioms)
// ============================================================================

/** `Prespectrum := Σ (E : Nat -> PointedGrpd 0), Π (n : Nat), PointedMap(SuspPointed(E n), E(succ n))`. */
export const prespectrumG: Term = sigmaG(
  'E',
  arrG(natG, pointedGrpdG(0)),
  (E) => piG('n', natG, (n) => pointedMapG(suspPointedG(appG(E, n)), appG(E, succ(n)))),
);

/** Iterated pointed suspension `iterSuspPointed(k, Xpt)` & suspension prespectrum `Σ^∞_pre Xpt : Prespectrum`. */
export const iterSuspPointedFn: Term = lamG('k', natG, (k) =>
  lamG('Xpt', pointedGrpdG(0), (Xpt) =>
    natElim('_k', () => pointedGrpdG(0), Xpt, ['_j', 'ih'], (_j, ih) => suspPointedG(ih), k),
  ),
);

export const suspInftyPrespectrumFn: Term = lamG('Xpt', pointedGrpdG(0), (Xpt) => {
  const levels = lamG('n', natG, (n) => appG(globalRef('Spectra.iterSuspPointed'), n, Xpt));
  const bonds = lamG('n', natG, (n) => {
    const Snp1 = suspPointedG(appG(levels, n));
    return pairG(
      'fn',
      arrG(fstG(Snp1), fstG(Snp1)),
      (fn) => eqG(fstG(Snp1), appG(fn, sndG(Snp1)), sndG(Snp1)),
      lamG('x', fstG(Snp1), (x) => x),
      refl(fstG(Snp1), sndG(Snp1)),
    );
  });
  return pairG(
    'E',
    arrG(natG, pointedGrpdG(0)),
    (Ev) => piG('n', natG, (n) => pointedMapG(suspPointedG(appG(Ev, n)), appG(Ev, succ(n)))),
    levels,
    bonds,
  );
});

/** Positive shift `shiftSpectrum(n, E) : OmegaSpectrum` (`(Σ^n E)_k = E_{k+n}`). */
export const shiftSpectrumFn: Term = lamG('n', natG, (n) =>
  lamG('sp', omegaSpectrumG, (sp) =>
    natElim(
      '_n',
      () => omegaSpectrumG,
      sp,
      ['_k', 'ih'],
      (_k, ih) => appG(shiftOmegaSpectrumFn, ih),
      n,
    ),
  ),
);

/**
 * Coherent spectrum map space out of `Σ^∞ Xpt` into `F : OmegaSpectrum`:
 *   `SpectrumMapFromSuspInfty(Xpt, F) := Σ (f0 : PointedMap(Xpt, F_0)) (f1 : PointedMap(Σ_* Xpt, F_1)), adj(f1) = β_0 ∘_* f0`
 * where `β_0 ∘_* f0 : PointedMap(Xpt, Ω_* F_1)`!
 */
export function postcompPointedMapTerm(
  Xpt: Term,
  Ypt: Term,
  Zpt: Term,
  gPt: Term,
  fPt: Term,
): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  const Z = fstG(Zpt);
  const z0 = sndG(Zpt);
  const g = fstG(gPt);
  const pg = sndG(gPt); // `g y0 = z0`
  const f = fstG(fPt);
  const pf = sndG(fPt); // `f x0 = y0`
  const gf = lamG('x', X, (x) => appG(g, appG(f, x)));
  const pComp = eqTrans(Z, appG(g, appG(f, x0)), appG(g, y0), z0, pg, eqAp(Y, Z, g, appG(f, x0), y0, pf));
  return pairG('fn', arrG(X, Z), (fn) => eqG(Z, appG(fn, x0), z0), gf, pComp);
}

export function pointedEquivToPointedMapTerm(Ypt: Term, Zpt: Term, peqv: Term): Term {
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  const Z = fstG(Zpt);
  const z0 = sndG(Zpt);
  return pairG('fn', arrG(Y, Z), (fn) => eqG(Z, appG(fn, y0), z0), fstG(fstG(peqv)), sndG(peqv));
}

export function spectrumMapFromSuspInftyG(Xpt: Term, F: Term): Term {
  const F0 = appG(fstG(F), zero);
  const F1 = appG(fstG(F), succ(zero));
  const bond0 = appG(sndG(F), zero);
  const adjEqv = appG(globalRef('Spectra.susp_loop_adj_equiv'), Xpt, F1);
  const adjFrom = fstG(sndG(adjEqv));
  const loopF1 = loopPointedG(F1, 0);
  const bond0Map = pointedEquivToPointedMapTerm(F0, loopF1, bond0);
  return sigmaG('f0', pointedMapG(Xpt, F0), (f0) =>
    sigmaG('f1', pointedMapG(suspPointedG(Xpt), F1), (f1) =>
      eqG(
        pointedMapG(Xpt, loopF1),
        appG(adjFrom, postcompPointedMapTerm(Xpt, F0, loopF1, bond0Map, f0)),
        f1,
      ) ? eqG(
        pointedMapG(suspPointedG(Xpt), F1),
        f1,
        appG(adjFrom, postcompPointedMapTerm(Xpt, F0, loopF1, bond0Map, f0)),
      ) : unitG,
    ),
  );
}

/**
 * `spectrum_map_susp_infty_equiv_zeroth`:
 *   `SpectrumMapFromSuspInfty(Xpt, F) ≃ PointedMap(Xpt, F_0)` (`0` axioms, singleton contraction!).
 */
export const spectrumMapSuspInftyEquivZerothTy: Term = piG('Xpt', pointedGrpdG(0), (Xpt) =>
  piG('F', omegaSpectrumG, (F) =>
    inverseDataG(spectrumMapFromSuspInftyG(Xpt, F), pointedMapG(Xpt, appG(fstG(F), zero))),
  ),
);

export const spectrumMapSuspInftyEquivZerothProof: Term = lamG('Xpt', pointedGrpdG(0), (Xpt) =>
  lamG('F', omegaSpectrumG, (F) => {
    const F0 = appG(fstG(F), zero);
    const F1 = appG(fstG(F), succ(zero));
    const bond0 = appG(sndG(F), zero);
    const adjEqv = appG(globalRef('Spectra.susp_loop_adj_equiv'), Xpt, F1);
    const adjFrom = fstG(sndG(adjEqv));
    const loopF1 = loopPointedG(F1, 0);
    const bond0Map = pointedEquivToPointedMapTerm(F0, loopF1, bond0);
    const p1Ty = pointedMapG(suspPointedG(Xpt), F1);
    const targetF1 = (f0: Term): Term =>
      appG(adjFrom, postcompPointedMapTerm(Xpt, F0, loopF1, bond0Map, f0));
    const spMapTy = spectrumMapFromSuspInftyG(Xpt, F);
    const baseTy = pointedMapG(Xpt, F0);

    const toFn = lamG('sm', spMapTy, (sm) => fstG(sm));
    const fromFn = lamG('f0', baseTy, (f0) => {
      const tf1 = targetF1(f0);
      return pairG(
        'f0',
        baseTy,
        (f0v) => sigmaG('f1', p1Ty, (f1) => eqG(p1Ty, f1, targetF1(f0v))),
        f0,
        pairG('f1', p1Ty, (f1) => eqG(p1Ty, f1, tf1), tf1, refl(p1Ty, tf1)),
      );
    });

    const rightInv = lamG('f0', baseTy, (f0) => refl(baseTy, f0));
    const leftInv = lamG('sm', spMapTy, (sm) => {
      const f0 = fstG(sm);
      const f1 = fstG(sndG(sm));
      const eq1 = sndG(sndG(sm)); // `f1 = targetF1(f0)`
      const tf1 = targetF1(f0);
      const symEq1 = eqSym(p1Ty, f1, tf1, eq1); // `tf1 = f1`
      const fibTy = sigmaG('g1', p1Ty, (g1) => eqG(p1Ty, g1, tf1));
      const fibEq = eqJ(
        p1Ty,
        tf1,
        ['g1', 'pg'],
        (g1, pg) =>
          eqG(
            fibTy,
            pairG('h1', p1Ty, (h1) => eqG(p1Ty, h1, tf1), tf1, refl(p1Ty, tf1)),
            pairG('h1', p1Ty, (h1) => eqG(p1Ty, h1, tf1), g1, eqSym(p1Ty, tf1, g1, pg)),
          ),
        refl(fibTy, pairG('h1', p1Ty, (h1) => eqG(p1Ty, h1, tf1), tf1, refl(p1Ty, tf1))),
        f1,
        symEq1,
      );
      return eqAp(
        fibTy,
        spMapTy,
        lamG('w', fibTy, (w) =>
          pairG('f0v', baseTy, (f0v) => sigmaG('h1', p1Ty, (h1) => eqG(p1Ty, h1, targetF1(f0v))), f0, w),
        ),
        sndG(appG(fromFn, f0)),
        sndG(sm),
        fibEq,
      );
    });

    return mkInverseData(spMapTy, baseTy, toFn, fromFn, leftInv, rightInv);
  }),
);

/**
 * **Cotensor / Mapping `OmegaSpectrum` `map_Sp(Σ^∞ T_+, E) : OmegaSpectrum` (`0` axioms!)**:
 * Level `n` is the pointed space `(T -> E_n, _ => e_{n,0})` (`≃_* PointedMap(T_+, E_n)`!),
 * with bonding pointed equivalence `(T -> E_n) ≃_* (T -> Ω_* E_{n+1}) ≃_* Ω_*(T -> E_{n+1})`
 * proved via `piFunext` ⊣ `piHapply`!
 */
export const funextEquivProof: Term = lamG('T', grpdU(0), (T) =>
  lamG('Y', grpdU(0), (Y) =>
    lamG('f', arrG(T, Y), (f) =>
      lamG('g', arrG(T, Y), (g) => {
        const eqFnTy = eqG(arrG(T, Y), f, g);
        const homTy = piG('t', T, (t) => eqG(Y, appG(f, t), appG(g, t)));
        const toFn = lamG('p', eqFnTy, (p) => lamG('t', T, (t) => piHapply('t', T, () => Y, f, g, p, t)));
        const fromFn = lamG('h', homTy, (h) => piFunext('t', T, () => Y, f, g, h));
        const rightInv = lamG('h', homTy, (h) => refl(homTy, h));
        const leftInv = lamG('p', eqFnTy, (p) =>
          eqJ(
            arrG(T, Y),
            f,
            ['gv', 'pv'],
            (gv, pv) =>
              eqG(
                eqG(arrG(T, Y), f, gv),
                piFunext('t', T, () => Y, f, gv, lamG('t', T, (t) => piHapply('t', T, () => Y, f, gv, pv, t))),
                pv,
              ),
            refl(eqG(arrG(T, Y), f, f), refl(arrG(T, Y), f)),
            g,
            p,
          ),
        );
        return mkInverseData(eqFnTy, homTy, toFn, fromFn, leftInv, rightInv);
      }),
    ),
  ),
);

export const postcompUnpointedEquivProof: Term = lamG('T', grpdU(0), (T) =>
  lamG('A', grpdU(0), (A) =>
    lamG('B', grpdU(0), (B) =>
      lamG('eqv', inverseDataG(A, B), (eqv) => {
        const toAB = fstG(eqv);
        const fromAB = fstG(sndG(eqv));
        const leftAB = fstG(sndG(sndG(eqv)));
        const rightAB = sndG(sndG(sndG(eqv)));
        const mapA = arrG(T, A);
        const mapB = arrG(T, B);
        const toFn = lamG('h', mapA, (h) => lamG('t', T, (t) => appG(toAB, appG(h, t))));
        const fromFn = lamG('k', mapB, (k) => lamG('t', T, (t) => appG(fromAB, appG(k, t))));
        const leftInv = lamG('h', mapA, (h) =>
          piFunext('t', T, () => A, appG(fromFn, appG(toFn, h)), h, lamG('t', T, (t) => appG(leftAB, appG(h, t)))),
        );
        const rightInv = lamG('k', mapB, (k) =>
          piFunext('t', T, () => B, appG(toFn, appG(fromFn, k)), k, lamG('t', T, (t) => appG(rightAB, appG(k, t)))),
        );
        return mkInverseData(mapA, mapB, toFn, fromFn, leftInv, rightInv);
      }),
    ),
  ),
);

export const mapSpectrumPlusFn: Term = lamG('T', grpdU(0), (T) =>
  lamG('sp', omegaSpectrumG, (sp) => {
    const E = fstG(sp);
    const bond = sndG(sp);
    const levels = lamG('n', natG, (n) => {
      const En = appG(E, n);
      return mkPt(arrG(T, fstG(En)), lamG('_t', T, () => sndG(En)), 0);
    });
    const bonds = lamG('n', natG, (n) => {
      const En = appG(E, n);
      const En1 = appG(E, succ(n));
      const bn = appG(bond, n); // `PointedEquiv(En, LoopPointed(En1))`
      const Y = fstG(En1);
      const y0 = sndG(En1);
      const loopY = eqG(Y, y0, y0);
      const constY0 = lamG('_t', T, () => y0);

      // Step 1: `(T -> En) ≃ (T -> loopY)` via `fstG(bn)`
      const eq1 = appG(globalRef('Spectra.__postcompUnpointedEquiv'), T, fstG(En), loopY, fstG(bn));
      // Step 2: `(T -> loopY) ≃ (constY0 =_{T -> Y} constY0)` via `symTypeEquiv(funextEquiv)`
      const fEqv = appG(globalRef('Spectra.__funextEquiv'), T, Y, constY0, constY0);
      const eq2 = symTypeEquiv(eqG(arrG(T, Y), constY0, constY0), arrG(T, loopY), fEqv);
      const compEqv = compTypeEquiv(arrG(T, fstG(En)), arrG(T, loopY), eqG(arrG(T, Y), constY0, constY0), eq1, eq2);

      // Pointed preservation: `fromFn(_t => fst(bn)(e_{n,0})) = fromFn(_t => refl(Y, y0)) = refl(constY0)`!
      const bnPt = sndG(bn); // `fst(fst bn)(snd En) = refl(Y, y0)`
      const fromFunext = fstG(sndG(fEqv));
      const homEq = piFunext(
        't',
        T,
        () => loopY,
        lamG('_t', T, () => appG(fstG(fstG(bn)), sndG(En))),
        lamG('_t', T, () => refl(Y, y0)),
        lamG('_t', T, () => bnPt),
      );
      const stepHom = eqAp(
        arrG(T, loopY),
        eqG(arrG(T, Y), constY0, constY0),
        fromFunext,
        lamG('_t', T, () => appG(fstG(fstG(bn)), sndG(En))),
        lamG('_t', T, () => refl(Y, y0)),
        homEq,
      );
      const stepRefl = appG(fstG(sndG(sndG(fEqv))), refl(arrG(T, Y), constY0));
      const ptLaw = eqTrans(
        eqG(arrG(T, Y), constY0, constY0),
        appG(fromFunext, lamG('_t', T, () => appG(fstG(fstG(bn)), sndG(En)))),
        appG(fromFunext, lamG('_t', T, () => refl(Y, y0))),
        refl(arrG(T, Y), constY0),
        stepRefl,
        stepHom,
      );
      return pairG(
        'eqv',
        inverseDataG(arrG(T, fstG(En)), eqG(arrG(T, Y), constY0, constY0)),
        (eqv) =>
          eqG(
            eqG(arrG(T, Y), constY0, constY0),
            appG(fstG(eqv), lamG('_t', T, () => sndG(En))),
            refl(arrG(T, Y), constY0),
          ),
        compEqv,
        ptLaw,
      );
    });

    return pairG(
      'E',
      arrG(natG, pointedGrpdG(0)),
      (Ev) => piG('n', natG, (n) => pointedEquivG(appG(Ev, n), loopPointedG(appG(Ev, succ(n)), 0))),
      levels,
      bonds,
    );
  }),
);

/**
 * Negative-degree homotopy group of an `OmegaSpectrum`:
 *   `spectrumPiNeg(n, F) := Trunc0(fst (F n))` (`π_{-n}(F) := π_0(F_n)` for `n : Nat`).
 * Homotopy classes of spectrum maps:
 *   `homotopySpectrumMapsPlus(T, F) := Trunc0(SpectrumMapFromSuspInfty(T_+, F))` (`= [Σ^∞ T_+, F]_Sp`).
 * Generalized cohomology:
 *   `SpectrumCohomology(E, n, T) := homotopySpectrumMapsPlus(T, shiftSpectrum(n, E))` (`= [Σ^∞ T_+, Σ^n E]_Sp`).
 */
export function spectrumPiNegG(n: Term, F: Term): Term {
  return trunc0G(fstG(appG(fstG(F), n)));
}

export function homotopySpectrumMapsPlusG(T: Term, F: Term): Term {
  return trunc0G(spectrumMapFromSuspInftyG(addDisjointBasepointG(T), F));
}

export function spectrumCohomologyG(E: Term, n: Term, T: Term): Term {
  return homotopySpectrumMapsPlusG(T, appG(globalRef('Spectra.shiftSpectrum'), n, E));
}

/** Lemma `(shiftSpectrum n E)_0 = E_n` (`0` axioms, by `natElim` on `n` generalized over `E`). */
export const shiftSpectrumZeroStageEqTy: Term = piG('n', natG, (n) =>
  piG('E', omegaSpectrumG, (E) =>
    eqG(
      pointedGrpdG(0),
      appG(fstG(appG(globalRef('Spectra.shiftSpectrum'), n, E)), zero),
      appG(fstG(E), n),
    ),
  ),
);

function addShiftIdx(n: Term, m: Term): Term {
  return appG(
    natElim(
      '_n',
      () => arrG(natG, natG),
      lamG('x', natG, (x) => x),
      ['_k', 'ih'],
      (_k, ih) => lamG('x', natG, (x) => appG(ih, succ(x))),
      n,
    ),
    m,
  );
}

const addShiftSuccRightProof: Term = lamG('n', natG, (n) =>
  natElim(
    'nv',
    (nv) => piG('m', natG, (m) => eqG(natG, addShiftIdx(nv, succ(m)), succ(addShiftIdx(nv, m)))),
    lamG('m', natG, (m) => refl(natG, succ(m))),
    ['k', 'ih'],
    (_k, ih) => lamG('m', natG, (m) => appG(ih, succ(m))),
    n,
  ),
);

const addShiftZeroEqProof: Term = lamG('n', natG, (n) =>
  natElim(
    'nv',
    (nv) => eqG(natG, addShiftIdx(nv, zero), nv),
    refl(natG, zero),
    ['k', 'ih'],
    (k, ih) =>
      eqTrans(
        natG,
        addShiftIdx(k, succ(zero)),
        succ(addShiftIdx(k, zero)),
        succ(k),
        eqAp(natG, natG, lamG('w', natG, (w) => succ(w)), addShiftIdx(k, zero), k, ih),
        appG(addShiftSuccRightProof, k, zero),
      ),
    n,
  ),
);

export const shiftSpectrumZeroStageEqProof: Term = lamG('n', natG, (n) =>
  lamG('E', omegaSpectrumG, (E) => {
    const genEq = appG(
      natElim(
        'nv',
        (nv) =>
          piG('m', natG, (m) =>
            eqG(
              pointedGrpdG(0),
              appG(fstG(appG(globalRef('Spectra.shiftSpectrum'), nv, E)), m),
              appG(fstG(E), addShiftIdx(nv, m)),
            ),
          ),
        lamG('m', natG, (m) => refl(pointedGrpdG(0), appG(fstG(E), m))),
        ['_k', 'ih'],
        (_k, ih) => lamG('m', natG, (m) => appG(ih, succ(m))),
        n,
      ),
      zero,
    );
    const idxEq = eqAp(
      natG,
      pointedGrpdG(0),
      fstG(E),
      addShiftIdx(n, zero),
      n,
      appG(addShiftZeroEqProof, n),
    );
    return eqTrans(
      pointedGrpdG(0),
      appG(fstG(appG(globalRef('Spectra.shiftSpectrum'), n, E)), zero),
      appG(fstG(E), addShiftIdx(n, zero)),
      appG(fstG(E), n),
      idxEq,
      genEq,
    );
  }),
);

/**
 * **Benchmark B1 Master Cohomology Theorem (`cohomologyMasterEquivProof`, `0` axioms!)**:
 * For EVERY `OmegaSpectrum` `E`, `n : Nat`, and `T : Grpd 0`:
 *   1. `E^n(T) := [Σ^∞ T_+, Σ^n E]_Sp ≃ π_{-n} map_Sp(Σ^∞ T_+, E)` (`cohomologyEquivPiNegMapSpectrumProof`)
 *   2. `π_{-n} map_Sp(Σ^∞ T_+, E) ≡ Trunc0(T -> fst(E_n))` (judgmentally!)!
 */
export const cohomologyEquivPiNegMapSpectrumTy: Term = piG('E', omegaSpectrumG, (E) =>
  piG('n', natG, (n) =>
    piG('T', grpdU(0), (T) =>
      inverseDataG(
        spectrumCohomologyG(E, n, T),
        spectrumPiNegG(n, appG(globalRef('Spectra.mapSpectrumPlus'), T, E)),
      ),
    ),
  ),
);

export const cohomologyEquivPiNegMapSpectrumProof: Term = lamG('E', omegaSpectrumG, (E) =>
  lamG('n', natG, (n) =>
    lamG('T', grpdU(0), (T) => {
      const shE = appG(globalRef('Spectra.shiftSpectrum'), n, E);
      const shE0 = appG(fstG(shE), zero);
      const En = appG(fstG(E), n);
      const Tplus = addDisjointBasepointG(T);

      // 1. `SpectrumMapFromSuspInfty(T_+, Σ^n E) ≃ PointedMap(T_+, (Σ^n E)_0)`
      const eq1 = appG(globalRef('Spectra.spectrum_map_susp_infty_equiv_zeroth'), Tplus, shE);
      // 2. `PointedMap(T_+, (Σ^n E)_0) ≃ (T -> fst((Σ^n E)_0))`
      const eq2 = appG(globalRef('Spectra.disjoint_basepoint_adj_equiv'), T, shE0);
      // 3. `(T -> fst((Σ^n E)_0)) ≃ (T -> fst(E_n))` via `(Σ^n E)_0 = E_n`!
      const stageEq = appG(globalRef('Spectra.shift_spectrum_zero_stage_eq'), n, E);
      const eq3 = eqJ(
        pointedGrpdG(0),
        shE0,
        ['Ppt', '_p'],
        (Ppt) => inverseDataG(arrG(T, fstG(shE0)), arrG(T, fstG(Ppt))),
        mkInverseData(
          arrG(T, fstG(shE0)),
          arrG(T, fstG(shE0)),
          lamG('h', arrG(T, fstG(shE0)), (h) => h),
          lamG('h', arrG(T, fstG(shE0)), (h) => h),
          lamG('h', arrG(T, fstG(shE0)), (h) => refl(arrG(T, fstG(shE0)), h)),
          lamG('h', arrG(T, fstG(shE0)), (h) => refl(arrG(T, fstG(shE0)), h)),
        ),
        En,
        stageEq,
      );

      const spaceEqv = compTypeEquiv(
        spectrumMapFromSuspInftyG(Tplus, shE),
        arrG(T, fstG(shE0)),
        arrG(T, fstG(En)),
        compTypeEquiv(
          spectrumMapFromSuspInftyG(Tplus, shE),
          pointedMapG(Tplus, shE0),
          arrG(T, fstG(shE0)),
          eq1,
          eq2,
        ),
        eq3,
      );
      return appG(
        globalRef('Spectra.trunc0_equiv_cong'),
        spectrumMapFromSuspInftyG(Tplus, shE),
        arrG(T, fstG(En)),
        spaceEqv,
      );
    }),
  ),
);

// ============================================================================
// 5. Concrete Eilenberg–MacLane Cohomology Evaluations (`H^k(T; Z)` on `1, S^0, S^1`)
// ============================================================================

/**
 * Bounded Eilenberg–MacLane prespectrum `HZ_prespectrum : Prespectrum` (`0` axioms):
 *   - `HZ_0 = (Int, 0)` (`K(Z, 0)`)
 *   - `HZ_1 = (Circle, base)` (`K(Z, 1)`, with `Σ_*(Int, 0) ->_* (Circle, base)` adjoint to `circleLoopStageEquiv`!)
 *   - `HZ_{2+k} = (Unit, tt)`
 */
export const hzPrespectrumDef: Term = (() => {
  const ptUnit = mkPt(unitG, tt, 0);
  const ptCircle = mkPt(circleG, circleBase, 0);
  const levels = lamG('n', natG, (n) =>
    natElim(
      '_n',
      () => pointedGrpdG(0),
      pointedIntTerm,
      ['k', '_ih'],
      (k) =>
        natElim('_k', () => pointedGrpdG(0), ptCircle, ['_j', '_ih2'], () => ptUnit, k),
      n,
    ),
  );
  // Structure map 0: `Σ_*(Int, 0) ->_* (Circle, base)` obtained from `circleLoopStageEquiv : (Int, 0) ≃_* Ω_*(Circle, base)`!
  const adj0 = appG(globalRef('Spectra.susp_loop_adj_equiv'), pointedIntTerm, ptCircle);
  const bond0 = appG(
    fstG(sndG(adj0)),
    pointedEquivToPointedMapTerm(
      pointedIntTerm,
      loopPointedG(ptCircle, 0),
      globalRef('JoinSpectra.circleLoopStageEquiv'),
    ),
  );
  const bonds = lamG('n', natG, (n) =>
    natElim(
      'nv',
      (nv) => pointedMapG(suspPointedG(appG(levels, nv)), appG(levels, succ(nv))),
      bond0,
      ['k', '_ih'],
      (k) =>
        natElim(
          'kv',
          (kv) => pointedMapG(suspPointedG(appG(levels, succ(kv))), appG(levels, succ(succ(kv)))),
          pairG(
            'fn',
            arrG(suspG(circleG), unitG),
            (fn) => eqG(unitG, appG(fn, suspNorth(circleG)), tt),
            lamG('_u', suspG(circleG), () => tt),
            refl(unitG, tt),
          ),
          ['j', '_ih2'],
          (j) => {
            const domJ = suspG(fstG(appG(levels, succ(succ(j)))));
            return pairG(
              'fn',
              arrG(domJ, unitG),
              (fn) => eqG(unitG, appG(fn, suspNorth(fstG(appG(levels, succ(succ(j)))))), tt),
              lamG('_u', domJ, () => tt),
              refl(unitG, tt),
            );
          },
          k,
        ),
      n,
    ),
  );
  return pairG(
    'E',
    arrG(natG, pointedGrpdG(0)),
    (Ev) => piG('n', natG, (n) => pointedMapG(suspPointedG(appG(Ev, n)), appG(Ev, succ(n)))),
    levels,
    bonds,
  );
})();

export const h0UnitEquivIntTy: Term = inverseDataG(trunc0G(arrG(unitG, intCarrierG)), intCarrierG);
export const h0UnitEquivIntProof: Term = (() => {
  const unitMapEqv = mkInverseData(
    arrG(unitG, intCarrierG),
    intCarrierG,
    lamG('f', arrG(unitG, intCarrierG), (f) => appG(f, tt)),
    lamG('z', intCarrierG, (z) => lamG('_u', unitG, () => z)),
    lamG('f', arrG(unitG, intCarrierG), (f) => refl(arrG(unitG, intCarrierG), f)),
    lamG('z', intCarrierG, (z) => refl(intCarrierG, z)),
  );
  return compTypeEquiv(
    trunc0G(arrG(unitG, intCarrierG)),
    trunc0G(intCarrierG),
    intCarrierG,
    appG(globalRef('Spectra.trunc0_equiv_cong'), arrG(unitG, intCarrierG), intCarrierG, unitMapEqv),
    appG(globalRef('Spectra.set_equiv_trunc0'), intCarrierG, globalRef('Int.isSet')),
  );
})();

export const h0S0EquivIntProdTy: Term = inverseDataG(
  trunc0G(arrG(boolG, intCarrierG)),
  prodG(intCarrierG, intCarrierG),
);
export const h0S0EquivIntProdProof: Term = (() => {
  const mapBool = arrG(boolG, intCarrierG);
  const pairInt = prodG(intCarrierG, intCarrierG);
  const boolEqv = mkInverseData(
    mapBool,
    pairInt,
    lamG('f', mapBool, (f) => pairNonDepG(intCarrierG, intCarrierG, appG(f, boolFalse), appG(f, boolTrue))),
    lamG('p', pairInt, (p) => lamG('b', boolG, (b) => ifBool(intCarrierG, b, sndG(p), fstG(p)))),
    lamG('f', mapBool, (f) => {
      const rFn = lamG('b', boolG, (b) => ifBool(intCarrierG, b, appG(f, boolTrue), appG(f, boolFalse)));
      return piFunext(
        'b',
        boolG,
        () => intCarrierG,
        rFn,
        f,
        lamG('b', boolG, (b) =>
          boolElim(
            'bv',
            (bv) => eqG(intCarrierG, appG(rFn, bv), appG(f, bv)),
            refl(intCarrierG, appG(f, boolFalse)),
            refl(intCarrierG, appG(f, boolTrue)),
            b,
          ),
        ),
      );
    }),
    lamG('p', pairInt, (p) => refl(pairInt, p)),
  );
  // `Int × Int` is a set (`sigma` of sets):
  const pairIntIsSet = lamG('x', pairInt, (x) =>
    lamG('y', pairInt, (y) => {
      const eqFst = eqG(intCarrierG, fstG(x), fstG(y));
      const eqSnd = eqG(intCarrierG, sndG(x), sndG(y));
      // Transfer `IsProp(eqFst × eqSnd)` to `IsProp(x = y)` via standard pair path equivalence!
      const toPairEq = lamG('pq', prodG(eqFst, eqSnd), (pq) =>
        eqTrans(
          pairInt,
          x,
          pairNonDepG(intCarrierG, intCarrierG, fstG(y), sndG(x)),
          y,
          eqAp(intCarrierG, pairInt, lamG('b', intCarrierG, (b) => pairNonDepG(intCarrierG, intCarrierG, fstG(y), b)), sndG(x), sndG(y), sndG(pq)),
          eqAp(intCarrierG, pairInt, lamG('a', intCarrierG, (a) => pairNonDepG(intCarrierG, intCarrierG, a, sndG(x))), fstG(x), fstG(y), fstG(pq)),
        ),
      );
      const fromPairEq = lamG('r', eqG(pairInt, x, y), (r) =>
        pairNonDepG(
          eqFst,
          eqSnd,
          eqAp(pairInt, intCarrierG, lamG('w', pairInt, (w) => fstG(w)), x, y, r),
          eqAp(pairInt, intCarrierG, lamG('w', pairInt, (w) => sndG(w)), x, y, r),
        ),
      );
      const retrEq = lamG('r', eqG(pairInt, x, y), (r) =>
        eqJ(
          pairInt,
          x,
          ['yv', 'rv'],
          (yv, rv) =>
            eqG(
              eqG(pairInt, x, yv),
              eqTrans(
                pairInt,
                x,
                pairNonDepG(intCarrierG, intCarrierG, fstG(yv), sndG(x)),
                yv,
                eqAp(intCarrierG, pairInt, lamG('b', intCarrierG, (b) => pairNonDepG(intCarrierG, intCarrierG, fstG(yv), b)), sndG(x), sndG(yv), eqAp(pairInt, intCarrierG, lamG('w', pairInt, (w) => sndG(w)), x, yv, rv)),
                eqAp(intCarrierG, pairInt, lamG('a', intCarrierG, (a) => pairNonDepG(intCarrierG, intCarrierG, a, sndG(x))), fstG(x), fstG(yv), eqAp(pairInt, intCarrierG, lamG('w', pairInt, (w) => fstG(w)), x, yv, rv)),
              ),
              rv,
            ),
          refl(eqG(pairInt, x, x), refl(pairInt, x)),
          y,
          r,
        ),
      );
      return lamG('p', eqG(pairInt, x, y), (p) =>
        lamG('q', eqG(pairInt, x, y), (q) => {
          const fp = appG(fromPairEq, p);
          const fq = appG(fromPairEq, q);
          const fstCollapse = appG(globalRef('Int.isSet'), fstG(x), fstG(y), fstG(fp), fstG(fq));
          const sndCollapse = appG(globalRef('Int.isSet'), sndG(x), sndG(y), sndG(fp), sndG(fq));
          const prodCollapse = eqTrans(
            prodG(eqFst, eqSnd),
            fp,
            pairNonDepG(eqFst, eqSnd, fstG(fq), sndG(fp)),
            fq,
            eqAp(eqSnd, prodG(eqFst, eqSnd), lamG('s', eqSnd, (s) => pairNonDepG(eqFst, eqSnd, fstG(fq), s)), sndG(fp), sndG(fq), sndCollapse),
            eqAp(eqFst, prodG(eqFst, eqSnd), lamG('f0', eqFst, (f0) => pairNonDepG(eqFst, eqSnd, f0, sndG(fp))), fstG(fp), fstG(fq), fstCollapse),
          );
          const mid = eqAp(prodG(eqFst, eqSnd), eqG(pairInt, x, y), toPairEq, fp, fq, prodCollapse);
          return eqTrans(
            eqG(pairInt, x, y),
            p,
            appG(toPairEq, fq),
            q,
            appG(retrEq, q),
            eqTrans(eqG(pairInt, x, y), p, appG(toPairEq, fp), appG(toPairEq, fq), mid, eqSym(eqG(pairInt, x, y), appG(toPairEq, fp), p, appG(retrEq, p))),
          );
        }),
      );
    }),
  );
  return compTypeEquiv(
    trunc0G(mapBool),
    trunc0G(pairInt),
    pairInt,
    appG(globalRef('Spectra.trunc0_equiv_cong'), mapBool, pairInt, boolEqv),
    appG(globalRef('Spectra.set_equiv_trunc0'), pairInt, pairIntIsSet),
  );
})();

/**
 * **`H^0(S^1; Z) := Trunc0(Circle -> Int) ≃ Int` (`0` axioms!)**:
 * Because `Int` is a set, `(Circle -> Int)` already factors uniquely through `Trunc0(Circle) ≃ Unit`,
 * so `Circle -> Int` IS a set equivalent to `Int`, hence `Trunc0(Circle -> Int) ≃ Int`!
 */
export const h0CircleEquivIntTy: Term = inverseDataG(trunc0G(arrG(circleG, intCarrierG)), intCarrierG);

export const h0CircleEquivIntProof: Term = (() => {
  const mapC = arrG(circleG, intCarrierG);
  // Every `f : Circle -> Int` equals `_ => f(circleBase)` because `f(base) =_Int f(x)` is a proposition (`Int.isSet`)!
  const cEqvInt = mkInverseData(
    mapC,
    intCarrierG,
    lamG('f', mapC, (f) => appG(f, circleBase)),
    lamG('z', intCarrierG, (z) => lamG('_x', circleG, () => z)),
    lamG('f', mapC, (f) => {
      const fb = appG(f, circleBase);
      const rFn = lamG('_x', circleG, () => fb);
      const M = (x: Term): Term => eqG(intCarrierG, fb, appG(f, x));
      const loopTr = coeG(
        0,
        M(circleBase),
        M(circleBase),
        eqAp(circleG, grpdU(0), lamG('x', circleG, M), circleBase, circleBase, circleLoop),
        refl(intCarrierG, fb),
      );
      const loopCase = appG(
        eqInSetIsProp(intCarrierG, globalRef('Int.isSet'), fb, fb),
        loopTr,
        refl(intCarrierG, fb),
      );
      const hom = lamG('x', circleG, (x) => circleInd(0, 'x', M, refl(intCarrierG, fb), loopCase, x));
      return piFunext('x', circleG, () => intCarrierG, rFn, f, hom);
    }),
    lamG('z', intCarrierG, (z) => refl(intCarrierG, z)),
  );
  return compTypeEquiv(
    trunc0G(mapC),
    trunc0G(intCarrierG),
    intCarrierG,
    appG(globalRef('Spectra.trunc0_equiv_cong'), mapC, intCarrierG, cEqvInt),
    appG(globalRef('Spectra.set_equiv_trunc0'), intCarrierG, globalRef('Int.isSet')),
  );
})();

/** `H^1(1; Z) := Trunc0(Unit -> Circle) ≃ Unit` (`0` axioms). */
export const h1UnitEquivUnitTy: Term = inverseDataG(trunc0G(arrG(unitG, circleG)), unitG);
export const h1UnitEquivUnitProof: Term = (() => {
  const unitC = mkInverseData(
    arrG(unitG, circleG),
    circleG,
    lamG('f', arrG(unitG, circleG), (f) => appG(f, tt)),
    lamG('x', circleG, (x) => lamG('_u', unitG, () => x)),
    lamG('f', arrG(unitG, circleG), (f) => refl(arrG(unitG, circleG), f)),
    lamG('x', circleG, (x) => refl(circleG, x)),
  );
  return compTypeEquiv(
    trunc0G(arrG(unitG, circleG)),
    trunc0G(circleG),
    unitG,
    appG(globalRef('Spectra.trunc0_equiv_cong'), arrG(unitG, circleG), circleG, unitC),
    globalRef('Spectra.trunc0_circle_equiv_unit'),
  );
})();

/**
 * **Crown-Jewel Cohomology Calculation `H^1(S^1; Z) := Trunc0(Circle -> Circle) ≃ Int` (`0` axioms!)**:
 * Proves that `π_1(S^1)` is abelian (`loop⁻¹ ∙ q ∙ loop = q`), constructs the winding-number
 * degree functional `deg : (Σ y : Circle, y = y) -> Int`, and establishes
 *   `H^1(S^1; Z) = Trunc0(Circle -> Circle) ≃ Trunc0(Σ y : Circle, y = y) ≃ Int`!
 */
export const circleLoopConjIdTy: Term = piG('q', circleLoopSpaceG, (q) =>
  eqG(
    circleLoopSpaceG,
    eqTrans(
      circleG,
      circleBase,
      circleBase,
      circleBase,
      eqSym(circleG, circleBase, circleBase, circleLoop),
      eqTrans(circleG, circleBase, circleBase, circleBase, q, circleLoop),
    ),
    q,
  ),
);

export const circleLoopConjIdProof: Term = (() => {
  const invLoop = eqSym(circleG, circleBase, circleBase, circleLoop);
  const leftInvL = pathLeftInvCancel(circleG, circleBase, circleBase, circleLoop); // `eqTrans(invLoop, loop) = refl`

  // 1. `n : Nat`: `eqTrans(loopPowNat n, loop) = eqTrans(loop, loopPowNat n)` (`loop ∙ loop^n = loop^n ∙ loop`)
  const powComm = lamG('n', natG, (n) =>
    natElim(
      'nv',
      (nv) =>
        eqG(
          circleLoopSpaceG,
          eqTrans(circleG, circleBase, circleBase, circleBase, appG(globalRef('Circle.loopPowNat'), nv), circleLoop),
          eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, appG(globalRef('Circle.loopPowNat'), nv)),
        ),
      refl(circleLoopSpaceG, circleLoop),
      ['k', 'ih'],
      (k, ih) =>
        eqAp(
          circleLoopSpaceG,
          circleLoopSpaceG,
          lamG('p', circleLoopSpaceG, (p) => eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, p)),
          eqTrans(circleG, circleBase, circleBase, circleBase, appG(globalRef('Circle.loopPowNat'), k), circleLoop),
          eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, appG(globalRef('Circle.loopPowNat'), k)),
          ih,
        ),
      n,
    ),
  );

  // 2. For `z : Int`, `eqTrans(invLoop, eqTrans(decodeBase z, loop)) = decodeBase z`:
  const conjDecode = lamG('z', intCarrierG, (z) =>
    sumElim(
      natG,
      natG,
      'zv',
      (zv) =>
        eqG(
          circleLoopSpaceG,
          eqTrans(
            circleG,
            circleBase,
            circleBase,
            circleBase,
            invLoop,
            eqTrans(circleG, circleBase, circleBase, circleBase, appG(globalRef('Circle.decodeBase'), zv), circleLoop),
          ),
          appG(globalRef('Circle.decodeBase'), zv),
        ),
      'n',
      (n) => {
        const pn = appG(globalRef('Circle.loopPowNat'), n);
        const s1 = eqAp(
          circleLoopSpaceG,
          circleLoopSpaceG,
          lamG('w', circleLoopSpaceG, (w) => eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, w)),
          eqTrans(circleG, circleBase, circleBase, circleBase, pn, circleLoop),
          eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, pn),
          appG(powComm, n),
        );
        const s2 = eqAp(
          circleLoopSpaceG,
          circleLoopSpaceG,
          lamG('r', circleLoopSpaceG, (r) => eqTrans(circleG, circleBase, circleBase, circleBase, r, pn)),
          eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, circleLoop),
          refl(circleG, circleBase),
          leftInvL,
        );
        return eqTrans(
          circleLoopSpaceG,
          eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, eqTrans(circleG, circleBase, circleBase, circleBase, pn, circleLoop)),
          eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, pn)),
          pn,
          s2,
          s1,
        );
      },
      'm',
      (m) =>
        natElim(
          'mv',
          (mv) => {
            const im = appG(globalRef('Circle.invLoopPowNat'), mv);
            return eqG(
              circleLoopSpaceG,
              eqTrans(
                circleG,
                circleBase,
                circleBase,
                circleBase,
                invLoop,
                eqTrans(circleG, circleBase, circleBase, circleBase, im, circleLoop),
              ),
              im,
            );
          },
          eqAp(
            circleLoopSpaceG,
            circleLoopSpaceG,
            lamG('r', circleLoopSpaceG, (r) => eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, r)),
            eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, circleLoop),
            refl(circleG, circleBase),
            leftInvL,
          ),
          ['k', 'ih'],
          (k, ih) => {
            const ik = appG(globalRef('Circle.invLoopPowNat'), k);
            return eqAp(
              circleLoopSpaceG,
              circleLoopSpaceG,
              lamG('w', circleLoopSpaceG, (w) => eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, w)),
              eqTrans(
                circleG,
                circleBase,
                circleBase,
                circleBase,
                invLoop,
                eqTrans(circleG, circleBase, circleBase, circleBase, ik, circleLoop),
              ),
              ik,
              ih,
            );
          },
          m,
        ),
      z,
    ),
  );

  return lamG('q', circleLoopSpaceG, (q) => {
    const decEnc = appG(globalRef('Circle.decodeBase_encodeBase'), q); // `decodeBase(encodeBase q) = q`
    const dq = appG(globalRef('Circle.decodeBase'), appG(globalRef('Circle.encodeBase'), q));
    const conjFn = lamG('w', circleLoopSpaceG, (w) =>
      eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, eqTrans(circleG, circleBase, circleBase, circleBase, w, circleLoop)),
    );
    const s1 = eqSym(
      circleLoopSpaceG,
      appG(conjFn, dq),
      appG(conjFn, q),
      eqAp(circleLoopSpaceG, circleLoopSpaceG, conjFn, dq, q, decEnc),
    );
    const s2 = eqTrans(
      circleLoopSpaceG,
      appG(conjFn, q),
      appG(conjFn, dq),
      dq,
      appG(conjDecode, appG(globalRef('Circle.encodeBase'), q)),
      s1,
    );
    return eqTrans(circleLoopSpaceG, appG(conjFn, q), dq, q, decEnc, s2);
  });
})();

export const h1CircleEquivIntTy: Term = inverseDataG(trunc0G(arrG(circleG, circleG)), intCarrierG);

export const h1CircleEquivIntProof: Term = (() => {
  const freeLoopC = sigmaG('y', circleG, (y) => eqG(circleG, y, y));
  const TFL = trunc0G(freeLoopC);
  const loopFam = lamG('y', circleG, (y) => eqG(circleG, y, y));
  const degMotive = (y: Term): Term => arrG(eqG(circleG, y, y), intCarrierG);
  const degMotiveLam = lamG('y', circleG, degMotive);
  const fnAtBase = arrG(circleLoopSpaceG, intCarrierG);
  const encBase = globalRef('Circle.encodeBase');

  // Transport in `y => (y = y) -> Int` along `circleLoop`:
  const coeArrow = (() => {
    const lhsAt = (y0: Term, p0: Term): Term =>
      coeG(
        0,
        fnAtBase,
        degMotive(y0),
        eqAp(circleG, grpdU(0), degMotiveLam, circleBase, y0, p0),
        encBase,
      );
    const rhsAt = (y0: Term, p0: Term): Term =>
      lamG('v', eqG(circleG, y0, y0), (v) =>
        appG(
          encBase,
          coeG(
            0,
            eqG(circleG, y0, y0),
            circleLoopSpaceG,
            eqSym(grpdU(0), circleLoopSpaceG, eqG(circleG, y0, y0), eqAp(circleG, grpdU(0), loopFam, circleBase, y0, p0)),
            v,
          ),
        ),
      );
    return eqJ(
      circleG,
      circleBase,
      ['y0', 'p0'],
      (y0, p0) => eqG(degMotive(y0), lhsAt(y0, p0), rhsAt(y0, p0)),
      refl(fnAtBase, encBase),
      circleBase,
      circleLoop,
    );
  })();

  const invLoop = eqSym(circleG, circleBase, circleBase, circleLoop);
  const explicitFn = lamG('v', circleLoopSpaceG, (v) =>
    appG(
      encBase,
      coeG(
        0,
        circleLoopSpaceG,
        circleLoopSpaceG,
        eqSym(grpdU(0), circleLoopSpaceG, circleLoopSpaceG, eqAp(circleG, grpdU(0), loopFam, circleBase, circleBase, circleLoop)),
        v,
      ),
    ),
  );
  const pwDegLoop = lamG('v', circleLoopSpaceG, (v) => {
    const backV = coeG(
      0,
      circleLoopSpaceG,
      circleLoopSpaceG,
      eqSym(grpdU(0), circleLoopSpaceG, circleLoopSpaceG, eqAp(circleG, grpdU(0), loopFam, circleBase, circleBase, circleLoop)),
      v,
    );
    // `eqSym(ap loopFam loop) ≡ ap loopFam invLoop`, so `coeHomotopyEqTerm(..., invLoop, v)` gives
    // `backV = eqTrans(invLoop, eqTrans(v, eqSym(invLoop))) ≡ eqTrans(invLoop, eqTrans(v, circleLoop))`!
    const stepCoe = coeHomotopyEqTerm(
      0,
      circleG,
      circleG,
      lamG('w', circleG, (w) => w),
      lamG('w', circleG, (w) => w),
      circleBase,
      circleBase,
      invLoop,
      v,
    );
    const stepConj = appG(globalRef('Spectra.circle_loop_conj_id'), v);
    const backEqV = eqTrans(
      circleLoopSpaceG,
      backV,
      eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, eqTrans(circleG, circleBase, circleBase, circleBase, v, circleLoop)),
      v,
      stepConj,
      stepCoe,
    );
    return eqAp(circleLoopSpaceG, intCarrierG, encBase, backV, v, backEqV);
  });

  const degLoopCase = eqTrans(
    fnAtBase,
    coeG(0, fnAtBase, fnAtBase, eqAp(circleG, grpdU(0), degMotiveLam, circleBase, circleBase, circleLoop), encBase),
    explicitFn,
    encBase,
    piFunext('v', circleLoopSpaceG, () => intCarrierG, explicitFn, encBase, pwDegLoop),
    coeArrow,
  );

  const degDep = lamG('y', circleG, (y) => circleInd(0, 'y', degMotive, encBase, degLoopCase, y));

  const toInt = lamG('u', TFL, (u) =>
    trunc0Ind(
      0,
      freeLoopC,
      '_u',
      () => intCarrierG,
      lamG('_u', TFL, () => globalRef('Int.isSet')),
      'yl',
      (yl) => appG(degDep, fstG(yl), sndG(yl)),
      u,
    ),
  );

  const fromInt = lamG('z', intCarrierG, (z) =>
    trunc0In(
      freeLoopC,
      pairG('y', circleG, (y) => eqG(circleG, y, y), circleBase, appG(globalRef('Circle.decodeBase'), z)),
    ),
  );

  const rightInv = lamG('z', intCarrierG, (z) => appG(globalRef('Circle.encodeBase_decodeBase'), z));

  const leftInv = lamG('u', TFL, (u) => {
    const M = (w: Term): Term => eqG(TFL, appG(fromInt, appG(toInt, w)), w);
    const isSetM = lamG('w', TFL, (w) =>
      appG(
        globalRef('JoinSpectra.__propIsSet'),
        M(w),
        eqInSetIsProp(TFL, trunc0IsSet(freeLoopC), appG(fromInt, appG(toInt, w)), w),
      ),
    );
    return trunc0Ind(
      0,
      freeLoopC,
      'w',
      M,
      isSetM,
      'yl',
      (yl) => {
        const N = (y: Term): Term =>
          piG('q', eqG(circleG, y, y), (q) =>
            eqG(
              TFL,
              appG(fromInt, appG(degDep, y, q)),
              trunc0In(freeLoopC, pairG('y0', circleG, (y0) => eqG(circleG, y0, y0), y, q)),
            ),
          );
        const nPropAtBase = piOfPropIsProp(
          'q',
          circleLoopSpaceG,
          (q) =>
            eqG(
              TFL,
              appG(fromInt, appG(encBase, q)),
              trunc0In(freeLoopC, pairG('y0', circleG, (y0) => eqG(circleG, y0, y0), circleBase, q)),
            ),
          (q) => {
            const lhs = appG(fromInt, appG(encBase, q));
            const rhs = trunc0In(freeLoopC, pairG('y0', circleG, (y0) => eqG(circleG, y0, y0), circleBase, q));
            return eqInSetIsProp(TFL, trunc0IsSet(freeLoopC), lhs, rhs);
          },
        );
        const baseN = lamG('q', circleLoopSpaceG, (q) =>
          eqAp(
            circleLoopSpaceG,
            TFL,
            lamG('r', circleLoopSpaceG, (r) =>
              trunc0In(freeLoopC, pairG('y0', circleG, (y0) => eqG(circleG, y0, y0), circleBase, r)),
            ),
            appG(globalRef('Circle.decodeBase'), appG(encBase, q)),
            q,
            appG(globalRef('Circle.decodeBase_encodeBase'), q),
          ),
        );
        const loopNTr = coeG(
          0,
          N(circleBase),
          N(circleBase),
          eqAp(circleG, grpdU(0), lamG('y', circleG, N), circleBase, circleBase, circleLoop),
          baseN,
        );
        return appG(
          circleInd(0, 'y', N, baseN, appG(nPropAtBase, loopNTr, baseN), fstG(yl)),
          sndG(yl),
        );
      },
      u,
    );
  });

  const tflEqvInt = mkInverseData(TFL, intCarrierG, toInt, fromInt, leftInv, rightInv);
  return compTypeEquiv(
    trunc0G(arrG(circleG, circleG)),
    TFL,
    intCarrierG,
    appG(
      globalRef('Spectra.trunc0_equiv_cong'),
      arrG(circleG, circleG),
      freeLoopC,
      appG(globalRef('JoinSpectra.circle_free_map_equiv'), circleG),
    ),
    tflEqvInt,
  );
})();

/**
 * **`H^2(S^1; Z) ≃ Unit` (`h2CircleK2VanishesProof`, `0` axioms!)**:
 * For ANY 0-connected delooping stage `(E2, e2)` with `(e2 =_{E2} e2) ≃ Circle` (the defining
 * axioms of `K(Z, 2)`!), `Trunc0(Circle -> E2) ≃ Unit` (`H^2(S^1; Z) = 0`)!
 */
export function is0ConnectedPointedG(X: Term, x0: Term): Term {
  return piG('P', arrG(X, grpdU(0)), (P) =>
    arrG(piG('y', X, (y) => isPropGrpdG(appG(P, y))), arrG(appG(P, x0), piG('y', X, (y) => appG(P, y)))),
  );
}

export const h2CircleK2VanishesTy: Term = piG('E2', grpdU(0), (E2) =>
  piG('e2', E2, (e2) =>
    arrG(
      is0ConnectedPointedG(E2, e2),
      arrG(inverseDataG(eqG(E2, e2, e2), circleG), inverseDataG(trunc0G(arrG(circleG, E2)), unitG)),
    ),
  ),
);

export const h2CircleK2VanishesProof: Term = lamG('E2', grpdU(0), (E2) =>
  lamG('e2', E2, (e2) =>
    lamG('connE2', is0ConnectedPointedG(E2, e2), (connE2) =>
      lamG('loopEqvS1', inverseDataG(eqG(E2, e2, e2), circleG), (loopEqvS1) => {
        const freeE2 = sigmaG('y', E2, (y) => eqG(E2, y, y));
        const TF = trunc0G(freeE2);
        const basePt = trunc0In(freeE2, pairG('y', E2, (y) => eqG(E2, y, y), e2, refl(E2, e2)));
        const toFn = lamG('_u', TF, () => tt);
        const fromFn = lamG('_t', unitG, () => basePt);
        const rightInv = lamG('_t', unitG, () => refl(unitG, tt));

        const toS1 = fstG(loopEqvS1);
        const fromS1 = fstG(sndG(loopEqvS1));
        const leftS1 = fstG(sndG(sndG(loopEqvS1)));

        // Every `x : Circle` satisfies `trunc0In(e2, fromS1 x) = trunc0In(e2, fromS1 circleBase)`:
        const ptLoop = (ell: Term): Term =>
          trunc0In(freeE2, pairG('y', E2, (y) => eqG(E2, y, y), e2, ell));
        const s1Conn = (x: Term): Term => {
          const MC = (z: Term): Term => eqG(TF, ptLoop(appG(fromS1, z)), ptLoop(appG(fromS1, circleBase)));
          const loopTr = coeG(
            0,
            MC(circleBase),
            MC(circleBase),
            eqAp(circleG, grpdU(0), lamG('z', circleG, MC), circleBase, circleBase, circleLoop),
            refl(TF, ptLoop(appG(fromS1, circleBase))),
          );
          const loopCase = appG(
            eqInSetIsProp(TF, trunc0IsSet(freeE2), ptLoop(appG(fromS1, circleBase)), ptLoop(appG(fromS1, circleBase))),
            loopTr,
            refl(TF, ptLoop(appG(fromS1, circleBase))),
          );
          return circleInd(0, 'z', MC, refl(TF, ptLoop(appG(fromS1, circleBase))), loopCase, x);
        };

        // At `y = e2`, every `ell : e2 = e2` satisfies `basePt = ptLoop(ell)`:
        const atBaseE2 = lamG('ell', eqG(E2, e2, e2), (ell) => {
          const eqEll = eqTrans(
            TF,
            ptLoop(ell),
            ptLoop(appG(fromS1, appG(toS1, ell))),
            ptLoop(appG(fromS1, circleBase)),
            s1Conn(appG(toS1, ell)),
            eqSym(
              TF,
              ptLoop(appG(fromS1, appG(toS1, ell))),
              ptLoop(ell),
              eqAp(eqG(E2, e2, e2), TF, lamG('r', eqG(E2, e2, e2), ptLoop), appG(fromS1, appG(toS1, ell)), ell, appG(leftS1, ell)),
            ),
          );
          const eqRefl = eqTrans(
            TF,
            basePt,
            ptLoop(appG(fromS1, appG(toS1, refl(E2, e2)))),
            ptLoop(appG(fromS1, circleBase)),
            s1Conn(appG(toS1, refl(E2, e2))),
            eqSym(
              TF,
              ptLoop(appG(fromS1, appG(toS1, refl(E2, e2)))),
              basePt,
              eqAp(eqG(E2, e2, e2), TF, lamG('r', eqG(E2, e2, e2), ptLoop), appG(fromS1, appG(toS1, refl(E2, e2))), refl(E2, e2), appG(leftS1, refl(E2, e2))),
            ),
          );
          return eqTrans(
            TF,
            basePt,
            ptLoop(appG(fromS1, circleBase)),
            ptLoop(ell),
            eqSym(TF, ptLoop(ell), ptLoop(appG(fromS1, circleBase)), eqEll),
            eqRefl,
          );
        });

        const Q = lamG('y', E2, (y) =>
          piG('ell', eqG(E2, y, y), (ell) =>
            eqG(TF, basePt, trunc0In(freeE2, pairG('y0', E2, (y0) => eqG(E2, y0, y0), y, ell))),
          ),
        );
        const QisProp = lamG('y', E2, (y) =>
          piOfPropIsProp(
            'ell',
            eqG(E2, y, y),
            (ell) =>
              eqG(TF, basePt, trunc0In(freeE2, pairG('y0', E2, (y0) => eqG(E2, y0, y0), y, ell))),
            (ell) =>
              eqInSetIsProp(
                TF,
                trunc0IsSet(freeE2),
                basePt,
                trunc0In(freeE2, pairG('y0', E2, (y0) => eqG(E2, y0, y0), y, ell)),
              ),
          ),
        );
        const allY = appG(connE2, Q, QisProp, atBaseE2);

        const leftInv = lamG('u', TF, (u) => {
          const M = (w: Term): Term => eqG(TF, basePt, w);
          const isSetM = lamG('w', TF, (w) =>
            appG(globalRef('JoinSpectra.__propIsSet'), M(w), eqInSetIsProp(TF, trunc0IsSet(freeE2), basePt, w)),
          );
          return trunc0Ind(0, freeE2, 'w', M, isSetM, 'yl', (yl) => appG(allY, fstG(yl), sndG(yl)), u);
        });

        const tfEqvUnit = mkInverseData(TF, unitG, toFn, fromFn, leftInv, rightInv);
        return compTypeEquiv(
          trunc0G(arrG(circleG, E2)),
          TF,
          unitG,
          appG(
            globalRef('Spectra.trunc0_equiv_cong'),
            arrG(circleG, E2),
            freeE2,
            appG(globalRef('JoinSpectra.circle_free_map_equiv'), E2),
          ),
          tfEqvUnit,
        );
      }),
    ),
  ),
);

// ============================================================================
// 6. Soundness & Negative Controls (`NC-13a`, `0` axioms!)
// ============================================================================

/** `NC-13a.1`: `eqAp` composition fusion holds judgmentally by `refl` on `pushout-glue`! */
export const pushoutGlueApFusionTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', grpdU(0), (B) =>
    piG('C', grpdU(0), (C) =>
      piG('D', grpdU(0), (D) =>
        piG('E', grpdU(0), (E) =>
          piG('f', arrG(C, A), (f) =>
            piG('g', arrG(C, B), (g) =>
              piG('h1', arrG(pushoutG(A, B, C, f, g), D), (h1) =>
                piG('h2', arrG(D, E), (h2) =>
                  piG('c', C, (c) => {
                    const P = pushoutG(A, B, C, f, g);
                    const inlFc = pushoutInl(A, B, C, f, g, appG(f, c));
                    const inrGc = pushoutInr(A, B, C, f, g, appG(g, c));
                    const gc = pushoutGlue(A, B, C, f, g, c);
                    const lhs = eqAp(
                      D,
                      E,
                      h2,
                      appG(h1, inlFc),
                      appG(h1, inrGc),
                      eqAp(P, D, h1, inlFc, inrGc, gc),
                    );
                    const rhs = eqAp(
                      P,
                      E,
                      lamG('u', P, (u) => appG(h2, appG(h1, u))),
                      inlFc,
                      inrGc,
                      gc,
                    );
                    return eqG(eqG(E, appG(h2, appG(h1, inlFc)), appG(h2, appG(h1, inrGc))), lhs, rhs);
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

export const pushoutGlueApFusionProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('C', grpdU(0), (C) =>
      lamG('D', grpdU(0), (D) =>
        lamG('E', grpdU(0), (E) =>
          lamG('f', arrG(C, A), (f) =>
            lamG('g', arrG(C, B), (g) =>
              lamG('h1', arrG(pushoutG(A, B, C, f, g), D), (h1) =>
                lamG('h2', arrG(D, E), (h2) =>
                  lamG('c', C, (c) => {
                    const P = pushoutG(A, B, C, f, g);
                    const inlFc = pushoutInl(A, B, C, f, g, appG(f, c));
                    const inrGc = pushoutInr(A, B, C, f, g, appG(g, c));
                    const gc = pushoutGlue(A, B, C, f, g, c);
                    return refl(
                      eqG(E, appG(h2, appG(h1, inlFc)), appG(h2, appG(h1, inrGc))),
                      eqAp(P, E, lamG('u', P, (u) => appG(h2, appG(h1, u))), inlFc, inrGc, gc),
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

/** `NC-13a.3a`: `IsSetGrpd(Susp Bool) -> Empty` (`0` axioms). */
export const suspBoolNotIsSetTy: Term = arrG(isSetGrpdG(suspG(boolG)), emptyG);

export const suspBoolNotIsSetProof: Term = lamG('hSetSB', isSetGrpdG(suspG(boolG)), (hSetSB) =>
  appG(
    globalRef('Circle.not_isSet'),
    isSetFromInverseData(circleG, suspG(boolG), globalRef('Spectra.circle_equiv_susp_bool'), hSetSB),
  ),
);

/**
 * **`NC-13a.3b` (`suspCircleNotIsGroupoidProof` & `suspCircleNotIsSetProof`, `0` axioms!)**:
 * Constructs the Kraus–von Raumer / Whitehead family `P : Susp(Circle) -> Grpd 0` using
 * `rotHom : Π x : Circle, x = x` (`rotHom base ≡ Circle.loop`) and `uaIdLoop(0, Circle, rotHom)`,
 * proving that the 2-sphere `S^2 := Susp(Circle)` is **NOT a 1-groupoid** (`π_2(S^2) != 0`),
 * and a fortiori **NOT a set**!
 */
export const circleRotSelfHomotopyDef: Term = (() => {
  const M = (x: Term): Term => eqG(circleG, x, x);
  const lhsTr = coeG(
    0,
    circleLoopSpaceG,
    circleLoopSpaceG,
    eqAp(circleG, grpdU(0), lamG('x', circleG, M), circleBase, circleBase, circleLoop),
    circleLoop,
  );
  // `coeHomotopyEqTerm(..., loop, loop)` gives `lhsTr = eqTrans(loop, eqTrans(loop, invLoop))`!
  const stepTr = coeHomotopyEqTerm(
    0,
    circleG,
    circleG,
    lamG('w', circleG, (w) => w),
    lamG('w', circleG, (w) => w),
    circleBase,
    circleBase,
    circleLoop,
    circleLoop,
  );
  const rightCancel = pathRightInvCancel(circleG, circleBase, circleBase, circleLoop);
  const stepCancel = eqAp(
    circleLoopSpaceG,
    circleLoopSpaceG,
    lamG('r', circleLoopSpaceG, (r) => eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, r)),
    eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, eqSym(circleG, circleBase, circleBase, circleLoop)),
    refl(circleG, circleBase),
    rightCancel,
  );
  const loopCase = eqTrans(
    circleLoopSpaceG,
    lhsTr,
    eqTrans(
      circleG,
      circleBase,
      circleBase,
      circleBase,
      circleLoop,
      eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, eqSym(circleG, circleBase, circleBase, circleLoop)),
    ),
    circleLoop,
    stepCancel,
    stepTr,
  );
  return lamG('x', circleG, (x) => circleInd(0, 'x', M, circleLoop, loopCase, x));
})();

export const suspCircleNotIsGroupoidTy: Term = arrG(isGroupoidGrpdG(suspG(circleG)), emptyG);

export const suspCircleNotIsGroupoidProof: Term = lamG('is1S2', isGroupoidGrpdG(suspG(circleG)), (is1S2) => {
  const S2 = suspG(circleG);
  const N = suspNorth(circleG);
  const S = suspSouth(circleG);
  const cC = lamG('_x', circleG, () => tt);
  const eqCC = eqG(grpdU(0), circleG, circleG);
  const reflC = refl(grpdU(0), circleG);
  const rotHom = globalRef('Spectra.circleRotSelfHomotopy');

  // 2-loop `alpha2 : reflC =_{Circle = Circle} reflC`
  const alpha2 = uaIdLoop(0, circleG, rotHom);
  // `glueFn : Circle -> (Circle =_{Grpd 0} Circle)` sending `base |-> reflC`, `loop |-> alpha2`
  const glueFn = lamG('x', circleG, (x) =>
    circleInd(1, '_x', () => eqCC, reflC, alpha2, x),
  );
  // Whitehead family `P : Susp(Circle) -> Grpd 0`
  const P = lamG('u', S2, (u) =>
    pushoutRecTerm(1, unitG, unitG, circleG, cC, cC, grpdU(0), () => circleG, () => circleG, (x) => appG(glueFn, x), u),
  );

  // `m(x) := suspMerid(Circle, x) : N =_{S2} S`
  const mFn = lamG('x', circleG, (x) => suspMerid(circleG, x));
  const mBase = suspMerid(circleG, circleBase);
  // `k1(x) := ap P (m x) : Circle =_{Grpd 0} Circle`
  const k1 = lamG('x', circleG, (x) => eqAp(S2, grpdU(0), P, N, S, appG(mFn, x)));
  // For each `x : Circle`, `H(x) : k1(x) = glueFn(x)`
  const H = lamG('x', circleG, (x) =>
    pushoutRecGlueEqApTerm(1, unitG, unitG, circleG, cC, cC, grpdU(0), () => circleG, () => circleG, (x1) => appG(glueFn, x1), x),
  );
  const hBase = appG(H, circleBase); // `k1(base) = reflC`

  // 1. From `is1S2 : IsGroupoidGrpd(S2)`, `N =_{S2} S` is a set, so `ap mFn circleLoop = refl(N = S, mBase)`!
  const theta = eqAp(circleG, eqG(S2, N, S), mFn, circleBase, circleBase, circleLoop);
  const thetaEqRefl = appG(is1S2, N, S, mBase, mBase, theta, refl(eqG(S2, N, S), mBase));
  // By `endash` `eqAp` composition fusion, `ap (p => ap P p) theta ≡ ap k1 circleLoop`!
  const apPOnNS = lamG('p', eqG(S2, N, S), (p) => eqAp(S2, grpdU(0), P, N, S, p));
  const apK1EqRefl = eqAp(
    eqG(eqG(S2, N, S), mBase, mBase),
    eqG(eqCC, appG(k1, circleBase), appG(k1, circleBase)),
    lamG('w', eqG(eqG(S2, N, S), mBase, mBase), (w) =>
      eqAp(eqG(S2, N, S), eqCC, apPOnNS, mBase, mBase, w),
    ),
    theta,
    refl(eqG(S2, N, S), mBase),
    thetaEqRefl,
  );

  // 2. Relate `ap k1 circleLoop` and `ap glueFn circleLoop` via `apd H circleLoop` + `coeHomotopyEqTerm`:
  const eqFam = lamG('x', circleG, (x) => eqG(eqCC, appG(k1, x), appG(glueFn, x)));
  const apdHOnLoop = eqJ(
    circleG,
    circleBase,
    ['y1', 'p1'],
    (y1, p1) =>
      eqG(
        eqG(eqCC, appG(k1, y1), appG(glueFn, y1)),
        coeG(1, eqG(eqCC, appG(k1, circleBase), reflC), eqG(eqCC, appG(k1, y1), appG(glueFn, y1)), eqAp(circleG, grpdU(1), eqFam, circleBase, y1, p1), hBase),
        appG(H, y1),
      ),
    refl(eqG(eqCC, appG(k1, circleBase), reflC), hBase),
    circleBase,
    circleLoop,
  );
  const trFormula = coeHomotopyEqTerm(1, circleG, eqCC, k1, glueFn, circleBase, circleBase, circleLoop, hBase);
  const apK1 = eqAp(circleG, eqCC, k1, circleBase, circleBase, circleLoop);
  const apGlue = eqAp(circleG, eqCC, glueFn, circleBase, circleBase, circleLoop);
  const conjRhs = eqTrans(
    eqCC,
    appG(k1, circleBase),
    reflC,
    reflC,
    apGlue,
    eqTrans(
      eqCC,
      appG(k1, circleBase),
      appG(k1, circleBase),
      reflC,
      hBase,
      eqSym(eqCC, appG(k1, circleBase), appG(k1, circleBase), apK1),
    ),
  );
  // `conjRhs = hBase`
  const conjEqHBase = eqTrans(
    eqG(eqCC, appG(k1, circleBase), reflC),
    conjRhs,
    coeG(1, eqG(eqCC, appG(k1, circleBase), reflC), eqG(eqCC, appG(k1, circleBase), reflC), eqAp(circleG, grpdU(1), eqFam, circleBase, circleBase, circleLoop), hBase),
    hBase,
    apdHOnLoop,
    eqSym(
      eqG(eqCC, appG(k1, circleBase), reflC),
      coeG(1, eqG(eqCC, appG(k1, circleBase), reflC), eqG(eqCC, appG(k1, circleBase), reflC), eqAp(circleG, grpdU(1), eqFam, circleBase, circleBase, circleLoop), hBase),
      conjRhs,
      trFormula,
    ),
  );
  // Substitute `apK1 = refl` into `conjRhs`: `conjRhs = eqTrans(apGlue, hBase)`!
  const substRefl = eqAp(
    eqG(eqCC, appG(k1, circleBase), appG(k1, circleBase)),
    eqG(eqCC, appG(k1, circleBase), reflC),
    lamG('q', eqG(eqCC, appG(k1, circleBase), appG(k1, circleBase)), (q) =>
      eqTrans(
        eqCC,
        appG(k1, circleBase),
        reflC,
        reflC,
        apGlue,
        eqTrans(eqCC, appG(k1, circleBase), appG(k1, circleBase), reflC, hBase, eqSym(eqCC, appG(k1, circleBase), appG(k1, circleBase), q)),
      ),
    ),
    apK1,
    refl(eqCC, appG(k1, circleBase)),
    apK1EqRefl,
  );
  // Hence `eqTrans(apGlue, hBase) = hBase`! Cancel `hBase` on the right (`eqTrans(eqSym hBase, ...)`):
  const prodEqHBase = eqTrans(
    eqG(eqCC, appG(k1, circleBase), reflC),
    eqTrans(eqCC, appG(k1, circleBase), reflC, reflC, apGlue, hBase),
    conjRhs,
    hBase,
    conjEqHBase,
    eqSym(
      eqG(eqCC, appG(k1, circleBase), reflC),
      conjRhs,
      eqTrans(eqCC, appG(k1, circleBase), reflC, reflC, apGlue, hBase),
      substRefl,
    ),
  );
  // General 5-line cancellation: if `u : x = y` and `v : y = y`, `(v ∙ u = u) -> (v = refl y)` by `eqJ` on `u`!
  const cancelRightH = appG(
    eqJ(
      eqCC,
      appG(k1, circleBase),
      ['yv', 'uv'],
      (yv, uv) =>
        piG('vv', eqG(eqCC, yv, yv), (vv) =>
          arrG(
            eqG(eqG(eqCC, appG(k1, circleBase), yv), eqTrans(eqCC, appG(k1, circleBase), yv, yv, vv, uv), uv),
            eqG(eqG(eqCC, yv, yv), vv, refl(eqCC, yv)),
          ),
        ),
      lamG('vv', eqG(eqCC, appG(k1, circleBase), appG(k1, circleBase)), (vv) =>
        lamG('heq', eqG(eqG(eqCC, appG(k1, circleBase), appG(k1, circleBase)), vv, refl(eqCC, appG(k1, circleBase))), (heq) => heq),
      ),
      reflC,
      hBase,
    ),
    apGlue,
    prodEqHBase,
  ); // `: apGlue = refl(eqCC, reflC)`!

  // 3. By `circleIndLoopBeta` (+ `apdConstEqApTerm`), `apGlue = alpha2`:
  const rawGlueBeta = circleIndLoopBeta(1, '_x', () => eqCC, reflC, alpha2);
  const apdGlueEq = apdConstEqApTerm(1, circleG, eqCC, glueFn, circleBase, circleBase, circleLoop);
  const apdGlueVal = eqJ(
    circleG,
    circleBase,
    ['y1', 'p1'],
    (y1, p1) =>
      eqG(
        eqCC,
        coeG(1, eqCC, eqCC, eqAp(circleG, grpdU(1), lamG('_', circleG, () => eqCC), circleBase, y1, p1), reflC),
        appG(glueFn, y1),
      ),
    refl(eqCC, reflC),
    circleBase,
    circleLoop,
  );
  const apGlueEqAlpha2 = eqTrans(
    eqG(eqCC, reflC, reflC),
    apGlue,
    apdGlueVal,
    alpha2,
    rawGlueBeta,
    eqSym(eqG(eqCC, reflC, reflC), apdGlueVal, apGlue, apdGlueEq),
  );
  const alpha2EqRefl = eqTrans(
    eqG(eqCC, reflC, reflC),
    alpha2,
    apGlue,
    refl(eqCC, reflC),
    cancelRightH,
    eqSym(eqG(eqCC, reflC, reflC), apGlue, alpha2, apGlueEqAlpha2),
  );

  // 4. Evaluate `evBase := q => coe(0, Circle, Circle, q, circleBase)` on `alpha2 = refl`:
  const evBase = lamG('q', eqCC, (q) => coeG(0, circleG, circleG, q, circleBase));
  const apEvAlpha2EqRefl = eqAp(
    eqG(eqCC, reflC, reflC),
    circleLoopSpaceG,
    lamG('r', eqG(eqCC, reflC, reflC), (r) => eqAp(eqCC, circleG, evBase, reflC, reflC, r)),
    alpha2,
    refl(eqCC, reflC),
    alpha2EqRefl,
  );
  // By `uaIdLoopBeta`: `ap evBase alpha2 = rotHom(circleBase) ≡ circleLoop`!
  const uaBeta = uaIdLoopBeta(0, circleG, rotHom, circleBase);
  const loopEqRefl = eqTrans(
    circleLoopSpaceG,
    circleLoop,
    eqAp(eqCC, circleG, evBase, reflC, reflC, alpha2),
    refl(circleG, circleBase),
    apEvAlpha2EqRefl,
    eqSym(circleLoopSpaceG, eqAp(eqCC, circleG, evBase, reflC, reflC, alpha2), circleLoop, uaBeta),
  );
  return appG(globalRef('Circle.loop_ne_refl'), loopEqRefl);
});

export const suspCircleNotIsSetTy: Term = arrG(isSetGrpdG(suspG(circleG)), emptyG);

export const suspCircleNotIsSetProof: Term = lamG('hSetS2', isSetGrpdG(suspG(circleG)), (hSetS2) =>
  appG(
    globalRef('Spectra.susp_circle_not_isGroupoid'),
    lamG('x', suspG(circleG), (x) =>
      lamG('y', suspG(circleG), (y) =>
        appG(
          globalRef('JoinSpectra.__propIsSet'),
          eqG(suspG(circleG), x, y),
          eqInSetIsProp(suspG(circleG), hSetS2, x, y),
        ),
      ),
    ),
  ),
);

/**
 * **`NC-13a.4` Pointed vs. Unpointed Basepoint Separation (`h0EmptyPlusEquivIntProof`,
 * `h0EmptyEquivUnitProof`, & `h0EmptyPlusNotEquivEmptyProof`, `0` axioms!)**:
 *   - `H^0(fst(∅_+); Z) = Trunc0((Empty + Unit) -> Int) ≃ Int` (`≃ H^0(1; Z)`)
 *   - `H^0(∅; Z) = Trunc0(Empty -> Int) ≃ Unit`
 *   - `TypeEquiv(Trunc0((Empty + Unit) -> Int), Trunc0(Empty -> Int)) -> Empty`!
 */
export const h0EmptyEquivUnitTy: Term = inverseDataG(trunc0G(arrG(emptyG, intCarrierG)), unitG);

export const h0EmptyEquivUnitProof: Term = (() => {
  const mapE = arrG(emptyG, intCarrierG);
  const vacFn = lamG('e', emptyG, (e) => emptyElim('_e', () => intCarrierG, e));
  const emptyMapEqvUnit = mkInverseData(
    mapE,
    unitG,
    lamG('_f', mapE, () => tt),
    lamG('_u', unitG, () => vacFn),
    lamG('f', mapE, (f) =>
      piFunext(
        'e',
        emptyG,
        () => intCarrierG,
        vacFn,
        f,
        lamG('e', emptyG, (e) => emptyElim('ev', (ev) => eqG(intCarrierG, appG(vacFn, ev), appG(f, ev)), e)),
      ),
    ),
    lamG('_u', unitG, () => refl(unitG, tt)),
  );
  return compTypeEquiv(
    trunc0G(mapE),
    trunc0G(unitG),
    unitG,
    appG(globalRef('Spectra.trunc0_equiv_cong'), mapE, unitG, emptyMapEqvUnit),
    appG(globalRef('Spectra.set_equiv_trunc0'), unitG, unitIsSetProof),
  );
})();

export const h0EmptyPlusEquivIntTy: Term = inverseDataG(
  trunc0G(arrG(sumG(emptyG, unitG), intCarrierG)),
  intCarrierG,
);

export const h0EmptyPlusEquivIntProof: Term = (() => {
  const EP = sumG(emptyG, unitG);
  const mapEP = arrG(EP, intCarrierG);
  const epEqvInt = mkInverseData(
    mapEP,
    intCarrierG,
    lamG('f', mapEP, (f) => appG(f, inr(emptyG, unitG, tt))),
    lamG('z', intCarrierG, (z) =>
      lamG('s', EP, (s) => sumElim(emptyG, unitG, '_s', () => intCarrierG, 'e', (e) => emptyElim('_e', () => intCarrierG, e), '_u', () => z, s)),
    ),
    lamG('f', mapEP, (f) => {
      const z = appG(f, inr(emptyG, unitG, tt));
      const rFn = lamG('s', EP, (s) =>
        sumElim(emptyG, unitG, '_s', () => intCarrierG, 'e', (e) => emptyElim('_e', () => intCarrierG, e), '_u', () => z, s),
      );
      return piFunext(
        's',
        EP,
        () => intCarrierG,
        rFn,
        f,
        lamG('s', EP, (s) =>
          sumElim(
            emptyG,
            unitG,
            'sv',
            (sv) => eqG(intCarrierG, appG(rFn, sv), appG(f, sv)),
            'e',
            (e) => emptyElim('ev', (ev) => eqG(intCarrierG, appG(rFn, inl(emptyG, unitG, ev)), appG(f, inl(emptyG, unitG, ev))), e),
            '_u',
            () => refl(intCarrierG, z),
            s,
          ),
        ),
      );
    }),
    lamG('z', intCarrierG, (z) => refl(intCarrierG, z)),
  );
  return compTypeEquiv(
    trunc0G(mapEP),
    trunc0G(intCarrierG),
    intCarrierG,
    appG(globalRef('Spectra.trunc0_equiv_cong'), mapEP, intCarrierG, epEqvInt),
    appG(globalRef('Spectra.set_equiv_trunc0'), intCarrierG, globalRef('Int.isSet')),
  );
})();

export const intNotEquivUnitTy: Term = arrG(inverseDataG(intCarrierG, unitG), emptyG);

export const intNotEquivUnitProof: Term = lamG('eqv', inverseDataG(intCarrierG, unitG), (eqv) => {
  const fromU = fstG(sndG(eqv));
  const leftInv = fstG(sndG(sndG(eqv)));
  const z0 = intZeroTerm;
  const z1 = inl(natG, natG, succ(zero));
  // `fromU(tt) = z0` and `fromU(tt) = z1` (since `fst(eqv)(z) ≡ tt` by `Unit` eta!):
  const eq0 = appG(leftInv, z0); // `fromU(toU z0) = z0`, and `toU z0 ≡ tt`!
  const eq1 = appG(leftInv, z1); // `fromU(toU z1) = z1`, and `toU z1 ≡ tt`!
  const zeroEqOneInt = eqTrans(
    intCarrierG,
    z0,
    appG(fromU, tt),
    z1,
    eq1,
    eqSym(intCarrierG, appG(fromU, tt), z0, eq0),
  );
  const projNat = lamG('z', intCarrierG, (z) =>
    sumElim(natG, natG, '_', () => natG, 'n', (n) => n, '_m', () => zero, z),
  );
  return appG(
    natZeroNeqSuccProof,
    zero,
    eqAp(intCarrierG, natG, projNat, z0, z1, zeroEqOneInt),
  );
});

export const h0EmptyPlusNotEquivEmptyTy: Term = arrG(
  inverseDataG(trunc0G(arrG(sumG(emptyG, unitG), intCarrierG)), trunc0G(arrG(emptyG, intCarrierG))),
  emptyG,
);

export const h0EmptyPlusNotEquivEmptyProof: Term = lamG(
  'badEqv',
  inverseDataG(trunc0G(arrG(sumG(emptyG, unitG), intCarrierG)), trunc0G(arrG(emptyG, intCarrierG))),
  (badEqv) => {
    const intToEP = symTypeEquiv(
      trunc0G(arrG(sumG(emptyG, unitG), intCarrierG)),
      intCarrierG,
      globalRef('Spectra.h0_empty_plus_equiv_int'),
    );
    const intEqvUnit = compTypeEquiv(
      intCarrierG,
      trunc0G(arrG(emptyG, intCarrierG)),
      unitG,
      compTypeEquiv(
        intCarrierG,
        trunc0G(arrG(sumG(emptyG, unitG), intCarrierG)),
        trunc0G(arrG(emptyG, intCarrierG)),
        intToEP,
        badEqv,
      ),
      globalRef('Spectra.h0_empty_equiv_unit'),
    );
    return appG(globalRef('Spectra.int_not_equiv_unit'), intEqvUnit);
  },
);

// ============================================================================
// 7. Built-In Stdlib Installer (`HoTT.Spectra`)
// ============================================================================

let _cachedSpectraGlobals: GlobalEnv | null = null;

export function installSpectraAndCohomology(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('Not')) {
    installPrelude(env);
  }
  if (!env.tryGetDeclExact('Nat.add_comm')) {
    installNatLemmas(env);
  }
  if (!env.tryGetDeclExact('Circle.loopSpaceEquivInt')) {
    installHottCircle(env);
  }
  if (!env.tryGetDeclExact('JoinSpectra.pointed_circle_map_equiv_loop')) {
    installJoinConesAndSpectra(env);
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

  if (!env.tryGetDeclExact('Spectra.cohomology_equiv_pi_neg_map_spectrum')) {
    defCore('Spectra.pushout_universal_equiv', pushoutUniversalEquivTy, pushoutUniversalEquivProof);
    defCore(
      'Spectra.Susp',
      arrG(grpdU(0), grpdU(0)),
      lamG('X', grpdU(0), (X) => suspG(X)),
    );
    defCore(
      'Spectra.SuspPointed',
      arrG(pointedGrpdG(0), pointedGrpdG(0)),
      lamG('Xpt', pointedGrpdG(0), (Xpt) => suspPointedG(Xpt)),
    );
    defCore('Spectra.circle_equiv_susp_bool', circleEquivSuspBoolTy, circleEquivSuspBoolProof);
    defCore('Spectra.susp_loop_adj_equiv', suspLoopAdjEquivTy, suspLoopAdjEquivProof);
    defCore('Spectra.cofiber_puppe_to_susp', cofiberPuppeToSuspTy, cofiberPuppeToSuspDef);
    defCore('Spectra.cofiber_map_equiv', cofiberMapEquivTy, cofiberMapEquivProof);
    defCore(
      'Spectra.addDisjointBasepoint',
      arrG(grpdU(0), pointedGrpdG(0)),
      lamG('T', grpdU(0), (T) => addDisjointBasepointG(T)),
    );
    defCore(
      'Spectra.disjoint_basepoint_adj_equiv',
      disjointBasepointAdjEquivTy,
      disjointBasepointAdjEquivProof,
    );

    defCore('Spectra.trunc0_universal_equiv', trunc0UniversalEquivTy, trunc0UniversalEquivProof);
    defCore('Spectra.trunc0_equiv_cong', trunc0EquivCongTy, trunc0EquivCongProof);
    defCore('Spectra.set_equiv_trunc0', setEquivTrunc0Ty, setEquivTrunc0Proof);
    defCore(
      'Spectra.trunc0_circle_equiv_unit',
      trunc0CircleEquivUnitTy,
      trunc0CircleEquivUnitProof,
    );
    defCore('Spectra.pi1_circle_equiv_int', pi1CircleEquivIntTy, pi1CircleEquivIntProof);

    defCore('Spectra.Prespectrum', grpdU(1), prespectrumG);
    defCore(
      'Spectra.iterSuspPointed',
      arrG(natG, arrG(pointedGrpdG(0), pointedGrpdG(0))),
      iterSuspPointedFn,
    );
    defCore(
      'Spectra.suspInftyPrespectrum',
      arrG(pointedGrpdG(0), prespectrumG),
      suspInftyPrespectrumFn,
    );
    defCore(
      'Spectra.shiftSpectrum',
      arrG(natG, arrG(omegaSpectrumG, omegaSpectrumG)),
      shiftSpectrumFn,
    );
    defCore(
      'Spectra.spectrum_map_susp_infty_equiv_zeroth',
      spectrumMapSuspInftyEquivZerothTy,
      spectrumMapSuspInftyEquivZerothProof,
    );
    defCore(
      'Spectra.__funextEquiv',
      piG('T', grpdU(0), (T) =>
        piG('Y', grpdU(0), (Y) =>
          piG('f', arrG(T, Y), (f) =>
            piG('g', arrG(T, Y), (g) =>
              inverseDataG(eqG(arrG(T, Y), f, g), piG('t', T, (t) => eqG(Y, appG(f, t), appG(g, t)))),
            ),
          ),
        ),
      ),
      funextEquivProof,
    );
    defCore(
      'Spectra.__postcompUnpointedEquiv',
      piG('T', grpdU(0), (T) =>
        piG('A', grpdU(0), (A) =>
          piG('B', grpdU(0), (B) =>
            arrG(inverseDataG(A, B), inverseDataG(arrG(T, A), arrG(T, B))),
          ),
        ),
      ),
      postcompUnpointedEquivProof,
    );
    defCore(
      'Spectra.mapSpectrumPlus',
      arrG(grpdU(0), arrG(omegaSpectrumG, omegaSpectrumG)),
      mapSpectrumPlusFn,
    );
    thmCore(
      'Spectra.shift_spectrum_zero_stage_eq',
      shiftSpectrumZeroStageEqTy,
      shiftSpectrumZeroStageEqProof,
    );
    defCore(
      'Spectra.SpectrumCohomology',
      arrG(omegaSpectrumG, arrG(natG, arrG(grpdU(0), grpdU(0)))),
      lamG('E', omegaSpectrumG, (E) =>
        lamG('n', natG, (n) => lamG('T', grpdU(0), (T) => spectrumCohomologyG(E, n, T))),
      ),
    );
    defCore(
      'Spectra.cohomology_equiv_pi_neg_map_spectrum',
      cohomologyEquivPiNegMapSpectrumTy,
      cohomologyEquivPiNegMapSpectrumProof,
    );

    defCore('Spectra.HZ_prespectrum', prespectrumG, hzPrespectrumDef);
    defCore('Spectra.h0_unit_equiv_int', h0UnitEquivIntTy, h0UnitEquivIntProof);
    defCore('Spectra.h0_s0_equiv_int_prod', h0S0EquivIntProdTy, h0S0EquivIntProdProof);
    defCore('Spectra.h0_circle_equiv_int', h0CircleEquivIntTy, h0CircleEquivIntProof);
    defCore('Spectra.h1_unit_equiv_unit', h1UnitEquivUnitTy, h1UnitEquivUnitProof);
    thmCore('Spectra.circle_loop_conj_id', circleLoopConjIdTy, circleLoopConjIdProof);
    defCore('Spectra.h1_circle_equiv_int', h1CircleEquivIntTy, h1CircleEquivIntProof);
    defCore('Spectra.h2_circle_k2_vanishes', h2CircleK2VanishesTy, h2CircleK2VanishesProof);

    // `NC-13a` Soundness & Negative Controls
    thmCore('Spectra.pushout_glue_ap_fusion', pushoutGlueApFusionTy, pushoutGlueApFusionProof);
    thmCore('Spectra.susp_bool_not_isSet', suspBoolNotIsSetTy, suspBoolNotIsSetProof);
    defCore(
      'Spectra.circleRotSelfHomotopy',
      piG('x', circleG, (x) => eqG(circleG, x, x)),
      circleRotSelfHomotopyDef,
    );
    thmCore(
      'Spectra.susp_circle_not_isGroupoid',
      suspCircleNotIsGroupoidTy,
      suspCircleNotIsGroupoidProof,
    );
    thmCore('Spectra.susp_circle_not_isSet', suspCircleNotIsSetTy, suspCircleNotIsSetProof);
    defCore('Spectra.h0_empty_equiv_unit', h0EmptyEquivUnitTy, h0EmptyEquivUnitProof);
    defCore('Spectra.h0_empty_plus_equiv_int', h0EmptyPlusEquivIntTy, h0EmptyPlusEquivIntProof);
    thmCore('Spectra.int_not_equiv_unit', intNotEquivUnitTy, intNotEquivUnitProof);
    thmCore(
      'Spectra.h0_empty_plus_not_equiv_empty',
      h0EmptyPlusNotEquivEmptyTy,
      h0EmptyPlusNotEquivEmptyProof,
    );
  }

  return env;
}

export function ensureSpectraGlobals(): GlobalEnv {
  if (!_cachedSpectraGlobals) {
    const env = ElabEnv.empty();
    installSpectraAndCohomology(env);
    _cachedSpectraGlobals = env.globals;
  }
  return _cachedSpectraGlobals;
}
