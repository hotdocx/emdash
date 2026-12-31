/**
 * Phase C2: HoTT Circle (`(circle_base = circle_base) ≃ Int`), Negative Non-Set
 * Theorems (`NC-8b`), and the Three-Pillar `WalkingEnd -> Path(Circle)` Bridge
 * (`endash/src/stdlib/hott_circle.ts`).
 *
 * Adapted from `emdash2/emdash3_2_circle_hit.lp`, `emdash3_2_integer_localization.lp`,
 * `emdash3_2_walking_circle_completion.lp`, and `emdash3_2_walking_circle_monodromy.lp`,
 * leveraging `endash`'s:
 *   1. Canonical signed integers `Int := Sum Nat Nat` (`inl n = +n`, `inr n = -(n+1)`),
 *   2. Bidirectional `p-ua` spine coercion (`coe(ua e, a) ≡ e.to a` &
 *      `coe(eqSym(ua e), b) ≡ e.from b`), and
 *   3. Judgmentally associative `VPathSpine` + transparent constant-family `PathOver`.
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  circleBase,
  circleG,
  circleInd,
  circleIndLoopBeta,
  circleIsGroupoid,
  circleLoop,
  coeG,
  compFun,
  emptyElim,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  fapp0,
  fappCell,
  globalRef,
  grpdU,
  homCat,
  inl,
  inr,
  lamG,
  natElim,
  natG,
  objGrpd,
  pairNonDepG,
  pathCat,
  pathMapFun,
  piFunext,
  piG,
  refl,
  succ,
  sumElim,
  sumG,
  tt,
  uaG,
  unitG,
  walkingBase,
  walkingEndCat,
  walkingLoop,
  zero,
} from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { MType, P, buildInlSurface, buildInrSurface, compileMatch1 } from '../../prebuilt/types/elab/match';
import { T, elabTacticTheorem } from '../../prebuilt/types/elab/tactics';
import { isIsoCellG, isSetFromInverseData, isSetGrpdG, mkInverseData, pathRightInvCancel, inverseDataG } from './equiv';
import { natIsSetProof, natIsSetFromUnit, natZeroNeqSuccProof } from './nat_set';
import {
  homBaseBaseG,
  walkingEncodeBase,
  walkingPower,
  walkingPowerEncodeRoundtripProof,
  walkingRec,
} from './walking_end';

export const pathCircleCat: CatTerm = pathCat(circleG);
export const circleLoopSpaceG: Term = eqG(circleG, circleBase, circleBase);

/** Path left-inverse cancellation `sym(r) · r = refl(u)` for `r : u =_A v` (1-step `eqJ`). */
export function pathLeftInvCancel(A: Term, u: Term, v: Term, r: Term): Term {
  return eqJ(
    A,
    u,
    ['v0', 'r0'],
    (v0, r0) =>
      eqG(
        eqG(A, u, u),
        eqTrans(A, u, v0, u, eqSym(A, u, v0, r0), r0),
        refl(A, u),
      ),
    refl(eqG(A, u, u), refl(A, u)),
    v,
    r,
  );
}

// This prefix uses only sums, naturals and ordinary path induction.
// Both signatures use the same inverse data for the integer cover.
export function installIntegerShift(env: ElabEnv): void {
  const intTerm = sumG(natG, natG);
  env.withNamespace('Int', () => {
    elabDef(env, {
      name: 'zero',
      ty: E.ident('Int'),
      body: E.app('Int.ofNat', E.natLit(0)),
    });

    elabDef(env, {
      name: 'succ',
      binders: [E.exp('z', E.ident('Int'))],
      ty: E.ident('Int'),
      body: compileMatch1({
        scrutinee: E.ident('z'),
        scrutineeType: MType.sum(E.nat(), E.nat()),
        returnTy: E.ident('Int'),
        clauses: [
          { pat: P.inl('n'), body: buildInlSurface(E.nat(), E.nat(), E.app('Nat.succ', E.ident('n'))) },
          {
            pat: P.inr('m'),
            body: compileMatch1({
              scrutinee: E.ident('m'),
              scrutineeType: MType.nat(),
              returnTy: E.ident('Int'),
              clauses: [
                { pat: P.zero(), body: buildInlSurface(E.nat(), E.nat(), E.natLit(0)) },
                { pat: P.succ('k'), body: buildInrSurface(E.nat(), E.nat(), E.ident('k')) },
              ],
            }),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'pred',
      binders: [E.exp('z', E.ident('Int'))],
      ty: E.ident('Int'),
      body: compileMatch1({
        scrutinee: E.ident('z'),
        scrutineeType: MType.sum(E.nat(), E.nat()),
        returnTy: E.ident('Int'),
        clauses: [
          {
            pat: P.inl('n'),
            body: compileMatch1({
              scrutinee: E.ident('n'),
              scrutineeType: MType.nat(),
              returnTy: E.ident('Int'),
              clauses: [
                { pat: P.zero(), body: buildInrSurface(E.nat(), E.nat(), E.natLit(0)) },
                { pat: P.succ('k'), body: buildInlSurface(E.nat(), E.nat(), E.ident('k')) },
              ],
            }),
          },
          { pat: P.inr('m'), body: buildInrSurface(E.nat(), E.nat(), E.app('Nat.succ', E.ident('m'))) },
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'pred_succ',
      binders: [E.exp('z', E.ident('Int'))],
      ty: E.eq(E.app('Int.pred', E.app('Int.succ', E.ident('z'))), E.ident('z'), E.ident('Int')),
      isSimp: true,
      proof: [
        T.cases('z', {
          inl: () => T.rfl(),
          inr: (m) => T.cases(m, { zero: T.rfl(), succ: () => T.rfl() }),
        }),
      ],
    });

    elabTacticTheorem(env, {
      name: 'succ_pred',
      binders: [E.exp('z', E.ident('Int'))],
      ty: E.eq(E.app('Int.succ', E.app('Int.pred', E.ident('z'))), E.ident('z'), E.ident('Int')),
      isSimp: true,
      proof: [
        T.cases('z', {
          inl: (n) => T.cases(n, { zero: T.rfl(), succ: () => T.rfl() }),
          inr: () => T.rfl(),
        }),
      ],
    });

    elabDef(env, {
      name: 'succEquiv',
      ty: E.core(inverseDataG(intTerm, intTerm)),
      body: E.core(
        mkInverseData(
          intTerm,
          intTerm,
          globalRef('Int.succ'),
          globalRef('Int.pred'),
          globalRef('Int.pred_succ'),
          globalRef('Int.succ_pred'),
        ),
      ),
    });
  });
}

/**
 * Install the HoTT Circle (`S^1`), `Int.succEquiv`, `Int.isSet`,
 * `Circle.loopSpaceEquivInt`, `NC-8b` negative controls (`loop_ne_refl`, `not_isSet`),
 * and the `WalkingEnd -> Path(Circle)` group-completion & monodromy bridge into `env`.
 */
export function installHottCircle(env: ElabEnv): ElabEnv {
  const intTerm = sumG(natG, natG);

  // ==========================================================================
  // 1. Signed Integer Automorphism (`Int.succ`, `Int.pred`, `Int.succEquiv`, `Int.isSet`)
  // ==========================================================================

  const ordinary = env.globals.ordinary;
  if (!ordinary) installIntegerShift(env);
  env.withNamespace('Int', () => {
    // Bijection `intToNat : Int -> Nat` (`inl n ↦ 2n`, `inr n ↦ 2n + 1`) or HoTT `Sum` encode-decode
    // gives constructive `Int.isSet : IsSetGrpd Int` without UIP!
    // Using HoTT encode-decode on `Int = Sum Nat Nat`:
    const intCodeTerm = lamG('z1', intTerm, (z1) =>
      lamG('z2', intTerm, (z2) =>
        sumElim(
          natG,
          natG,
          '_',
          () => grpdU(0),
          'n1',
          (n1) =>
            sumElim(
              natG,
              natG,
              '_',
              () => grpdU(0),
              'n2',
              (n2) => eqG(natG, n1, n2),
              '_m2',
              () => emptyG,
              z2,
            ),
          'm1',
          (m1) =>
            sumElim(
              natG,
              natG,
              '_',
              () => grpdU(0),
              '_n2',
              () => emptyG,
              'm2',
              (m2) => eqG(natG, m1, m2),
              z2,
            ),
          z1,
        ),
      ),
    );
    elabDef(env, {
      name: 'EqCode',
      ty: E.arrow(E.ident('Int'), E.ident('Int'), E.grpd(0)),
      body: E.core(intCodeTerm),
    });

    elabTheorem(env, {
      name: 'nat_isSet',
      ty: E.core(isSetGrpdG(natG)),
      proof: E.core(ordinary ? natIsSetFromUnit(globalRef('Unit.isProp')) : natIsSetProof),
    });

    const intReflCodeTerm = lamG('z', intTerm, (z) =>
      sumElim(
        natG,
        natG,
        'u',
        (u) => appG(globalRef('Int.EqCode'), u, u),
        'n',
        (n) => refl(natG, n),
        'm',
        (m) => refl(natG, m),
        z,
      ),
    );
    elabDef(env, {
      name: 'encode',
      ty: E.core(
        piG('z1', intTerm, (z1) =>
          piG('z2', intTerm, (z2) =>
            arrG(eqG(intTerm, z1, z2), appG(globalRef('Int.EqCode'), z1, z2)),
          ),
        ),
      ),
      body: E.core(
        lamG('z1', intTerm, (z1) =>
          lamG('z2', intTerm, (z2) =>
            lamG('p', eqG(intTerm, z1, z2), (p) =>
              eqJ(
                intTerm,
                z1,
                ['y', '_p'],
                (y) => appG(globalRef('Int.EqCode'), z1, y),
                appG(intReflCodeTerm, z1),
                z2,
                p,
              ),
            ),
          ),
        ),
      ),
    });

    elabDef(env, {
      name: 'decode',
      ty: E.core(
        piG('z1', intTerm, (z1) =>
          piG('z2', intTerm, (z2) =>
            arrG(appG(globalRef('Int.EqCode'), z1, z2), eqG(intTerm, z1, z2)),
          ),
        ),
      ),
      body: E.core(
        lamG('z1', intTerm, (z1) =>
          lamG('z2', intTerm, (z2) =>
            sumElim(
              natG,
              natG,
              'u1',
              (u1) => arrG(appG(globalRef('Int.EqCode'), u1, z2), eqG(intTerm, u1, z2)),
              'n1',
              (n1) =>
                sumElim(
                  natG,
                  natG,
                  'u2',
                  (u2) =>
                    arrG(
                      appG(globalRef('Int.EqCode'), inl(natG, natG, n1), u2),
                      eqG(intTerm, inl(natG, natG, n1), u2),
                    ),
                  'n2',
                  (n2) =>
                    lamG('q', eqG(natG, n1, n2), (q) =>
                      eqAp(natG, intTerm, lamG('k', natG, (k) => inl(natG, natG, k)), n1, n2, q),
                    ),
                  'm2',
                  (m2) =>
                    lamG('e', emptyG, (e) =>
                      emptyElim('_', () => eqG(intTerm, inl(natG, natG, n1), inr(natG, natG, m2)), e),
                    ),
                  z2,
                ),
              'm1',
              (m1) =>
                sumElim(
                  natG,
                  natG,
                  'u2',
                  (u2) =>
                    arrG(
                      appG(globalRef('Int.EqCode'), inr(natG, natG, m1), u2),
                      eqG(intTerm, inr(natG, natG, m1), u2),
                    ),
                  'n2',
                  (n2) =>
                    lamG('e', emptyG, (e) =>
                      emptyElim('_', () => eqG(intTerm, inr(natG, natG, m1), inl(natG, natG, n2)), e),
                    ),
                  'm2',
                  (m2) =>
                    lamG('q', eqG(natG, m1, m2), (q) =>
                      eqAp(natG, intTerm, lamG('k', natG, (k) => inr(natG, natG, k)), m1, m2, q),
                    ),
                  z2,
                ),
              z1,
            ),
          ),
        ),
      ),
    });

    elabTheorem(env, {
      name: 'code_isProp',
      ty: E.core(
        piG('z1', intTerm, (z1) =>
          piG('z2', intTerm, (z2) =>
            appG(globalRef('IsProp'), appG(globalRef('Int.EqCode'), z1, z2)),
          ),
        ),
      ),
      proof: E.core(
        lamG('z1', intTerm, (z1) =>
          lamG('z2', intTerm, (z2) =>
            sumElim(
              natG,
              natG,
              'u1',
              (u1) => appG(globalRef('IsProp'), appG(globalRef('Int.EqCode'), u1, z2)),
              'n1',
              (n1) =>
                sumElim(
                  natG,
                  natG,
                  'u2',
                  (u2) =>
                    appG(globalRef('IsProp'), appG(globalRef('Int.EqCode'), inl(natG, natG, n1), u2)),
                  'n2',
                  (n2) => appG(globalRef('Int.nat_isSet'), n1, n2),
                  '_m2',
                  () => globalRef('Empty.isProp'),
                  z2,
                ),
              'm1',
              (m1) =>
                sumElim(
                  natG,
                  natG,
                  'u2',
                  (u2) =>
                    appG(globalRef('IsProp'), appG(globalRef('Int.EqCode'), inr(natG, natG, m1), u2)),
                  '_n2',
                  () => globalRef('Empty.isProp'),
                  'm2',
                  (m2) => appG(globalRef('Int.nat_isSet'), m1, m2),
                  z2,
                ),
              z1,
            ),
          ),
        ),
      ),
    });

    const intDecEncReflTerm = lamG('z', intTerm, (z) =>
      sumElim(
        natG,
        natG,
        'u',
        (u) =>
          eqG(
            eqG(intTerm, u, u),
            appG(globalRef('Int.decode'), u, u, appG(globalRef('Int.encode'), u, u, refl(intTerm, u))),
            refl(intTerm, u),
          ),
        'n',
        (n) => refl(eqG(intTerm, inl(natG, natG, n), inl(natG, natG, n)), refl(intTerm, inl(natG, natG, n))),
        'm',
        (m) => refl(eqG(intTerm, inr(natG, natG, m), inr(natG, natG, m)), refl(intTerm, inr(natG, natG, m))),
        z,
      ),
    );
    elabTheorem(env, {
      name: 'decode_encode',
      ty: E.core(
        piG('z1', intTerm, (z1) =>
          piG('z2', intTerm, (z2) =>
            piG('p', eqG(intTerm, z1, z2), (p) =>
              eqG(
                eqG(intTerm, z1, z2),
                appG(globalRef('Int.decode'), z1, z2, appG(globalRef('Int.encode'), z1, z2, p)),
                p,
              ),
            ),
          ),
        ),
      ),
      proof: E.core(
        lamG('z1', intTerm, (z1) =>
          lamG('z2', intTerm, (z2) =>
            lamG('p', eqG(intTerm, z1, z2), (p) =>
              eqJ(
                intTerm,
                z1,
                ['y', 'p0'],
                (y, p0) =>
                  eqG(
                    eqG(intTerm, z1, y),
                    appG(globalRef('Int.decode'), z1, y, appG(globalRef('Int.encode'), z1, y, p0)),
                    p0,
                  ),
                appG(intDecEncReflTerm, z1),
                z2,
                p,
              ),
            ),
          ),
        ),
      ),
    });

    // Constructive Hedberg-retract `isSet` from sealed `(encode, decode, decode_encode, code_isProp)`:
    const intIsSetBody = lamG('x', intTerm, (x) =>
      lamG('y', intTerm, (y) =>
        lamG('p', eqG(intTerm, x, y), (p) =>
          lamG('q', eqG(intTerm, x, y), (q) => {
            const codeXY = appG(globalRef('Int.EqCode'), x, y);
            const eqXY = eqG(intTerm, x, y);
            const encP = appG(globalRef('Int.encode'), x, y, p);
            const encQ = appG(globalRef('Int.encode'), x, y, q);
            const decXY = appG(globalRef('Int.decode'), x, y);
            const codeCollapse = appG(globalRef('Int.code_isProp'), x, y, encP, encQ);
            const mid = eqAp(codeXY, eqXY, decXY, encP, encQ, codeCollapse);
            const left = eqSym(eqXY, appG(decXY, encP), p, appG(globalRef('Int.decode_encode'), x, y, p));
            const right = appG(globalRef('Int.decode_encode'), x, y, q);
            return eqTrans(
              eqXY,
              p,
              appG(decXY, encQ),
              q,
              right,
              eqTrans(eqXY, p, appG(decXY, encP), appG(decXY, encQ), mid, left),
            );
          }),
        ),
      ),
    );

    elabTheorem(env, {
      name: 'isSet',
      ty: E.core(isSetGrpdG(intTerm)),
      proof: E.core(intIsSetBody),
    });
  });

  // ==========================================================================
  // 2. General HoTT Transport Lemmas (`coe_pi_family`, `coe_based_path`, `apd_const_eq_ap`)
  // ==========================================================================

  // `apd_const_eq_ap`: at a constant motive `_ => B`, `apd` equals `eqAp` (1-step `eqJ`!)
  const apdConstEqAp = (u: number, A: Term, B: Term, f: Term, x: Term, y: Term, p: Term): Term => {
    const apdAt = (y0: Term, p0: Term): Term =>
      eqJ(
        A,
        x,
        ['y1', 'p1'],
        (y1, p1) =>
          eqG(
            B,
            coeG(u, B, B, eqAp(A, grpdU(u), lamG('_', A, () => B), x, y1, p1), appG(f, x)),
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
  };

  // `coe_pi_family`: transport in `t => P t -> Q t` along `p : x =_A y` (1-step `eqJ`!)
  const coePiFamily = (
    A: Term,
    P: Term,
    Q: Term,
    x: Term,
    y: Term,
    p: Term,
    f: Term,
  ): Term => {
    const fam = lamG('t', A, (t) => arrG(appG(P, t), appG(Q, t)));
    const Px = appG(P, x);
    const Qx = appG(Q, x);
    const lhsAt = (y0: Term, p0: Term): Term =>
      coeG(
        0,
        arrG(Px, Qx),
        arrG(appG(P, y0), appG(Q, y0)),
        eqAp(A, grpdU(0), fam, x, y0, p0),
        f,
      );
    const rhsAt = (y0: Term, p0: Term): Term =>
      lamG('v', appG(P, y0), (v) => {
        const backV = coeG(
          0,
          appG(P, y0),
          Px,
          eqSym(grpdU(0), Px, appG(P, y0), eqAp(A, grpdU(0), P, x, y0, p0)),
          v,
        );
        return coeG(
          0,
          Qx,
          appG(Q, y0),
          eqAp(A, grpdU(0), Q, x, y0, p0),
          appG(f, backV),
        );
      });
    return eqJ(
      A,
      x,
      ['y0', 'p0'],
      (y0, p0) => eqG(arrG(appG(P, y0), appG(Q, y0)), lhsAt(y0, p0), rhsAt(y0, p0)),
      refl(arrG(Px, Qx), f),
      y,
      p,
    );
  };

  // `coe_based_path`: transport in `t => x0 =_A t` along `p : x =_A y` is `eqTrans p q` (1-step `eqJ`!)
  const coeBasedPath = (
    A: Term,
    x0: Term,
    x: Term,
    y: Term,
    p: Term,
    q: Term,
  ): Term => {
    const fam = lamG('t', A, (t) => eqG(A, x0, t));
    return eqJ(
      A,
      x,
      ['y0', 'p0'],
      (y0, p0) =>
        eqG(
          eqG(A, x0, y0),
          coeG(0, eqG(A, x0, x), eqG(A, x0, y0), eqAp(A, grpdU(0), fam, x, y0, p0), q),
          eqTrans(A, x0, x, y0, p0, q),
        ),
      refl(eqG(A, x0, x), q),
      y,
      p,
    );
  };

  // ==========================================================================
  // 3. `Circle` Namespace: `Code`, `encode`, `decode`, & `(base = base) ≃ Int`
  // ==========================================================================

  env.withNamespace('Circle', () => {
    elabDef(env, {
      name: 'base',
      ty: E.circle(),
      body: E.core(circleBase),
    });

    elabDef(env, {
      name: 'loop',
      ty: E.eq(E.ident('Circle.base'), E.ident('Circle.base'), E.circle()),
      body: E.core(circleLoop),
    });

    if (!ordinary) elabTheorem(env, {
      name: 'isGroupoid',
      ty: E.pi(
        [E.exp('x', E.circle()), E.exp('y', E.circle())],
        E.app('IsSetGrpd', E.eq(E.ident('x'), E.ident('y'), E.circle())),
      ),
      proof: E.core(circleIsGroupoid),
    });

    const uaSuccTerm = ordinary ? globalRef('NativeValues.step') : uaG(
      0,
      intTerm,
      intTerm,
      globalRef('Int.succ'),
      globalRef('Int.pred'),
      globalRef('Int.pred_succ'),
      globalRef('Int.succ_pred'),
    );

    const codeBodyTerm = lamG('x', circleG, (x) =>
      circleInd(1, '_', () => grpdU(0), intTerm, uaSuccTerm, x),
    );
    elabDef(env, {
      name: 'Code',
      ty: E.arrow(E.circle(), E.grpd(0)),
      body: E.core(codeBodyTerm),
    });

    // `Circle.Code_loop : eqAp Circle.Code circleLoop = ua(Int.succEquiv)`
    const codeLoopBetaRaw = circleIndLoopBeta(1, '_', () => grpdU(0), intTerm, uaSuccTerm);
    const codeApdEqAp = apdConstEqAp(
      1,
      circleG,
      grpdU(0),
      globalRef('Circle.Code'),
      circleBase,
      circleBase,
      circleLoop,
    );
    const apdCodeVal = eqJ(
      circleG,
      circleBase,
      ['y1', 'p1'],
      (y1, p1) =>
        eqG(
          grpdU(0),
          coeG(1, grpdU(0), grpdU(0), eqAp(circleG, grpdU(1), lamG('_', circleG, () => grpdU(0)), circleBase, y1, p1), intTerm),
          appG(globalRef('Circle.Code'), y1),
        ),
      refl(grpdU(0), intTerm),
      circleBase,
      circleLoop,
    );
    const eqIntIntTy = eqG(grpdU(0), intTerm, intTerm);
    const codeLoopProof = eqTrans(
      eqIntIntTy,
      eqAp(circleG, grpdU(0), globalRef('Circle.Code'), circleBase, circleBase, circleLoop),
      apdCodeVal,
      uaSuccTerm,
      codeLoopBetaRaw,
      eqSym(
        eqIntIntTy,
        apdCodeVal,
        eqAp(circleG, grpdU(0), globalRef('Circle.Code'), circleBase, circleBase, circleLoop),
        codeApdEqAp,
      ),
    );

    elabTheorem(env, {
      name: 'Code_loop',
      ty: E.core(
        eqG(
          eqIntIntTy,
          eqAp(circleG, grpdU(0), globalRef('Circle.Code'), circleBase, circleBase, circleLoop),
          uaSuccTerm,
        ),
      ),
      proof: E.core(codeLoopProof),
    });

    // Forward & backward transport along `ap Circle.Code circleLoop`:
    const apCodeLoop = eqAp(
      circleG,
      grpdU(0),
      globalRef('Circle.Code'),
      circleBase,
      circleBase,
      circleLoop,
    );
    elabTheorem(env, {
      name: 'coe_Code_loop',
      ty: E.core(
        piG('z', intTerm, (z) =>
          eqG(intTerm, coeG(0, intTerm, intTerm, apCodeLoop, z), appG(globalRef('Int.succ'), z)),
        ),
      ),
      proof: E.core(
        lamG('z', intTerm, (z) =>
          eqAp(
            eqIntIntTy,
            intTerm,
            lamG('P', eqIntIntTy, (P) => coeG(0, intTerm, intTerm, P, z)),
            apCodeLoop,
            uaSuccTerm,
            globalRef('Circle.Code_loop'),
          ),
        ),
      ),
    });

    elabTheorem(env, {
      name: 'coe_sym_Code_loop',
      ty: E.core(
        piG('z', intTerm, (z) =>
          eqG(
            intTerm,
            coeG(0, intTerm, intTerm, eqSym(grpdU(0), intTerm, intTerm, apCodeLoop), z),
            appG(globalRef('Int.pred'), z),
          ),
        ),
      ),
      proof: E.core(
        lamG('z', intTerm, (z) =>
          eqAp(
            eqIntIntTy,
            intTerm,
            lamG('P', eqIntIntTy, (P) =>
              coeG(0, intTerm, intTerm, eqSym(grpdU(0), intTerm, intTerm, P), z),
            ),
            apCodeLoop,
            uaSuccTerm,
            globalRef('Circle.Code_loop'),
          ),
        ),
      ),
    });

    // `Circle.encode (x : Circle) (p : circle_base = x) : Circle.Code x`
    elabDef(env, {
      name: 'encode',
      ty: E.core(
        piG('x', circleG, (x) =>
          arrG(eqG(circleG, circleBase, x), appG(globalRef('Circle.Code'), x)),
        ),
      ),
      body: E.core(
        lamG('x', circleG, (x) =>
          lamG('p', eqG(circleG, circleBase, x), (p) =>
            coeG(
              0,
              intTerm,
              appG(globalRef('Circle.Code'), x),
              eqAp(circleG, grpdU(0), globalRef('Circle.Code'), circleBase, x, p),
              globalRef('Int.zero'),
            ),
          ),
        ),
      ),
    });

    elabDef(env, {
      name: 'encodeBase',
      ty: E.core(arrG(circleLoopSpaceG, intTerm)),
      body: E.core(
        lamG('p', circleLoopSpaceG, (p) => appG(globalRef('Circle.encode'), circleBase, p)),
      ),
    });

    // Because `ap` and `coe` commute judgmentally with path concatenation & symmetry in `VPathSpine`,
    // BOTH `encodeBase_trans_loop` and `encodeBase_trans_inv_loop` are 1-line applications!
    elabTheorem(env, {
      name: 'encodeBase_trans_loop',
      ty: E.core(
        piG('p', circleLoopSpaceG, (p) =>
          eqG(
            intTerm,
            appG(
              globalRef('Circle.encodeBase'),
              eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, p),
            ),
            appG(globalRef('Int.succ'), appG(globalRef('Circle.encodeBase'), p)),
          ),
        ),
      ),
      proof: E.core(
        lamG('p', circleLoopSpaceG, (p) =>
          appG(globalRef('Circle.coe_Code_loop'), appG(globalRef('Circle.encodeBase'), p)),
        ),
      ),
    });

    const invLoop = eqSym(circleG, circleBase, circleBase, circleLoop);

    elabTheorem(env, {
      name: 'encodeBase_trans_inv_loop',
      ty: E.core(
        piG('p', circleLoopSpaceG, (p) =>
          eqG(
            intTerm,
            appG(
              globalRef('Circle.encodeBase'),
              eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, p),
            ),
            appG(globalRef('Int.pred'), appG(globalRef('Circle.encodeBase'), p)),
          ),
        ),
      ),
      proof: E.core(
        lamG('p', circleLoopSpaceG, (p) =>
          appG(globalRef('Circle.coe_sym_Code_loop'), appG(globalRef('Circle.encodeBase'), p)),
        ),
      ),
    });

    // `loopPowNat` (`+n`) and `invLoopPowNat` (`-(n+1)`)
    elabDef(env, {
      name: 'loopPowNat',
      ty: E.core(arrG(natG, circleLoopSpaceG)),
      body: E.core(
        lamG('n', natG, (n) =>
          natElim(
            '_',
            () => circleLoopSpaceG,
            refl(circleG, circleBase),
            ['_k', 'ih'],
            (_k, ih) => eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, ih),
            n,
          ),
        ),
      ),
    });

    elabDef(env, {
      name: 'invLoopPowNat',
      ty: E.core(arrG(natG, circleLoopSpaceG)),
      body: E.core(
        lamG('n', natG, (n) =>
          natElim(
            '_',
            () => circleLoopSpaceG,
            invLoop,
            ['_k', 'ih'],
            (_k, ih) => eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, ih),
            n,
          ),
        ),
      ),
    });

    elabDef(env, {
      name: 'decodeBase',
      ty: E.core(arrG(intTerm, circleLoopSpaceG)),
      body: E.core(
        lamG('z', intTerm, (z) =>
          sumElim(
            natG,
            natG,
            '_',
            () => circleLoopSpaceG,
            'n',
            (n) => appG(globalRef('Circle.loopPowNat'), n),
            'm',
            (m) => appG(globalRef('Circle.invLoopPowNat'), m),
            z,
          ),
        ),
      ),
    });

    // Key loop-step identity for `decode`:
    //   `eqTrans circleLoop (decodeBase (Int.pred z)) = decodeBase z`
    const loopInvRightCancel = pathRightInvCancel(circleG, circleBase, circleBase, circleLoop);
    const decodeBasePredProof = lamG('z', intTerm, (z) =>
      sumElim(
        natG,
        natG,
        'u',
        (u) =>
          eqG(
            circleLoopSpaceG,
            eqTrans(
              circleG,
              circleBase,
              circleBase,
              circleBase,
              circleLoop,
              appG(globalRef('Circle.decodeBase'), appG(globalRef('Int.pred'), u)),
            ),
            appG(globalRef('Circle.decodeBase'), u),
          ),
        'n',
        (n) =>
          natElim(
            'n0',
            (n0) =>
              eqG(
                circleLoopSpaceG,
                eqTrans(
                  circleG,
                  circleBase,
                  circleBase,
                  circleBase,
                  circleLoop,
                  appG(
                    globalRef('Circle.decodeBase'),
                    appG(globalRef('Int.pred'), inl(natG, natG, n0)),
                  ),
                ),
                appG(globalRef('Circle.decodeBase'), inl(natG, natG, n0)),
              ),
            // n = 0: `eqTrans circleLoop (eqSym circleLoop) = refl`
            loopInvRightCancel,
            ['k', '_ih'],
            // n = succ k: `eqTrans circleLoop (loopPowNat k) ≡ loopPowNat (succ k)` by `refl`!
            (k) => refl(circleLoopSpaceG, appG(globalRef('Circle.loopPowNat'), succ(k))),
            n,
          ),
        'm',
        // z = inr m: `eqTrans circleLoop (eqTrans invLoop (invLoopPowNat m))`
        //   `≡ eqTrans (eqTrans circleLoop invLoop) (invLoopPowNat m)` by VPathSpine associativity!
        (m) => {
          const tail = appG(globalRef('Circle.invLoopPowNat'), m);
          return eqAp(
            circleLoopSpaceG,
            circleLoopSpaceG,
            lamG('r', circleLoopSpaceG, (r) =>
              eqTrans(circleG, circleBase, circleBase, circleBase, r, tail),
            ),
            eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, invLoop),
            refl(circleG, circleBase),
            loopInvRightCancel,
          );
        },
        z,
      ),
    );

    elabTheorem(env, {
      name: 'decodeBase_pred',
      ty: E.core(
        piG('z', intTerm, (z) =>
          eqG(
            circleLoopSpaceG,
            eqTrans(
              circleG,
              circleBase,
              circleBase,
              circleBase,
              circleLoop,
              appG(globalRef('Circle.decodeBase'), appG(globalRef('Int.pred'), z)),
            ),
            appG(globalRef('Circle.decodeBase'), z),
          ),
        ),
      ),
      proof: E.core(decodeBasePredProof),
    });

    // Extend `decodeBase` to all `x : Circle` via `circleInd` + `coePiFamily` + `piFunext`:
    const basedPathFam = lamG('x', circleG, (x) => eqG(circleG, circleBase, x));
    const decodeMotiveFn = (x: Term): Term => arrG(appG(globalRef('Circle.Code'), x), eqG(circleG, circleBase, x));
    const decodeMotiveLam = lamG('x', circleG, decodeMotiveFn);
    const decodeFnTyAtBase = arrG(intTerm, circleLoopSpaceG);

    const transportedDecodeTerm = coeG(
      0,
      decodeFnTyAtBase,
      decodeFnTyAtBase,
      eqAp(circleG, grpdU(0), decodeMotiveLam, circleBase, circleBase, circleLoop),
      globalRef('Circle.decodeBase'),
    );
    const explicitTransportedFn = lamG('z', intTerm, (z) => {
      const backZ = coeG(
        0,
        intTerm,
        intTerm,
        eqSym(grpdU(0), intTerm, intTerm, apCodeLoop),
        z,
      );
      return coeG(
        0,
        circleLoopSpaceG,
        circleLoopSpaceG,
        eqAp(circleG, grpdU(0), basedPathFam, circleBase, circleBase, circleLoop),
        appG(globalRef('Circle.decodeBase'), backZ),
      );
    });

    // Pointwise proof for each `z : Int`: `explicitTransportedFn z = decodeBase z`
    const pointwiseDecodeLoop = lamG('z', intTerm, (z) => {
      const backZ = coeG(
        0,
        intTerm,
        intTerm,
        eqSym(grpdU(0), intTerm, intTerm, apCodeLoop),
        z,
      );
      const predZ = appG(globalRef('Int.pred'), z);
      const decBackZ = appG(globalRef('Circle.decodeBase'), backZ);
      const decPredZ = appG(globalRef('Circle.decodeBase'), predZ);

      // Step 1: `coe (ap (base = -) loop) (decodeBase backZ) = eqTrans loop (decodeBase backZ)`
      const step1 = coeBasedPath(circleG, circleBase, circleBase, circleBase, circleLoop, decBackZ);
      // Step 2: `eqTrans loop (decodeBase backZ) = eqTrans loop (decodeBase (pred z))`
      const step2 = eqAp(
        intTerm,
        circleLoopSpaceG,
        lamG('w', intTerm, (w) =>
          eqTrans(
            circleG,
            circleBase,
            circleBase,
            circleBase,
            circleLoop,
            appG(globalRef('Circle.decodeBase'), w),
          ),
        ),
        backZ,
        predZ,
        appG(globalRef('Circle.coe_sym_Code_loop'), z),
      );
      // Step 3: `eqTrans loop (decodeBase (pred z)) = decodeBase z`
      const step3 = appG(globalRef('Circle.decodeBase_pred'), z);

      const mid1 = eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, decBackZ);
      const mid2 = eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, decPredZ);
      return eqTrans(
        circleLoopSpaceG,
        appG(explicitTransportedFn, z),
        mid2,
        appG(globalRef('Circle.decodeBase'), z),
        step3,
        eqTrans(circleLoopSpaceG, appG(explicitTransportedFn, z), mid1, mid2, step2, step1),
      );
    });

    const decodeLoopCoherence = eqTrans(
      decodeFnTyAtBase,
      transportedDecodeTerm,
      explicitTransportedFn,
      globalRef('Circle.decodeBase'),
      piFunext('z', intTerm, () => circleLoopSpaceG, explicitTransportedFn, globalRef('Circle.decodeBase'), pointwiseDecodeLoop),
      coePiFamily(
        circleG,
        globalRef('Circle.Code'),
        basedPathFam,
        circleBase,
        circleBase,
        circleLoop,
        globalRef('Circle.decodeBase'),
      ),
    );

    elabTheorem(env, {
      name: 'decode_loop_coherence',
      ty: E.core(
        eqG(decodeFnTyAtBase, transportedDecodeTerm, globalRef('Circle.decodeBase')),
      ),
      proof: E.core(decodeLoopCoherence),
    });

    elabDef(env, {
      name: 'decode',
      ty: E.core(
        piG('x', circleG, (x) =>
          arrG(appG(globalRef('Circle.Code'), x), eqG(circleG, circleBase, x)),
        ),
      ),
      body: E.core(
        lamG('x', circleG, (x) =>
          circleInd(
            0,
            't',
            decodeMotiveFn,
            globalRef('Circle.decodeBase'),
            globalRef('Circle.decode_loop_coherence'),
            x,
          ),
        ),
      ),
    });

    // `decode_encode`: 1-step `eqJ` (`refl` at `(circle_base, refl)`)!
    elabTheorem(env, {
      name: 'decode_encode',
      ty: E.core(
        piG('x', circleG, (x) =>
          piG('p', eqG(circleG, circleBase, x), (p) =>
            eqG(
              eqG(circleG, circleBase, x),
              appG(globalRef('Circle.decode'), x, appG(globalRef('Circle.encode'), x, p)),
              p,
            ),
          ),
        ),
      ),
      proof: E.core(
        lamG('x', circleG, (x) =>
          lamG('p', eqG(circleG, circleBase, x), (p) =>
            eqJ(
              circleG,
              circleBase,
              ['y0', 'p0'],
              (y0, p0) =>
                eqG(
                  eqG(circleG, circleBase, y0),
                  appG(globalRef('Circle.decode'), y0, appG(globalRef('Circle.encode'), y0, p0)),
                  p0,
                ),
              refl(circleLoopSpaceG, refl(circleG, circleBase)),
              x,
              p,
            ),
          ),
        ),
      ),
    });

    elabTheorem(env, {
      name: 'decodeBase_encodeBase',
      ty: E.core(
        piG('p', circleLoopSpaceG, (p) =>
          eqG(
            circleLoopSpaceG,
            appG(globalRef('Circle.decodeBase'), appG(globalRef('Circle.encodeBase'), p)),
            p,
          ),
        ),
      ),
      proof: E.core(
        lamG('p', circleLoopSpaceG, (p) => appG(globalRef('Circle.decode_encode'), circleBase, p)),
      ),
    });

    // `encodeBase_loopPowNat` & `encodeBase_invLoopPowNat` -> `encodeBase_decodeBase`:
    const encPowNatProof = lamG('n', natG, (n) =>
      natElim(
        'k0',
        (k0) =>
          eqG(
            intTerm,
            appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.loopPowNat'), k0)),
            inl(natG, natG, k0),
          ),
        refl(intTerm, inl(natG, natG, zero)),
        ['k', 'ih'],
        (k, ih) => {
          const powK = appG(globalRef('Circle.loopPowNat'), k);
          const step = appG(globalRef('Circle.encodeBase_trans_loop'), powK);
          const congIh = eqAp(
            intTerm,
            intTerm,
            globalRef('Int.succ'),
            appG(globalRef('Circle.encodeBase'), powK),
            inl(natG, natG, k),
            ih,
          );
          return eqTrans(
            intTerm,
            appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.loopPowNat'), succ(k))),
            appG(globalRef('Int.succ'), appG(globalRef('Circle.encodeBase'), powK)),
            inl(natG, natG, succ(k)),
            congIh,
            step,
          );
        },
        n,
      ),
    );

    const encInvPowNatProof = lamG('m', natG, (m) =>
      natElim(
        'k0',
        (k0) =>
          eqG(
            intTerm,
            appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.invLoopPowNat'), k0)),
            inr(natG, natG, k0),
          ),
        // m = 0: `invLoop ≡ eqTrans invLoop refl`, so `encodeBase_trans_inv_loop refl` applies directly!
        appG(globalRef('Circle.encodeBase_trans_inv_loop'), refl(circleG, circleBase)),
        ['k', 'ih'],
        (k, ih) => {
          const powK = appG(globalRef('Circle.invLoopPowNat'), k);
          const step = appG(globalRef('Circle.encodeBase_trans_inv_loop'), powK);
          const congIh = eqAp(
            intTerm,
            intTerm,
            globalRef('Int.pred'),
            appG(globalRef('Circle.encodeBase'), powK),
            inr(natG, natG, k),
            ih,
          );
          return eqTrans(
            intTerm,
            appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.invLoopPowNat'), succ(k))),
            appG(globalRef('Int.pred'), appG(globalRef('Circle.encodeBase'), powK)),
            inr(natG, natG, succ(k)),
            congIh,
            step,
          );
        },
        m,
      ),
    );

    elabTheorem(env, {
      name: 'encodeBase_loopPowNat',
      ty: E.core(
        piG('n', natG, (n) =>
          eqG(
            intTerm,
            appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.loopPowNat'), n)),
            inl(natG, natG, n),
          ),
        ),
      ),
      proof: E.core(encPowNatProof),
    });

    elabTheorem(env, {
      name: 'encodeBase_invLoopPowNat',
      ty: E.core(
        piG('m', natG, (m) =>
          eqG(
            intTerm,
            appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.invLoopPowNat'), m)),
            inr(natG, natG, m),
          ),
        ),
      ),
      proof: E.core(encInvPowNatProof),
    });

    elabTheorem(env, {
      name: 'encodeBase_decodeBase',
      ty: E.core(
        piG('z', intTerm, (z) =>
          eqG(
            intTerm,
            appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.decodeBase'), z)),
            z,
          ),
        ),
      ),
      proof: E.core(
        lamG('z', intTerm, (z) =>
          sumElim(
            natG,
            natG,
            'u',
            (u) =>
              eqG(
                intTerm,
                appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.decodeBase'), u)),
                u,
              ),
            'n',
            (n) => appG(globalRef('Circle.encodeBase_loopPowNat'), n),
            'm',
            (m) => appG(encInvPowNatProof, m),
            z,
          ),
        ),
      ),
    });

    // Main HoTT Pillar 2 Theorem: `(Circle.base = Circle.base) ≃ Int`!
    const loopEquivIntTerm = mkInverseData(
      circleLoopSpaceG,
      intTerm,
      globalRef('Circle.encodeBase'),
      globalRef('Circle.decodeBase'),
      globalRef('Circle.decodeBase_encodeBase'),
      globalRef('Circle.encodeBase_decodeBase'),
    );

    elabDef(env, {
      name: 'loopSpaceEquivInt',
      ty: E.core(inverseDataG(circleLoopSpaceG, intTerm)),
      body: E.core(loopEquivIntTerm),
    });

    // Categorical Path-groupoid view: `Obj(Hom(Path(Circle), base, base)) ≃ Int`
    if (!ordinary) elabDef(env, {
      name: 'homPathEquivInt',
      ty: E.core(inverseDataG(objGrpd(homCat(pathCircleCat, circleBase, circleBase)), intTerm)),
      body: E.ident('Circle.loopSpaceEquivInt'),
    });

    // Independent proof of `IsSetGrpd (Circle.base = Circle.base)` transferred from `Int.isSet`
    elabTheorem(env, {
      name: 'loopSpace_isSet_fromEquiv',
      ty: E.core(isSetGrpdG(circleLoopSpaceG)),
      proof: E.core(
        isSetFromInverseData(
          circleLoopSpaceG,
          intTerm,
          globalRef('Circle.loopSpaceEquivInt'),
          globalRef('Int.isSet'),
        ),
      ),
    });

    // ========================================================================
    // 4. Soundness Negative Theorems (`NC-8b`) & Invertibility Contrast
    // ========================================================================

    // Helper: `inl 1 = inl 0 : Int -> Empty`
    const inlOneNeInlZero = lamG(
      'hInt',
      eqG(intTerm, inl(natG, natG, succ(zero)), inl(natG, natG, zero)),
      (hInt) => {
        const projNat = lamG('z', intTerm, (z) =>
          sumElim(natG, natG, '_', () => natG, 'n', (n) => n, '_m', () => zero, z),
        );
        const oneEqZero = eqAp(
          intTerm,
          natG,
          projNat,
          inl(natG, natG, succ(zero)),
          inl(natG, natG, zero),
          hInt,
        );
        return appG(
          natZeroNeqSuccProof,
          zero,
          eqSym(natG, succ(zero), zero, oneEqZero),
        );
      },
    );

    // `Circle.loop_ne_refl : Not (Circle.loop = refl)`
    elabTheorem(env, {
      name: 'loop_ne_refl',
      ty: E.app('Not', E.eq(E.ident('Circle.loop'), E.rfl(), E.eq(E.ident('Circle.base'), E.ident('Circle.base'), E.circle()))),
      proof: E.core(
        lamG('hLoop', eqG(circleLoopSpaceG, circleLoop, refl(circleG, circleBase)), (hLoop) => {
          // `encodeBase circleLoop = inl 1` (`encodeBase_loopPowNat 1`)
          const encLoopEqOne = appG(globalRef('Circle.encodeBase_loopPowNat'), succ(zero));
          // `encodeBase circleLoop = encodeBase refl (≡ inl 0)`
          const encLoopEqZero = eqAp(
            circleLoopSpaceG,
            intTerm,
            globalRef('Circle.encodeBase'),
            circleLoop,
            refl(circleG, circleBase),
            hLoop,
          );
          const oneEqZeroInt = eqTrans(
            intTerm,
            inl(natG, natG, succ(zero)),
            appG(globalRef('Circle.encodeBase'), circleLoop),
            inl(natG, natG, zero),
            encLoopEqZero,
            eqSym(
              intTerm,
              appG(globalRef('Circle.encodeBase'), circleLoop),
              inl(natG, natG, succ(zero)),
              encLoopEqOne,
            ),
          );
          return appG(inlOneNeInlZero, oneEqZeroInt);
        }),
      ),
    });

    // `Circle.not_isSet : Not (IsSetGrpd Circle)` (`NC-8b` — refutes UIP / Axiom K in `Grpd(0)`!)
    elabTheorem(env, {
      name: 'not_isSet',
      ty: E.app('Not', E.app('IsSetGrpd', E.circle())),
      proof: E.core(
        lamG('hSet', isSetGrpdG(circleG), (hSet) =>
          appG(
            globalRef('Circle.loop_ne_refl'),
            appG(hSet, circleBase, circleBase, circleLoop, refl(circleG, circleBase)),
          ),
        ),
      ),
    });

    if (ordinary) return;

    // Contrast with `WalkingEnd`: `Circle.loop` IS a categorical isomorphism in `Path(Circle)`!
    const leftInvLawTy = eqG(
      circleLoopSpaceG,
      eqTrans(circleG, circleBase, circleBase, circleBase, invLoop, circleLoop),
      refl(circleG, circleBase),
    );
    const rightInvLawTy = eqG(
      circleLoopSpaceG,
      eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, invLoop),
      refl(circleG, circleBase),
    );
    elabTheorem(env, {
      name: 'loop_isIso',
      ty: E.core(isIsoCellG(pathCircleCat, circleBase, circleBase, circleLoop)),
      proof: E.core(
        {
          tag: 'pair-grpd',
          sym: { id: 990_001, name: 'g' },
          fstTy: circleLoopSpaceG,
          sndTy: {
            tag: 'sigma-grpd',
            sym: { id: 990_002, name: '_' },
            fst: eqG(
              circleLoopSpaceG,
              eqTrans(circleG, circleBase, circleBase, circleBase, { tag: 'var', sym: { id: 990_001, name: 'g' } }, circleLoop),
              refl(circleG, circleBase),
            ),
            snd: eqG(
              circleLoopSpaceG,
              eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, { tag: 'var', sym: { id: 990_001, name: 'g' } }),
              refl(circleG, circleBase),
            ),
          },
          fst: invLoop,
          snd: pairNonDepG(
            leftInvLawTy,
            rightInvLawTy,
            pathLeftInvCancel(circleG, circleBase, circleBase, circleLoop),
            loopInvRightCancel,
          ),
        },
      ),
    });
  });

  if (ordinary) return env;

  // ==========================================================================
  // 5. Three-Pillar Bridge: `WalkingEnd -> Path(Circle)` Group Completion & Monodromy
  // ==========================================================================

  env.withNamespace('WalkingEnd', () => {
    // Canonical group-completion functor `WalkingEnd -> Path(Circle)` (`base ↦ base`, `loop ↦ loop`)
    const toCircleFunTerm = walkingRec(0, pathCircleCat, circleBase, circleLoop);

    elabDef(env, {
      name: 'toCircleFun',
      ty: E.core(objGrpd({ tag: 'functor-cat', mode: 'cart', dom: walkingEndCat, cod: pathCircleCat })),
      body: E.core(toCircleFunTerm),
    });

    elabDef(env, {
      name: 'toCircleHom',
      ty: E.core(arrG(homBaseBaseG, circleLoopSpaceG)),
      body: E.core(
        lamG('p', homBaseBaseG, (p) =>
          fappCell(walkingEndCat, pathCircleCat, globalRef('WalkingEnd.toCircleFun'), walkingBase, walkingBase, p),
        ),
      ),
    });

    // Judgmental generator action: `toCircleHom walkingLoop ≡ Circle.loop` by `refl`!
    elabTheorem(env, {
      name: 'toCircleHom_loop',
      ty: E.core(
        eqG(circleLoopSpaceG, appG(globalRef('WalkingEnd.toCircleHom'), walkingLoop), circleLoop),
      ),
      proof: E.core(refl(circleLoopSpaceG, circleLoop)),
    });

    // `toCircleHom (walkingPower n) = Circle.loopPowNat n`
    const toCirclePowerProof = lamG('n', natG, (n) =>
      natElim(
        'k0',
        (k0) =>
          eqG(
            circleLoopSpaceG,
            appG(globalRef('WalkingEnd.toCircleHom'), appG(walkingPower, k0)),
            appG(globalRef('Circle.loopPowNat'), k0),
          ),
        refl(circleLoopSpaceG, refl(circleG, circleBase)),
        ['k', 'ih'],
        // Because `walkingRec` distributes outward over Došen spines judgmentally,
        // `toCircleHom (walkingLoop ∘ walkingPower k)` is JUDGMENTALLY `eqTrans circleLoop (toCircleHom (walkingPower k))`!
        (k, ih) =>
          eqAp(
            circleLoopSpaceG,
            circleLoopSpaceG,
            lamG('q', circleLoopSpaceG, (q) =>
              eqTrans(circleG, circleBase, circleBase, circleBase, circleLoop, q),
            ),
            appG(globalRef('WalkingEnd.toCircleHom'), appG(walkingPower, k)),
            appG(globalRef('Circle.loopPowNat'), k),
            ih,
          ),
        n,
      ),
    );

    elabTheorem(env, {
      name: 'toCircleHom_power',
      ty: E.core(
        piG('n', natG, (n) =>
          eqG(
            circleLoopSpaceG,
            appG(globalRef('WalkingEnd.toCircleHom'), appG(walkingPower, n)),
            appG(globalRef('Circle.loopPowNat'), n),
          ),
        ),
      ),
      proof: E.core(toCirclePowerProof),
    });

    elabTheorem(env, {
      name: 'power_encode_roundtrip',
      ty: E.core(
        piG('p', homBaseBaseG, (p) =>
          eqG(homBaseBaseG, appG(walkingPower, appG(walkingEncodeBase, p)), p),
        ),
      ),
      proof: E.core(walkingPowerEncodeRoundtripProof),
    });

    // Commuting Group-Completion Encoding Square:
    //   `Circle.encodeBase (WalkingEnd.toCircleHom p) = Int.ofNat (walkingEncodeBase p)`
    const encodeBaseToCircleProof = lamG('p', homBaseBaseG, (p) => {
      const n = appG(walkingEncodeBase, p);
      const powN = appG(walkingPower, n);
      // 1. `p = walkingPower n` (via `eqSym (WalkingEnd.power_encode_roundtrip p)`)
      const pEqPow = eqSym(homBaseBaseG, powN, p, appG(globalRef('WalkingEnd.power_encode_roundtrip'), p));
      const step1 = eqAp(
        homBaseBaseG,
        intTerm,
        lamG('q', homBaseBaseG, (q) =>
          appG(globalRef('Circle.encodeBase'), appG(globalRef('WalkingEnd.toCircleHom'), q)),
        ),
        p,
        powN,
        pEqPow,
      );
      // 2. `encodeBase (toCircleHom (walkingPower n)) = encodeBase (loopPowNat n)`
      const step2 = eqAp(
        circleLoopSpaceG,
        intTerm,
        globalRef('Circle.encodeBase'),
        appG(globalRef('WalkingEnd.toCircleHom'), powN),
        appG(globalRef('Circle.loopPowNat'), n),
        appG(globalRef('WalkingEnd.toCircleHom_power'), n),
      );
      // 3. `encodeBase (loopPowNat n) = Int.ofNat n`
      const step3 = appG(globalRef('Circle.encodeBase_loopPowNat'), n);

      const lhs = appG(globalRef('Circle.encodeBase'), appG(globalRef('WalkingEnd.toCircleHom'), p));
      const m1 = appG(globalRef('Circle.encodeBase'), appG(globalRef('WalkingEnd.toCircleHom'), powN));
      const m2 = appG(globalRef('Circle.encodeBase'), appG(globalRef('Circle.loopPowNat'), n));
      const rhs = appG(globalRef('Int.ofNat'), n);
      return eqTrans(
        intTerm,
        lhs,
        m2,
        rhs,
        step3,
        eqTrans(intTerm, lhs, m1, m2, step2, step1),
      );
    });

    elabTheorem(env, {
      name: 'encode_toCircle_eq_ofNat',
      ty: E.core(
        piG('p', homBaseBaseG, (p) =>
          eqG(
            intTerm,
            appG(globalRef('Circle.encodeBase'), appG(globalRef('WalkingEnd.toCircleHom'), p)),
            appG(globalRef('Int.ofNat'), appG(walkingEncodeBase, p)),
          ),
        ),
      ),
      proof: E.core(encodeBaseToCircleProof),
    });

    // Monodromy restriction `(Circle -> G) -> Functor(WalkingEnd, Path(G))`
    elabDef(env, {
      name: 'restrictCircleMap',
      ty: E.core(
        piG('G', grpdU(0), (G) =>
          arrG(
            arrG(circleG, G),
            objGrpd({ tag: 'functor-cat', mode: 'cart', dom: walkingEndCat, cod: pathCat(G) }),
          ),
        ),
      ),
      body: E.core(
        lamG('G', grpdU(0), (G) =>
          lamG('h', arrG(circleG, G), (h) =>
            compFun(
              walkingEndCat,
              pathCircleCat,
              pathCat(G),
              pathMapFun(circleG, G, h),
              globalRef('WalkingEnd.toCircleFun'),
            ),
          ),
        ),
      ),
    });

    // Judgmental monodromy beta on both base and loop (`refl`!):
    elabTheorem(env, {
      name: 'restrictCircleMap_base',
      ty: E.core(
        piG('G', grpdU(0), (G) =>
          piG('h', arrG(circleG, G), (h) =>
            eqG(
              G,
              fapp0(
                walkingEndCat,
                pathCat(G),
                appG(globalRef('WalkingEnd.restrictCircleMap'), G, h),
                walkingBase,
              ),
              appG(h, circleBase),
            ),
          ),
        ),
      ),
      proof: E.core(
        lamG('G', grpdU(0), (G) =>
          lamG('h', arrG(circleG, G), (h) => refl(G, appG(h, circleBase))),
        ),
      ),
    });

    elabTheorem(env, {
      name: 'restrictCircleMap_loop',
      ty: E.core(
        piG('G', grpdU(0), (G) =>
          piG('h', arrG(circleG, G), (h) =>
            eqG(
              eqG(G, appG(h, circleBase), appG(h, circleBase)),
              fappCell(
                walkingEndCat,
                pathCat(G),
                appG(globalRef('WalkingEnd.restrictCircleMap'), G, h),
                walkingBase,
                walkingBase,
                walkingLoop,
              ),
              eqAp(circleG, G, h, circleBase, circleBase, circleLoop),
            ),
          ),
        ),
      ),
      proof: E.core(
        lamG('G', grpdU(0), (G) =>
          lamG('h', arrG(circleG, G), (h) =>
            refl(
              eqG(G, appG(h, circleBase), appG(h, circleBase)),
              eqAp(circleG, G, h, circleBase, circleBase, circleLoop),
            ),
          ),
        ),
      ),
    });

    void tt;
    void unitG;
  });

  return env;
}
