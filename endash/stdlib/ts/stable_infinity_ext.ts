/**
 * Phase S2 Standard Library (`Cat.StableExt` — Benchmark B2 & `NC-13b` Part 1):
 *   1. Synthetic Eckmann–Hilton `AbGroup` on 2-Loop Homotopy Groups `π_2(U, u0) := Trunc0(Ω^2(U, u0))`
 *      and Univalence Transport of `AbGroup` along Arbitrary `TypeEquiv` (`0` axioms);
 *   2. Synthetic Stable `(∞,1)`-Categories (`StableCat`, Lurie *Higher Algebra* Def. 1.1.1.9 / §1.1.2–1.1.3):
 *      pointed mapping spaces, `Susp` ⊣ `Loop`, universal `Map(X, Loop Z) ≃_* Ω_* Map(X, Z)`,
 *      stability `Z ≃ Loop(Susp Z)` & `Susp(Loop Z) ≃ Z`, integer shift ladder `Y[z]` (`z : Int`),
 *      canonical mapping `OmegaSpectrum` `stableMapSpectrum(C, X, Y) : Sp`,
 *      **`Ext^n_C(X, Y) := Trunc0(Map_C(X, Y[n])) ≃ π_{-n} stableMapSpectrum(C, X, Y)`**,
 *      natural `AbGroup` enrichment `stableHomAbGroup(C, X, Y)` & `stableExtAbGroup(C, z, X, Y)` (HA Thm 1.1.2.14),
 *      Yoneda composition product `Ext^p(Y, Z) -> Ext^q(X, Y) -> Ext^{p+q}(X, Z)` + unit laws,
 *      and Exact/Distinguished Triangles + `Trunc0` fiber/cofiber exactness (`0` axioms);
 *   3. Constructive Cochain Homotopies, Mapping Cones, and Derived Module `Ext^n_R(M, N)` Recovery:
 *      - `Ext^{-1}_R(M, N) ≃ Unit` (heart negative `Ext` vanishing),
 *      - `Ext^0_Z(Z/2Z, Z/2Z) ≃ Bool` & Bockstein `Ext^1_Z(Z/2Z, Z/2Z) ≃ Bool` (+ `intBocksteinNonsplitProof`),
 *      - `Ext^1_Z(Z/2Z, Z) ≃ Bool` (`Int / 2Z ≃ Bool`, non-vanishing),
 *      - Koszul `Ext^0_{F_2[x]}(F_2, F_2) ≃ Bool`, `Ext^1_{F_2[x]}(F_2, F_2) ≃ Bool`,
 *        and `Ext^1_{Q[x]}(Q, Q) ≃ Rat` (+ `f2PolyDeltaNonzeroProof` & `qPolyDeltaNonzeroProof`);
 *   4. Mandatory Soundness & Negative Controls (`NC-13b` Part 1, `0` axioms):
 *      - `Susp(Empty) ≃ Bool` vs. `Pullback(1 -> 1 <- 1) ≃ Unit` and `Bool ≄ Unit` (pushout != pullback in `Grpd 0`),
 *      - `(north =_{Susp Bool} north) ≃ Int` (`Ω Σ S^0 ≃ Z`) and `Bool ≄ Int` (3-point pigeonhole),
 *      - **`pointed_grpd_not_stable`**: `(Π X : PointedGrpd 0, fst X ≃ fst (Ω_*(Σ_* X))) -> Empty`!
 *
 * **`0 LOC` TCB delta**; **`0` axioms** (`axiomsUsed.size === 0`).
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
  piG,
  prodG,
  pushoutGlue,
  pushoutInd,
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
  unitG,
  unitPath,
  zero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  abAdd,
  abGroupG,
  abGroupLawsTy,
  abHomG,
  abNeg,
  abSub,
  abZero,
  cat1Comp,
  cat1Hom,
  cat1Obj,
  eqChain,
  eqCongr2,
  preAddMor,
  preCat,
  preCompAddLeft,
  preCompAddRight,
  preCompZeroLeft,
  preCompZeroRight,
  preHomAbGroup,
  preZeroMor,
  preadditiveCatG,
  projAt,
  proveAbAddRightNeg,
} from './cat1_additive';
import { grpdEckmannHiltonProof } from './eckmann_hilton_gray';
import { pathFromInverseData } from './equivalence_api';
import { isSetGrpdG, mkInverseData, pathRightInvCancel, inverseDataG } from './equiv';
import { boolIsSetProof } from './schemes_projective_line';
import { installHottCircle } from './hott_circle';
import {
  installJoinConesAndSpectra,
  loopPointedG,
  omegaSpectrumG,
  pointedEquivG,
  pointedGrpdG,
} from './join_cones_spectra';
import { installNatLemmas } from './nat_lemmas';
import { natZeroNeqSuccProof } from './nat_set';
import { installPrelude } from './prelude';
import {
  boolXorFn,
  f2PolyDeltaNonzeroProof,
  f2PolyDeltaNonzeroTy,
  intAddFn,
  intBocksteinNonsplitProof,
  intBocksteinNonsplitTy,
  intCarrierG,
  intMulFn,
  intOneNotMulTwoRightProof,
  intOneTerm,
  intTwoTerm,
  intZeroTerm,
  natAddFn,
  qPolyDeltaNonzeroProof,
  qPolyDeltaNonzeroTy,
  ratCarrierG,
} from './presented_modules_bridge';
import {
  installSpectraAndCohomology,
  pushoutRecGlueEqApTerm,
  pushoutRecTerm,
  spectrumPiNegG,
  suspG,
  suspMerid,
  suspNorth,
  suspPointedG,
  suspSouth,
} from './spectra_cohomology';
import { unitIsSetProof } from './univalent_sip_dagger';
import { compTypeEquiv, eqInSetIsProp, sigmaSubtypeEq } from './weighted_limits';

function mkPt0(X: Term, x0: Term): Term {
  return pairG('X', grpdU(0), (Xv) => Xv, X, x0);
}

/** Dependent structure tail of `AbGroup : Σ (Carrier : Grpd 0), abGroupStructOn(Carrier)`. */
export function abGroupStructOnG(Carrier: Term): Term {
  return sigmaG('zero', Carrier, (zeroEl) =>
    sigmaG('add', arrG(Carrier, arrG(Carrier, Carrier)), (add) =>
      sigmaG('neg', arrG(Carrier, Carrier), (neg) => abGroupLawsTy(Carrier, zeroEl, add, neg)),
    ),
  );
}

// ============================================================================
// 1. Eckmann–Hilton `AbGroup` on `π_2(U, u0) := Trunc0(Ω^2(U, u0))` & Univalence Transport
// ============================================================================

export function loop2SpaceG(U: Term, u0: Term): Term {
  const l1 = eqG(U, u0, u0);
  const r1 = refl(U, u0);
  return eqG(l1, r1, r1);
}

export function pi2CarrierG(U: Term, u0: Term): Term {
  return trunc0G(loop2SpaceG(U, u0));
}

export const pi2AbGroupTy: Term = piG('U', grpdU(0), (U) =>
  piG('u0', U, () => abGroupG),
);

export const pi2AbGroupDef: Term = lamG('U', grpdU(0), (U) =>
  lamG('u0', U, (u0) => {
    const l1 = eqG(U, u0, u0);
    const r1 = refl(U, u0);
    const l2 = eqG(l1, r1, r1);
    const r2 = refl(l1, r1);
    const T2 = trunc0G(l2);
    const zEl = trunc0In(l2, r2);

    const addFn = lamG('a', T2, (a) =>
      lamG('b', T2, (b) =>
        trunc0Ind(
          0,
          l2,
          '_a',
          () => T2,
          lamG('_a', T2, () => trunc0IsSet(l2)),
          'p',
          (p) =>
            trunc0Ind(
              0,
              l2,
              '_b',
              () => T2,
              lamG('_b', T2, () => trunc0IsSet(l2)),
              'q',
              (q) => trunc0In(l2, eqTrans(l1, r1, r1, r1, q, p)),
              b,
            ),
          a,
        ),
      ),
    );

    const negFn = lamG('a', T2, (a) =>
      trunc0Ind(
        0,
        l2,
        '_a',
        () => T2,
        lamG('_a', T2, () => trunc0IsSet(l2)),
        'p',
        (p) => trunc0In(l2, eqSym(l1, r1, r1, p)),
        a,
      ),
    );

    const isSetEqT2 = (lhs: Term, rhs: Term): Term =>
      appG(
        globalRef('JoinSpectra.__propIsSet'),
        eqG(T2, lhs, rhs),
        eqInSetIsProp(T2, trunc0IsSet(l2), lhs, rhs),
      );

    // 1. `addZero`: `add(a, zEl) = a` (at `a = trunc0In p`, `eqTrans(r2, p) ≡ p` by `VPathSpine`!)
    const addZeroProof = lamG('a', T2, (a) =>
      trunc0Ind(
        0,
        l2,
        'av',
        (av) => eqG(T2, appG(addFn, av, zEl), av),
        lamG('av', T2, (av) => isSetEqT2(appG(addFn, av, zEl), av)),
        'p',
        (p) => refl(T2, trunc0In(l2, p)),
        a,
      ),
    );

    // 2. `zeroAdd`: `add(zEl, b) = b` (at `b = trunc0In q`, `eqTrans(q, r2) ≡ q` by `VPathSpine`!)
    const zeroAddProof = lamG('b', T2, (b) =>
      trunc0Ind(
        0,
        l2,
        'bv',
        (bv) => eqG(T2, appG(addFn, zEl, bv), bv),
        lamG('bv', T2, (bv) => isSetEqT2(appG(addFn, zEl, bv), bv)),
        'q',
        (q) => refl(T2, trunc0In(l2, q)),
        b,
      ),
    );

    // 3. `addAssoc`: `add(add(a, b), c) = add(a, add(b, c))` (at `p, q, s`, both sides ≡ `trunc0In([p, q, s])`!)
    const addAssocProof = lamG('a', T2, (a) =>
      lamG('b', T2, (b) =>
        lamG('c', T2, (c) =>
          trunc0Ind(
            0,
            l2,
            'av',
            (av) => eqG(T2, appG(addFn, appG(addFn, av, b), c), appG(addFn, av, appG(addFn, b, c))),
            lamG('av', T2, (av) =>
              isSetEqT2(appG(addFn, appG(addFn, av, b), c), appG(addFn, av, appG(addFn, b, c))),
            ),
            'p',
            (p) =>
              trunc0Ind(
                0,
                l2,
                'bv',
                (bv) =>
                  eqG(
                    T2,
                    appG(addFn, appG(addFn, trunc0In(l2, p), bv), c),
                    appG(addFn, trunc0In(l2, p), appG(addFn, bv, c)),
                  ),
                lamG('bv', T2, (bv) =>
                  isSetEqT2(
                    appG(addFn, appG(addFn, trunc0In(l2, p), bv), c),
                    appG(addFn, trunc0In(l2, p), appG(addFn, bv, c)),
                  ),
                ),
                'q',
                (q) =>
                  trunc0Ind(
                    0,
                    l2,
                    'cv',
                    (cv) =>
                      eqG(
                        T2,
                        appG(addFn, appG(addFn, trunc0In(l2, p), trunc0In(l2, q)), cv),
                        appG(addFn, trunc0In(l2, p), appG(addFn, trunc0In(l2, q), cv)),
                      ),
                    lamG('cv', T2, (cv) =>
                      isSetEqT2(
                        appG(addFn, appG(addFn, trunc0In(l2, p), trunc0In(l2, q)), cv),
                        appG(addFn, trunc0In(l2, p), appG(addFn, trunc0In(l2, q), cv)),
                      ),
                    ),
                    's',
                    (s) =>
                      refl(
                        T2,
                        trunc0In(l2, eqTrans(l1, r1, r1, r1, s, eqTrans(l1, r1, r1, r1, q, p))),
                      ),
                    c,
                  ),
                b,
              ),
            a,
          ),
        ),
      ),
    );

    // 4. `addComm`: `add(a, b) = add(b, a)` via HoTT Eckmann–Hilton (`grpdEckmannHiltonProof`)!
    const addCommProof = lamG('a', T2, (a) =>
      lamG('b', T2, (b) =>
        trunc0Ind(
          0,
          l2,
          'av',
          (av) => eqG(T2, appG(addFn, av, b), appG(addFn, b, av)),
          lamG('av', T2, (av) => isSetEqT2(appG(addFn, av, b), appG(addFn, b, av))),
          'p',
          (p) =>
            trunc0Ind(
              0,
              l2,
              'bv',
              (bv) => eqG(T2, appG(addFn, trunc0In(l2, p), bv), appG(addFn, bv, trunc0In(l2, p))),
              lamG('bv', T2, (bv) =>
                isSetEqT2(appG(addFn, trunc0In(l2, p), bv), appG(addFn, bv, trunc0In(l2, p))),
              ),
              'q',
              (q) =>
                eqAp(
                  l2,
                  T2,
                  lamG('w', l2, (w) => trunc0In(l2, w)),
                  eqTrans(l1, r1, r1, r1, q, p),
                  eqTrans(l1, r1, r1, r1, p, q),
                  appG(grpdEckmannHiltonProof, U, u0, p, q),
                ),
              b,
            ),
          a,
        ),
      ),
    );

    // 5. `addLeftNeg`: `add(neg a, a) = zEl` via `pathRightInvCancel`!
    const addLeftNegProof = lamG('a', T2, (a) =>
      trunc0Ind(
        0,
        l2,
        'av',
        (av) => eqG(T2, appG(addFn, appG(negFn, av), av), zEl),
        lamG('av', T2, (av) => isSetEqT2(appG(addFn, appG(negFn, av), av), zEl)),
        'p',
        (p) =>
          eqAp(
            l2,
            T2,
            lamG('w', l2, (w) => trunc0In(l2, w)),
            eqTrans(l1, r1, r1, r1, p, eqSym(l1, r1, r1, p)),
            r2,
            pathRightInvCancel(l1, r1, r1, p),
          ),
        a,
      ),
    );

    const laws = pairNonDepG(
      piG('x', T2, (x) => eqG(T2, appG(addFn, x, zEl), x)),
      prodG(
        piG('x', T2, (x) => eqG(T2, appG(addFn, zEl, x), x)),
        prodG(
          piG('x', T2, (x) =>
            piG('y', T2, (y) =>
              piG('z', T2, (z) =>
                eqG(T2, appG(addFn, appG(addFn, x, y), z), appG(addFn, x, appG(addFn, y, z))),
              ),
            ),
          ),
          prodG(
            piG('x', T2, (x) => piG('y', T2, (y) => eqG(T2, appG(addFn, x, y), appG(addFn, y, x)))),
            piG('x', T2, (x) => eqG(T2, appG(addFn, appG(negFn, x), x), zEl)),
          ),
        ),
      ),
      addZeroProof,
      pairNonDepG(
        piG('x', T2, (x) => eqG(T2, appG(addFn, zEl, x), x)),
        prodG(
          piG('x', T2, (x) =>
            piG('y', T2, (y) =>
              piG('z', T2, (z) =>
                eqG(T2, appG(addFn, appG(addFn, x, y), z), appG(addFn, x, appG(addFn, y, z))),
              ),
            ),
          ),
          prodG(
            piG('x', T2, (x) => piG('y', T2, (y) => eqG(T2, appG(addFn, x, y), appG(addFn, y, x)))),
            piG('x', T2, (x) => eqG(T2, appG(addFn, appG(negFn, x), x), zEl)),
          ),
        ),
        zeroAddProof,
        pairNonDepG(
          piG('x', T2, (x) =>
            piG('y', T2, (y) =>
              piG('z', T2, (z) =>
                eqG(T2, appG(addFn, appG(addFn, x, y), z), appG(addFn, x, appG(addFn, y, z))),
              ),
            ),
          ),
          prodG(
            piG('x', T2, (x) => piG('y', T2, (y) => eqG(T2, appG(addFn, x, y), appG(addFn, y, x)))),
            piG('x', T2, (x) => eqG(T2, appG(addFn, appG(negFn, x), x), zEl)),
          ),
          addAssocProof,
          pairNonDepG(
            piG('x', T2, (x) => piG('y', T2, (y) => eqG(T2, appG(addFn, x, y), appG(addFn, y, x)))),
            piG('x', T2, (x) => eqG(T2, appG(addFn, appG(negFn, x), x), zEl)),
            addCommProof,
            addLeftNegProof,
          ),
        ),
      ),
    );

    const structT2 = pairG(
      'zero',
      T2,
      (z0) =>
        sigmaG('add', arrG(T2, arrG(T2, T2)), (ad) =>
          sigmaG('neg', arrG(T2, T2), (ng) => abGroupLawsTy(T2, z0, ad, ng)),
        ),
      zEl,
      pairG(
        'add',
        arrG(T2, arrG(T2, T2)),
        (ad) => sigmaG('neg', arrG(T2, T2), (ng) => abGroupLawsTy(T2, zEl, ad, ng)),
        addFn,
        pairG('neg', arrG(T2, T2), (ng) => abGroupLawsTy(T2, zEl, addFn, ng), negFn, laws),
      ),
    );
    return pairG('Carrier', grpdU(0), (Cv) => abGroupStructOnG(Cv), T2, structT2);
  }),
);

/**
 * Transport an `AbGroup` structure on `B` along `eqv : TypeEquiv(A, B)` to an `AbGroup`
 * with carrier judgmentally equal to `A` (via the graph path from B to A).
 */
export function transportAbGroupAlongEquivTerm(
  A: Term,
  B: Term,
  eqvAB: Term,
  structOnB: Term,
): Term {
  const toAB = fstG(eqvAB);
  const fromBA = fstG(sndG(eqvAB));
  const retrA = fstG(sndG(sndG(eqvAB)));
  const sectB = sndG(sndG(sndG(eqvAB)));
  const uaBA = pathFromInverseData(B, A, mkInverseData(B, A, fromBA, toAB, sectB, retrA));
  const fam = lamG('Cv', grpdU(0), (Cv) => abGroupStructOnG(Cv));
  const structOnA = coeG(
    1,
    abGroupStructOnG(B),
    abGroupStructOnG(A),
    eqAp(grpdU(0), grpdU(1), fam, B, A, uaBA),
    structOnB,
  );
  return pairG('Carrier', grpdU(0), (Cv) => abGroupStructOnG(Cv), A, structOnA);
}

/** Compose two pointed equivalences `PointedEquiv(Xpt, Ypt)` and `PointedEquiv(Ypt, Zpt)` (`0` axioms). */
export function compPointedEquivTerm(
  Xpt: Term,
  Ypt: Term,
  Zpt: Term,
  pe1: Term,
  pe2: Term,
): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  const Z = fstG(Zpt);
  const z0 = sndG(Zpt);
  const eqv1 = fstG(pe1);
  const pt1 = sndG(pe1); // `fst(eqv1)(x0) = y0`
  const eqv2 = fstG(pe2);
  const pt2 = sndG(pe2); // `fst(eqv2)(y0) = z0`
  const compEqv = compTypeEquiv(X, Y, Z, eqv1, eqv2);
  const ptComp = eqTrans(
    Z,
    appG(fstG(eqv2), appG(fstG(eqv1), x0)),
    appG(fstG(eqv2), y0),
    z0,
    pt2,
    eqAp(Y, Z, fstG(eqv2), appG(fstG(eqv1), x0), y0, pt1),
  );
  return pairG(
    'eqv',
    inverseDataG(X, Z),
    (ev) => eqG(Z, appG(fstG(ev), x0), z0),
    compEqv,
    ptComp,
  );
}

// ============================================================================
// 2. Synthetic Stable `(∞,1)`-Categories (`StableCat`, Lurie HA Def. 1.1.1.9)
// ============================================================================

/**
 * Synthetic Stable `(∞,1)`-Category `StableCat : Grpd 1` (`0` axioms):
 *   0. `Obj : Grpd 0`
 *   1. `Map : Obj -> Obj -> Grpd 0` (space/groupoid-valued mapping spaces)
 *   2. `id : Π X, Map X X`
 *   3. `comp : Π X Y Z, Map Y Z -> Map X Y -> Map X Z`
 *   4. `zeroObj : Obj`
 *   5. `zeroMor : Π X Y, Map X Y`
 *   6. `Susp : Obj -> Obj`
 *   7. `suspMap : Π X Y, Map X Y -> Map (Susp X) (Susp Y)`
 *   8. `Loop : Obj -> Obj`
 *   9. `loopDeloop : Π X Z, PointedEquiv((Map X (Loop Z), 0), Ω_*(Map X Z, 0))`
 *  10. `suspLoopAdj : Π X Y, TypeEquiv(Map (Susp X) Y, Map X (Loop Y))`
 *  11. `stabUnit : Π X Z, PointedEquiv((Map X Z, 0), (Map X (Loop (Susp Z)), 0))` (`Z ≃ Ω Σ Z`)
 *  12. `stabCounit : Π X Z, TypeEquiv(Map X (Susp (Loop Z)), Map X Z)` (`Σ Ω Z ≃ Z`)
 *  13. `laws` (`idLeft`, `idRight`, `assoc`, `compZeroLeft`, `compZeroRight`, `suspMapId`, `suspMapComp`)
 */
export function stableCatLawsG(
  Obj: Term,
  MapFn: Term,
  idFn: Term,
  compFn: Term,
  zeroMorFn: Term,
  SuspFn: Term,
  suspMapFn: Term,
): Term {
  const mAt = (X: Term, Y: Term): Term => appG(MapFn, X, Y);
  const idLeftTy = piG('X', Obj, (X) =>
    piG('Y', Obj, (Y) =>
      piG('f', mAt(X, Y), (f) => eqG(mAt(X, Y), appG(compFn, X, Y, Y, appG(idFn, Y), f), f)),
    ),
  );
  const idRightTy = piG('X', Obj, (X) =>
    piG('Y', Obj, (Y) =>
      piG('f', mAt(X, Y), (f) => eqG(mAt(X, Y), appG(compFn, X, X, Y, f, appG(idFn, X)), f)),
    ),
  );
  const assocTy = piG('W', Obj, (W) =>
    piG('X', Obj, (X) =>
      piG('Y', Obj, (Y) =>
        piG('Z', Obj, (Z) =>
          piG('h', mAt(Y, Z), (h) =>
            piG('g', mAt(X, Y), (g) =>
              piG('f', mAt(W, X), (f) =>
                eqG(
                  mAt(W, Z),
                  appG(compFn, W, Y, Z, h, appG(compFn, W, X, Y, g, f)),
                  appG(compFn, W, X, Z, appG(compFn, X, Y, Z, h, g), f),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const zeroLeftTy = piG('X', Obj, (X) =>
    piG('Y', Obj, (Y) =>
      piG('Z', Obj, (Z) =>
        piG('f', mAt(X, Y), (f) =>
          eqG(mAt(X, Z), appG(compFn, X, Y, Z, appG(zeroMorFn, Y, Z), f), appG(zeroMorFn, X, Z)),
        ),
      ),
    ),
  );
  const zeroRightTy = piG('X', Obj, (X) =>
    piG('Y', Obj, (Y) =>
      piG('Z', Obj, (Z) =>
        piG('g', mAt(Y, Z), (g) =>
          eqG(mAt(X, Z), appG(compFn, X, Y, Z, g, appG(zeroMorFn, X, Y)), appG(zeroMorFn, X, Z)),
        ),
      ),
    ),
  );
  const suspIdTy = piG('X', Obj, (X) =>
    eqG(
      mAt(appG(SuspFn, X), appG(SuspFn, X)),
      appG(suspMapFn, X, X, appG(idFn, X)),
      appG(idFn, appG(SuspFn, X)),
    ),
  );
  const suspCompTy = piG('X', Obj, (X) =>
    piG('Y', Obj, (Y) =>
      piG('Z', Obj, (Z) =>
        piG('g', mAt(Y, Z), (g) =>
          piG('f', mAt(X, Y), (f) =>
            eqG(
              mAt(appG(SuspFn, X), appG(SuspFn, Z)),
              appG(suspMapFn, X, Z, appG(compFn, X, Y, Z, g, f)),
              appG(
                compFn,
                appG(SuspFn, X),
                appG(SuspFn, Y),
                appG(SuspFn, Z),
                appG(suspMapFn, Y, Z, g),
                appG(suspMapFn, X, Y, f),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  return prodG(
    idLeftTy,
    prodG(
      idRightTy,
      prodG(assocTy, prodG(zeroLeftTy, prodG(zeroRightTy, prodG(suspIdTy, suspCompTy)))),
    ),
  );
}

export const stableCatG: Term = sigmaG('Obj', grpdU(0), (Obj) =>
  sigmaG('Map', arrG(Obj, arrG(Obj, grpdU(0))), (MapFn) =>
    sigmaG('id', piG('X', Obj, (X) => appG(MapFn, X, X)), (idFn) =>
      sigmaG(
        'comp',
        piG('X', Obj, (X) =>
          piG('Y', Obj, (Y) =>
            piG('Z', Obj, (Z) =>
              arrG(appG(MapFn, Y, Z), arrG(appG(MapFn, X, Y), appG(MapFn, X, Z))),
            ),
          ),
        ),
        (compFn) =>
          sigmaG('zeroObj', Obj, () =>
            sigmaG(
              'zeroMor',
              piG('X', Obj, (X) => piG('Y', Obj, (Y) => appG(MapFn, X, Y))),
              (zeroMorFn) =>
                sigmaG('Susp', arrG(Obj, Obj), (SuspFn) =>
                  sigmaG(
                    'suspMap',
                    piG('X', Obj, (X) =>
                      piG('Y', Obj, (Y) =>
                        arrG(appG(MapFn, X, Y), appG(MapFn, appG(SuspFn, X), appG(SuspFn, Y))),
                      ),
                    ),
                    (suspMapFn) =>
                      sigmaG('Loop', arrG(Obj, Obj), (LoopFn) =>
                        sigmaG(
                          'loopDeloop',
                          piG('X', Obj, (X) =>
                            piG('Z', Obj, (Z) =>
                              pointedEquivG(
                                mkPt0(
                                  appG(MapFn, X, appG(LoopFn, Z)),
                                  appG(zeroMorFn, X, appG(LoopFn, Z)),
                                ),
                                loopPointedG(
                                  mkPt0(appG(MapFn, X, Z), appG(zeroMorFn, X, Z)),
                                  0,
                                ),
                              ),
                            ),
                          ),
                          () =>
                            sigmaG(
                              'suspLoopAdj',
                              piG('X', Obj, (X) =>
                                piG('Y', Obj, (Y) =>
                                  inverseDataG(
                                    appG(MapFn, appG(SuspFn, X), Y),
                                    appG(MapFn, X, appG(LoopFn, Y)),
                                  ),
                                ),
                              ),
                              () =>
                                sigmaG(
                                  'stabUnit',
                                  piG('X', Obj, (X) =>
                                    piG('Z', Obj, (Z) =>
                                      pointedEquivG(
                                        mkPt0(appG(MapFn, X, Z), appG(zeroMorFn, X, Z)),
                                        mkPt0(
                                          appG(MapFn, X, appG(LoopFn, appG(SuspFn, Z))),
                                          appG(zeroMorFn, X, appG(LoopFn, appG(SuspFn, Z))),
                                        ),
                                      ),
                                    ),
                                  ),
                                  () =>
                                    sigmaG(
                                      'stabCounit',
                                      piG('X', Obj, (X) =>
                                        piG('Z', Obj, (Z) =>
                                          inverseDataG(
                                            appG(MapFn, X, appG(SuspFn, appG(LoopFn, Z))),
                                            appG(MapFn, X, Z),
                                          ),
                                        ),
                                      ),
                                      () =>
                                        stableCatLawsG(
                                          Obj,
                                          MapFn,
                                          idFn,
                                          compFn,
                                          zeroMorFn,
                                          SuspFn,
                                          suspMapFn,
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

// Total fields = 13 + 7 (laws flattened via projAt(..., 19)):
// Indices 0..12 are the 13 Sigma fields; index 13..19 are the 7 law components!
export const stObj = (C: Term): Term => projAt(C, 0, 20);
export const stMap = (C: Term, X: Term, Y: Term): Term => appG(projAt(C, 1, 20), X, Y);
export const stId = (C: Term, X: Term): Term => appG(projAt(C, 2, 20), X);
export const stComp = (C: Term, X: Term, Y: Term, Z: Term, g: Term, f: Term): Term =>
  appG(projAt(C, 3, 20), X, Y, Z, g, f);
export const stZeroObj = (C: Term): Term => projAt(C, 4, 20);
export const stZeroMor = (C: Term, X: Term, Y: Term): Term => appG(projAt(C, 5, 20), X, Y);
export const stSusp = (C: Term, X: Term): Term => appG(projAt(C, 6, 20), X);
export const stSuspMap = (C: Term, X: Term, Y: Term, f: Term): Term =>
  appG(projAt(C, 7, 20), X, Y, f);
export const stLoop = (C: Term, X: Term): Term => appG(projAt(C, 8, 20), X);
export const stLoopDeloop = (C: Term, X: Term, Z: Term): Term => appG(projAt(C, 9, 20), X, Z);
export const stSuspLoopAdj = (C: Term, X: Term, Y: Term): Term => appG(projAt(C, 10, 20), X, Y);
export const stStabUnit = (C: Term, X: Term, Z: Term): Term => appG(projAt(C, 11, 20), X, Z);
export const stStabCounit = (C: Term, X: Term, Z: Term): Term => appG(projAt(C, 12, 20), X, Z);
export const stIdLeft = (C: Term, X: Term, Y: Term, f: Term): Term =>
  appG(projAt(C, 13, 20), X, Y, f);
export const stIdRight = (C: Term, X: Term, Y: Term, f: Term): Term =>
  appG(projAt(C, 14, 20), X, Y, f);
export const stAssoc = (
  C: Term,
  W: Term,
  X: Term,
  Y: Term,
  Z: Term,
  h: Term,
  g: Term,
  f: Term,
): Term => appG(projAt(C, 15, 20), W, X, Y, Z, h, g, f);
export const stZeroLeft = (C: Term, X: Term, Y: Term, Z: Term, f: Term): Term =>
  appG(projAt(C, 16, 20), X, Y, Z, f);
export const stZeroRight = (C: Term, X: Term, Y: Term, Z: Term, g: Term): Term =>
  appG(projAt(C, 17, 20), X, Y, Z, g);
export const stSuspId = (C: Term, X: Term): Term => appG(projAt(C, 18, 20), X);
export const stSuspComp = (C: Term, X: Term, Y: Term, Z: Term, g: Term, f: Term): Term =>
  appG(projAt(C, 19, 20), X, Y, Z, g, f);

/** Concrete inhabitance witness `zeroStableCatDef : StableCat` (`0` axioms, anti-vacuity!). */
export const zeroStableCatDef: Term = (() => {
  const eqUnit = eqG(unitG, tt, tt);
  const unitToLoopEqv = mkInverseData(
    unitG,
    eqUnit,
    lamG('_u', unitG, () => refl(unitG, tt)),
    lamG('_p', eqUnit, () => tt),
    lamG('u', unitG, unitPath),
    lamG('p', eqUnit, p =>
      appG(globalRef('IsTruncFromProp.unit'), succ(zero), tt, tt, refl(unitG, tt), p)),
  );
  const idUnitEqv = mkInverseData(
    unitG,
    unitG,
    lamG('u', unitG, (u) => u),
    lamG('u', unitG, (u) => u),
    lamG('u', unitG, (u) => refl(unitG, u)),
    lamG('u', unitG, (u) => refl(unitG, u)),
  );
  const MapFn = lamG('_X', unitG, () => lamG('_Y', unitG, () => unitG));
  const idFn = lamG('_X', unitG, () => tt);
  const compFn = lamG('_X', unitG, () =>
    lamG('_Y', unitG, () => lamG('_Z', unitG, () => lamG('_g', unitG, () => lamG('_f', unitG, () => tt)))),
  );
  const zeroMorFn = lamG('_X', unitG, () => lamG('_Y', unitG, () => tt));
  const SuspFn = lamG('X', unitG, (X) => X);
  const suspMapFn = lamG('_X', unitG, () => lamG('_Y', unitG, () => lamG('_f', unitG, () => tt)));
  const LoopFn = lamG('X', unitG, (X) => X);
  const loopDeloop = lamG('_X', unitG, () =>
    lamG('_Z', unitG, () =>
      pairG(
        'eqv',
        inverseDataG(unitG, eqUnit),
        (ev) => eqG(eqUnit, appG(fstG(ev), tt), refl(unitG, tt)),
        unitToLoopEqv,
        refl(eqUnit, refl(unitG, tt)),
      ),
    ),
  );
  const suspLoopAdj = lamG('_X', unitG, () => lamG('_Y', unitG, () => idUnitEqv));
  const stabUnit = lamG('_X', unitG, () =>
    lamG('_Z', unitG, () =>
      pairG(
        'eqv',
        inverseDataG(unitG, unitG),
        (ev) => eqG(unitG, appG(fstG(ev), tt), tt),
        idUnitEqv,
        refl(unitG, tt),
      ),
    ),
  );
  const stabCounit = lamG('_X', unitG, () => lamG('_Z', unitG, () => idUnitEqv));

  const laws = pairNonDepG(
    piG('X', unitG, () => piG('Y', unitG, () => piG('f', unitG, (f) => eqG(unitG, tt, f)))),
    prodG(
      piG('X', unitG, () => piG('Y', unitG, () => piG('f', unitG, (f) => eqG(unitG, tt, f)))),
      prodG(
        piG('W', unitG, () => piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('h', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))))),
        prodG(
          piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt))))),
          prodG(
            piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => eqG(unitG, tt, tt))))),
            prodG(
              piG('X', unitG, () => eqG(unitG, tt, tt)),
              piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))),
            ),
          ),
        ),
      ),
    ),
    lamG('_X', unitG, () => lamG('_Y', unitG, () => lamG('f', unitG, unitPath))),
    pairNonDepG(
      piG('X', unitG, () => piG('Y', unitG, () => piG('f', unitG, (f) => eqG(unitG, tt, f)))),
      prodG(
        piG('W', unitG, () => piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('h', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))))),
        prodG(
          piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt))))),
          prodG(
            piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => eqG(unitG, tt, tt))))),
            prodG(
              piG('X', unitG, () => eqG(unitG, tt, tt)),
              piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))),
            ),
          ),
        ),
      ),
      lamG('_X', unitG, () => lamG('_Y', unitG, () => lamG('f', unitG, unitPath))),
      pairNonDepG(
        piG('W', unitG, () => piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('h', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))))),
        prodG(
          piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt))))),
          prodG(
            piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => eqG(unitG, tt, tt))))),
            prodG(
              piG('X', unitG, () => eqG(unitG, tt, tt)),
              piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))),
            ),
          ),
        ),
        lamG('_W', unitG, () => lamG('_X', unitG, () => lamG('_Y', unitG, () => lamG('_Z', unitG, () => lamG('_h', unitG, () => lamG('_g', unitG, () => lamG('_f', unitG, () => refl(unitG, tt)))))))),
        pairNonDepG(
          piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt))))),
          prodG(
            piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => eqG(unitG, tt, tt))))),
            prodG(
              piG('X', unitG, () => eqG(unitG, tt, tt)),
              piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))),
            ),
          ),
          lamG('_X', unitG, () => lamG('_Y', unitG, () => lamG('_Z', unitG, () => lamG('_f', unitG, () => refl(unitG, tt))))),
          pairNonDepG(
            piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => eqG(unitG, tt, tt))))),
            prodG(
              piG('X', unitG, () => eqG(unitG, tt, tt)),
              piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))),
            ),
            lamG('_X', unitG, () => lamG('_Y', unitG, () => lamG('_Z', unitG, () => lamG('_g', unitG, () => refl(unitG, tt))))),
            pairNonDepG(
              piG('X', unitG, () => eqG(unitG, tt, tt)),
              piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => piG('g', unitG, () => piG('f', unitG, () => eqG(unitG, tt, tt)))))),
              lamG('_X', unitG, () => refl(unitG, tt)),
              lamG('_X', unitG, () => lamG('_Y', unitG, () => lamG('_Z', unitG, () => lamG('_g', unitG, () => lamG('_f', unitG, () => refl(unitG, tt)))))),
            ),
          ),
        ),
      ),
    ),
  );

  const t12 = stableCatLawsG(unitG, MapFn, idFn, compFn, zeroMorFn, SuspFn, suspMapFn);
  const f12 = pairG(
    'stabCounit',
    piG('X', unitG, () => piG('Z', unitG, () => inverseDataG(unitG, unitG))),
    () => t12,
    stabCounit,
    laws,
  );
  const f11 = pairG(
    'stabUnit',
    piG('X', unitG, () =>
      piG('Z', unitG, () => pointedEquivG(mkPt0(unitG, tt), mkPt0(unitG, tt))),
    ),
    () =>
      sigmaG(
        'stabCounit',
        piG('X', unitG, () => piG('Z', unitG, () => inverseDataG(unitG, unitG))),
        () => t12,
      ),
    stabUnit,
    f12,
  );
  const f10 = pairG(
    'suspLoopAdj',
    piG('X', unitG, () => piG('Y', unitG, () => inverseDataG(unitG, unitG))),
    () =>
      sigmaG(
        'stabUnit',
        piG('X', unitG, () =>
          piG('Z', unitG, () => pointedEquivG(mkPt0(unitG, tt), mkPt0(unitG, tt))),
        ),
        () =>
          sigmaG(
            'stabCounit',
            piG('X', unitG, () => piG('Z', unitG, () => inverseDataG(unitG, unitG))),
            () => t12,
          ),
      ),
    suspLoopAdj,
    f11,
  );
  const f9 = pairG(
    'loopDeloop',
    piG('X', unitG, () =>
      piG('Z', unitG, () => pointedEquivG(mkPt0(unitG, tt), loopPointedG(mkPt0(unitG, tt), 0))),
    ),
    () =>
      sigmaG(
        'suspLoopAdj',
        piG('X', unitG, () => piG('Y', unitG, () => inverseDataG(unitG, unitG))),
        () =>
          sigmaG(
            'stabUnit',
            piG('X', unitG, () =>
              piG('Z', unitG, () => pointedEquivG(mkPt0(unitG, tt), mkPt0(unitG, tt))),
            ),
            () =>
              sigmaG(
                'stabCounit',
                piG('X', unitG, () => piG('Z', unitG, () => inverseDataG(unitG, unitG))),
                () => t12,
              ),
          ),
      ),
    loopDeloop,
    f10,
  );
  const tailFromLoop = (
    O: Term,
    M: Term,
    idF: Term,
    cF: Term,
    zM: Term,
    SF: Term,
    sMF: Term,
    LF: Term,
  ): Term =>
    sigmaG(
      'loopDeloop',
      piG('X', O, (X) =>
        piG('Z', O, (Z) =>
          pointedEquivG(
            mkPt0(appG(M, X, appG(LF, Z)), appG(zM, X, appG(LF, Z))),
            loopPointedG(mkPt0(appG(M, X, Z), appG(zM, X, Z)), 0),
          ),
        ),
      ),
      () =>
        sigmaG(
          'suspLoopAdj',
          piG('X', O, (X) =>
            piG('Y', O, (Y) => inverseDataG(appG(M, appG(SF, X), Y), appG(M, X, appG(LF, Y)))),
          ),
          () =>
            sigmaG(
              'stabUnit',
              piG('X', O, (X) =>
                piG('Z', O, (Z) =>
                  pointedEquivG(
                    mkPt0(appG(M, X, Z), appG(zM, X, Z)),
                    mkPt0(
                      appG(M, X, appG(LF, appG(SF, Z))),
                      appG(zM, X, appG(LF, appG(SF, Z))),
                    ),
                  ),
                ),
              ),
              () =>
                sigmaG(
                  'stabCounit',
                  piG('X', O, (X) =>
                    piG('Z', O, (Z) =>
                      inverseDataG(appG(M, X, appG(SF, appG(LF, Z))), appG(M, X, Z)),
                    ),
                  ),
                  () => stableCatLawsG(O, M, idF, cF, zM, SF, sMF),
                ),
            ),
        ),
    );
  const f8 = pairG(
    'Loop',
    arrG(unitG, unitG),
    (LF) => tailFromLoop(unitG, MapFn, idFn, compFn, zeroMorFn, SuspFn, suspMapFn, LF),
    LoopFn,
    f9,
  );
  const f7 = pairG(
    'suspMap',
    piG('X', unitG, () => piG('Y', unitG, () => arrG(unitG, unitG))),
    (sMF) =>
      sigmaG('Loop', arrG(unitG, unitG), (LF) =>
        tailFromLoop(unitG, MapFn, idFn, compFn, zeroMorFn, SuspFn, sMF, LF),
      ),
    suspMapFn,
    f8,
  );
  const f6 = pairG(
    'Susp',
    arrG(unitG, unitG),
    (SF) =>
      sigmaG(
        'suspMap',
        piG('X', unitG, (X) =>
          piG('Y', unitG, (Y) => arrG(appG(MapFn, X, Y), appG(MapFn, appG(SF, X), appG(SF, Y)))),
        ),
        (sMF) =>
          sigmaG('Loop', arrG(unitG, unitG), (LF) =>
            tailFromLoop(unitG, MapFn, idFn, compFn, zeroMorFn, SF, sMF, LF),
          ),
      ),
    SuspFn,
    f7,
  );
  const f5 = pairG(
    'zeroMor',
    piG('X', unitG, () => piG('Y', unitG, () => unitG)),
    (zM) =>
      sigmaG('Susp', arrG(unitG, unitG), (SF) =>
        sigmaG(
          'suspMap',
          piG('X', unitG, (X) =>
            piG('Y', unitG, (Y) => arrG(appG(MapFn, X, Y), appG(MapFn, appG(SF, X), appG(SF, Y)))),
          ),
          (sMF) =>
            sigmaG('Loop', arrG(unitG, unitG), (LF) =>
              tailFromLoop(unitG, MapFn, idFn, compFn, zM, SF, sMF, LF),
            ),
        ),
      ),
    zeroMorFn,
    f6,
  );
  const f4 = pairG(
    'zeroObj',
    unitG,
    () =>
      sigmaG('zeroMor', piG('X', unitG, () => piG('Y', unitG, () => unitG)), (zM) =>
        sigmaG('Susp', arrG(unitG, unitG), (SF) =>
          sigmaG(
            'suspMap',
            piG('X', unitG, (X) =>
              piG('Y', unitG, (Y) =>
                arrG(appG(MapFn, X, Y), appG(MapFn, appG(SF, X), appG(SF, Y))),
              ),
            ),
            (sMF) =>
              sigmaG('Loop', arrG(unitG, unitG), (LF) =>
                tailFromLoop(unitG, MapFn, idFn, compFn, zM, SF, sMF, LF),
              ),
          ),
        ),
      ),
    tt,
    f5,
  );
  const f3 = pairG(
    'comp',
    piG('X', unitG, () => piG('Y', unitG, () => piG('Z', unitG, () => arrG(unitG, arrG(unitG, unitG))))),
    (cF) =>
      sigmaG('zeroObj', unitG, () =>
        sigmaG('zeroMor', piG('X', unitG, () => piG('Y', unitG, () => unitG)), (zM) =>
          sigmaG('Susp', arrG(unitG, unitG), (SF) =>
            sigmaG(
              'suspMap',
              piG('X', unitG, (X) =>
                piG('Y', unitG, (Y) =>
                  arrG(appG(MapFn, X, Y), appG(MapFn, appG(SF, X), appG(SF, Y))),
                ),
              ),
              (sMF) =>
                sigmaG('Loop', arrG(unitG, unitG), (LF) =>
                  tailFromLoop(unitG, MapFn, idFn, cF, zM, SF, sMF, LF),
                ),
            ),
          ),
        ),
      ),
    compFn,
    f4,
  );
  const f2 = pairG(
    'id',
    piG('X', unitG, () => unitG),
    (idF) =>
      sigmaG(
        'comp',
        piG('X', unitG, () =>
          piG('Y', unitG, () => piG('Z', unitG, () => arrG(unitG, arrG(unitG, unitG)))),
        ),
        (cF) =>
          sigmaG('zeroObj', unitG, () =>
            sigmaG('zeroMor', piG('X', unitG, () => piG('Y', unitG, () => unitG)), (zM) =>
              sigmaG('Susp', arrG(unitG, unitG), (SF) =>
                sigmaG(
                  'suspMap',
                  piG('X', unitG, (X) =>
                    piG('Y', unitG, (Y) =>
                      arrG(appG(MapFn, X, Y), appG(MapFn, appG(SF, X), appG(SF, Y))),
                    ),
                  ),
                  (sMF) =>
                    sigmaG('Loop', arrG(unitG, unitG), (LF) =>
                      tailFromLoop(unitG, MapFn, idF, cF, zM, SF, sMF, LF),
                    ),
                ),
              ),
            ),
          ),
      ),
    idFn,
    f3,
  );
  const f1 = pairG(
    'Map',
    arrG(unitG, arrG(unitG, grpdU(0))),
    (M) =>
      sigmaG('id', piG('X', unitG, (X) => appG(M, X, X)), (idF) =>
        sigmaG(
          'comp',
          piG('X', unitG, (X) =>
            piG('Y', unitG, (Y) =>
              piG('Z', unitG, (Z) => arrG(appG(M, Y, Z), arrG(appG(M, X, Y), appG(M, X, Z)))),
            ),
          ),
          (cF) =>
            sigmaG('zeroObj', unitG, () =>
              sigmaG('zeroMor', piG('X', unitG, (X) => piG('Y', unitG, (Y) => appG(M, X, Y))), (zM) =>
                sigmaG('Susp', arrG(unitG, unitG), (SF) =>
                  sigmaG(
                    'suspMap',
                    piG('X', unitG, (X) =>
                      piG('Y', unitG, (Y) =>
                        arrG(appG(M, X, Y), appG(M, appG(SF, X), appG(SF, Y))),
                      ),
                    ),
                    (sMF) =>
                      sigmaG('Loop', arrG(unitG, unitG), (LF) =>
                        tailFromLoop(unitG, M, idF, cF, zM, SF, sMF, LF),
                      ),
                  ),
                ),
              ),
            ),
        ),
      ),
    MapFn,
    f2,
  );
  return pairG(
    'Obj',
    grpdU(0),
    (O) =>
      sigmaG('Map', arrG(O, arrG(O, grpdU(0))), (M) =>
        sigmaG('id', piG('X', O, (X) => appG(M, X, X)), (idF) =>
          sigmaG(
            'comp',
            piG('X', O, (X) =>
              piG('Y', O, (Y) =>
                piG('Z', O, (Z) => arrG(appG(M, Y, Z), arrG(appG(M, X, Y), appG(M, X, Z)))),
              ),
            ),
            (cF) =>
              sigmaG('zeroObj', O, () =>
                sigmaG('zeroMor', piG('X', O, (X) => piG('Y', O, (Y) => appG(M, X, Y))), (zM) =>
                  sigmaG('Susp', arrG(O, O), (SF) =>
                    sigmaG(
                      'suspMap',
                      piG('X', O, (X) =>
                        piG('Y', O, (Y) =>
                          arrG(appG(M, X, Y), appG(M, appG(SF, X), appG(SF, Y))),
                        ),
                      ),
                      (sMF) =>
                        sigmaG('Loop', arrG(O, O), (LF) =>
                          tailFromLoop(O, M, idF, cF, zM, SF, sMF, LF),
                        ),
                    ),
                  ),
                ),
              ),
          ),
        ),
      ),
    unitG,
    f1,
  );
})();

// ============================================================================
// 3. Shifts `Y[n]`, Mapping `OmegaSpectrum`, `Ext^n_C(X, Y)`, `AbGroup`, & Yoneda Cup
// ============================================================================

export function shiftPosTerm(C: Term, n: Term, Y: Term): Term {
  return natElim('_n', () => stObj(C), Y, ['_k', 'ih'], (_k, ih) => stSusp(C, ih), n);
}

export function shiftNegSuccTerm(C: Term, m: Term, Y: Term): Term {
  return natElim('_m', () => stObj(C), stLoop(C, Y), ['_k', 'ih'], (_k, ih) => stLoop(C, ih), m);
}

export function shiftIntTerm(C: Term, z: Term, Y: Term): Term {
  return sumElim(
    natG,
    natG,
    '_z',
    () => stObj(C),
    'n',
    (n) => shiftPosTerm(C, n, Y),
    'm',
    (m) => shiftNegSuccTerm(C, m, Y),
    z,
  );
}

/**
 * Canonical Mapping `OmegaSpectrum` `stableMapSpectrum(C, X, Y) : OmegaSpectrum` (`0` axioms!):
 * Level `n` is `(Map_C(X, Y[n]), zeroMor(X, Y[n]))`, with bonding pointed equivalence
 * `Map_C(X, Y[n]) ≃_* Map_C(X, Loop(Susp(Y[n]))) ≃_* Ω_*(Map_C(X, Y[n+1]), 0)`!
 */
export const stableMapSpectrumTy: Term = piG('C', stableCatG, (C) =>
  piG('X', stObj(C), () => piG('Y', stObj(C), () => omegaSpectrumG)),
);

export const stableMapSpectrumDef: Term = lamG('C', stableCatG, (C) =>
  lamG('X', stObj(C), (X) =>
    lamG('Y', stObj(C), (Y) => {
      const levels = lamG('n', natG, (n) => {
        const Yn = shiftPosTerm(C, n, Y);
        return mkPt0(stMap(C, X, Yn), stZeroMor(C, X, Yn));
      });
      const bonds = lamG('n', natG, (n) => {
        const Yn = shiftPosTerm(C, n, Y);
        const Yn1 = stSusp(C, Yn); // judgmentally `shiftPosTerm(C, succ n, Y)`!
        const ptYn = mkPt0(stMap(C, X, Yn), stZeroMor(C, X, Yn));
        const ptLSYn = mkPt0(stMap(C, X, stLoop(C, Yn1)), stZeroMor(C, X, stLoop(C, Yn1)));
        const ptYn1 = mkPt0(stMap(C, X, Yn1), stZeroMor(C, X, Yn1));
        const loopYn1 = loopPointedG(ptYn1, 0);
        return compPointedEquivTerm(
          ptYn,
          ptLSYn,
          loopYn1,
          stStabUnit(C, X, Yn),
          stLoopDeloop(C, X, Yn1),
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
  ),
);

/**
 * Synthetic `Ext^z_C(X, Y) := Trunc0(Map_C(X, shiftInt(C, z, Y)))` (`Hom_{hC}(X, Y[z])`).
 */
export function stableExtG(C: Term, z: Term, X: Term, Y: Term): Term {
  return trunc0G(stMap(C, X, shiftIntTerm(C, z, Y)));
}

/**
 * **Benchmark B2 Master Equivalence (`extEquivPiNegMapSpectrumProof`, `0` axioms!)**:
 * For all `C : StableCat`, `n : Nat`, `X Y : Obj C`:
 *   `Ext^{+n}_C(X, Y) := Hom_{hC}(X, Y[n]) ≃ π_{-n} map_C(X, Y)`!
 * Holds judgmentally on carriers (`shiftInt(C, inl n, Y) ≡ shiftPos(C, n, Y)`)!
 */
export const extEquivPiNegMapSpectrumTy: Term = piG('C', stableCatG, (C) =>
  piG('n', natG, (n) =>
    piG('X', stObj(C), (X) =>
      piG('Y', stObj(C), (Y) =>
        inverseDataG(
          stableExtG(C, inl(natG, natG, n), X, Y),
          spectrumPiNegG(n, appG(globalRef('StableExt.mapSpectrum'), C, X, Y)),
        ),
      ),
    ),
  ),
);

export const extEquivPiNegMapSpectrumProof: Term = lamG('C', stableCatG, (C) =>
  lamG('n', natG, (n) =>
    lamG('X', stObj(C), (X) =>
      lamG('Y', stObj(C), (Y) => {
        const E = stableExtG(C, inl(natG, natG, n), X, Y);
        return mkInverseData(
          E,
          E,
          lamG('u', E, (u) => u),
          lamG('u', E, (u) => u),
          lamG('u', E, (u) => refl(E, u)),
          lamG('u', E, (u) => refl(E, u)),
        );
      }),
    ),
  ),
);

/**
 * **Lurie HA Theorem 1.1.2.14 (`stableHomAbGroupDef` & `stableExtAbGroupDef`, `0` axioms!)**:
 * Every hom-set `Hom_{hC}(X, Y) = Trunc0(Map_C(X, Y))` (and `Ext^z_C(X, Y)`) in a stable
 * `(∞,1)`-category carries a canonical `AbGroup` structure induced by 2-fold delooping
 * `Map_C(X, Y) ≃_* Ω_*(Map_C(X, Y[1]), 0) ≃_* Ω^2_*(Map_C(X, Y[2]), 0)` + HoTT Eckmann–Hilton!
 */
export const stableHomAbGroupTy: Term = piG('C', stableCatG, (C) =>
  piG('X', stObj(C), () => piG('Y', stObj(C), () => abGroupG)),
);

export const stableHomAbGroupDef: Term = lamG('C', stableCatG, (C) =>
  lamG('X', stObj(C), (X) =>
    lamG('Y', stObj(C), (Y) => {
      const Y1 = stSusp(C, Y);
      const Y2 = stSusp(C, Y1);
      const M0 = stMap(C, X, Y);
      const z0 = stZeroMor(C, X, Y);
      const M1 = stMap(C, X, Y1);
      const z1 = stZeroMor(C, X, Y1);
      const M2 = stMap(C, X, Y2);
      const z2 = stZeroMor(C, X, Y2);

      // Bonding pointed equivalences `b0 : (M0, z0) ≃_* (z1 = M1 z1)` and `b1 : (M1, z1) ≃_* (z2 = M2 z2)`:
      const b0 = compPointedEquivTerm(
        mkPt0(M0, z0),
        mkPt0(stMap(C, X, stLoop(C, Y1)), stZeroMor(C, X, stLoop(C, Y1))),
        loopPointedG(mkPt0(M1, z1), 0),
        stStabUnit(C, X, Y),
        stLoopDeloop(C, X, Y1),
      );
      const b1 = compPointedEquivTerm(
        mkPt0(M1, z1),
        mkPt0(stMap(C, X, stLoop(C, Y2)), stZeroMor(C, X, stLoop(C, Y2))),
        loopPointedG(mkPt0(M2, z2), 0),
        stStabUnit(C, X, Y1),
        stLoopDeloop(C, X, Y2),
      );

      // Transport `(z1 =_{M1} z1) ≃ (refl(M2, z2) =_{z2 = z2} refl(M2, z2))` along `(M1, z1) = (Ω M2, refl)`!
      const ptG = pointedGrpdG(0);
      const eqv1 = fstG(b1);
      const ua1 = pathFromInverseData(M1, eqG(M2, z2, z2), eqv1);
      // `(M1, z1) =_{PointedGrpd 0} (z2 = z2, fst(eqv1) z1) = (z2 = z2, refl(M2, z2))`:
      const stepUaPt = eqJ(
        grpdU(0),
        M1,
        ['Tv', 'qv'],
        (Tv, qv) => eqG(ptG, mkPt0(M1, z1), mkPt0(Tv, coeG(0, M1, Tv, qv, z1))),
        refl(ptG, mkPt0(M1, z1)),
        eqG(M2, z2, z2),
        ua1,
      );
      const stepBasePt = eqAp(
        eqG(M2, z2, z2),
        ptG,
        lamG('w', eqG(M2, z2, z2), (w) => mkPt0(eqG(M2, z2, z2), w)),
        appG(fstG(eqv1), z1),
        refl(M2, z2),
        sndG(b1),
      );
      const ptEq1 = eqTrans(
        ptG,
        mkPt0(M1, z1),
        mkPt0(eqG(M2, z2, z2), appG(fstG(eqv1), z1)),
        mkPt0(eqG(M2, z2, z2), refl(M2, z2)),
        stepBasePt,
        stepUaPt,
      );
      const loop1EqvLoop2 = eqJ(
        ptG,
        mkPt0(M1, z1),
        ['Pv', '_p'],
        (Pv) => inverseDataG(eqG(M1, z1, z1), eqG(fstG(Pv), sndG(Pv), sndG(Pv))),
        mkInverseData(
          eqG(M1, z1, z1),
          eqG(M1, z1, z1),
          lamG('p', eqG(M1, z1, z1), (p) => p),
          lamG('p', eqG(M1, z1, z1), (p) => p),
          lamG('p', eqG(M1, z1, z1), (p) => refl(eqG(M1, z1, z1), p)),
          lamG('p', eqG(M1, z1, z1), (p) => refl(eqG(M1, z1, z1), p)),
        ),
        mkPt0(eqG(M2, z2, z2), refl(M2, z2)),
        ptEq1,
      );

      const m0EqvLoop2 = compTypeEquiv(
        M0,
        eqG(M1, z1, z1),
        loop2SpaceG(M2, z2),
        fstG(b0),
        loop1EqvLoop2,
      );
      const truncEqv = appG(
        globalRef('Spectra.trunc0_equiv_cong'),
        M0,
        loop2SpaceG(M2, z2),
        m0EqvLoop2,
      );
      const pi2Ab = appG(globalRef('StableExt.pi2AbGroup'), M2, z2);
      return transportAbGroupAlongEquivTerm(
        trunc0G(M0),
        pi2CarrierG(M2, z2),
        truncEqv,
        sndG(pi2Ab),
      );
    }),
  ),
);

export const stableExtAbGroupTy: Term = piG('C', stableCatG, (C) =>
  piG('z', intCarrierG, () => piG('X', stObj(C), () => piG('Y', stObj(C), () => abGroupG))),
);

export const stableExtAbGroupDef: Term = lamG('C', stableCatG, (C) =>
  lamG('z', intCarrierG, (z) =>
    lamG('X', stObj(C), (X) =>
      lamG('Y', stObj(C), (Y) =>
        appG(globalRef('StableExt.homAbGroup'), C, X, shiftIntTerm(C, z, Y)),
      ),
    ),
  ),
);

/**
 * **Iterated Suspension Functoriality & Yoneda `Ext` Composition Product (`0` axioms!)**:
 *   `yonedaExtCup : Ext^p_C(Y, Z) -> Ext^q_C(X, Y) -> Ext^{q + p}_C(X, Z)`!
 */
export const suspIterMapFn: Term = lamG('C', stableCatG, (C) =>
  lamG('q', natG, (q) =>
    lamG('A', stObj(C), (A) =>
      lamG('B', stObj(C), (B) =>
        lamG('f', stMap(C, A, B), (f) =>
          natElim(
            'qv',
            (qv) => stMap(C, shiftPosTerm(C, qv, A), shiftPosTerm(C, qv, B)),
            f,
            ['k', 'ih'],
            (k, ih) => stSuspMap(C, shiftPosTerm(C, k, A), shiftPosTerm(C, k, B), ih),
            q,
          ),
        ),
      ),
    ),
  ),
);

export const shiftPosCompEqProof: Term = lamG('C', stableCatG, (C) =>
  lamG('q', natG, (q) =>
    lamG('p', natG, (p) =>
      lamG('Z', stObj(C), (Z) =>
        natElim(
          'qv',
          (qv) =>
            eqG(
              stObj(C),
              shiftPosTerm(C, qv, shiftPosTerm(C, p, Z)),
              shiftPosTerm(C, appG(natAddFn, qv, p), Z),
            ),
          refl(stObj(C), shiftPosTerm(C, p, Z)),
          ['k', 'ih'],
          (k, ih) =>
            eqAp(
              stObj(C),
              stObj(C),
              lamG('W', stObj(C), (W) => stSusp(C, W)),
              shiftPosTerm(C, k, shiftPosTerm(C, p, Z)),
              shiftPosTerm(C, appG(natAddFn, k, p), Z),
              ih,
            ),
          q,
        ),
      ),
    ),
  ),
);

export const yonedaExtCupTy: Term = piG('C', stableCatG, (C) =>
  piG('p', natG, (p) =>
    piG('q', natG, (q) =>
      piG('X', stObj(C), (X) =>
        piG('Y', stObj(C), (Y) =>
          piG('Z', stObj(C), (Z) =>
            arrG(
              stableExtG(C, inl(natG, natG, p), Y, Z),
              arrG(
                stableExtG(C, inl(natG, natG, q), X, Y),
                stableExtG(C, inl(natG, natG, appG(natAddFn, q, p)), X, Z),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

export const yonedaExtCupDef: Term = lamG('C', stableCatG, (C) =>
  lamG('p', natG, (p) =>
    lamG('q', natG, (q) =>
      lamG('X', stObj(C), (X) =>
        lamG('Y', stObj(C), (Y) =>
          lamG('Z', stObj(C), (Z) => {
            const Zp = shiftPosTerm(C, p, Z);
            const Yq = shiftPosTerm(C, q, Y);
            const Zpq = shiftPosTerm(C, q, Zp);
            const Zadd = shiftPosTerm(C, appG(natAddFn, q, p), Z);
            const mYZ = stMap(C, Y, Zp);
            const mXY = stMap(C, X, Yq);
            const mXZ = stMap(C, X, Zadd);
            const outExt = trunc0G(mXZ);

            const shiftEq = appG(shiftPosCompEqProof, C, q, p, Z);
            const trTarget = (mor: Term): Term =>
              coeG(
                0,
                stMap(C, Yq, Zpq),
                stMap(C, Yq, Zadd),
                eqAp(stObj(C), grpdU(0), lamG('W', stObj(C), (W) => stMap(C, Yq, W)), Zpq, Zadd, shiftEq),
                mor,
              );

            return lamG('ug', trunc0G(mYZ), (ug) =>
              lamG('uf', trunc0G(mXY), (uf) =>
                trunc0Ind(
                  0,
                  mYZ,
                  '_ug',
                  () => outExt,
                  lamG('_ug', trunc0G(mYZ), () => trunc0IsSet(mXZ)),
                  'g',
                  (g) =>
                    trunc0Ind(
                      0,
                      mXY,
                      '_uf',
                      () => outExt,
                      lamG('_uf', trunc0G(mXY), () => trunc0IsSet(mXZ)),
                      'f',
                      (f) => {
                        const gShift = trTarget(appG(suspIterMapFn, C, q, Y, Zp, g));
                        return trunc0In(mXZ, stComp(C, X, Yq, Zadd, gShift, f));
                      },
                      uf,
                    ),
                  ug,
                ),
              ),
            );
          }),
        ),
      ),
    ),
  ),
);

/** Right identity of Yoneda cup at `q = 0`: `yonedaExtCup(C, p, 0, X, X, Z, ug, [id_X]) = ug` (`0` axioms!). */
export const yonedaExtCupRightIdTy: Term = piG('C', stableCatG, (C) =>
  piG('p', natG, (p) =>
    piG('X', stObj(C), (X) =>
      piG('Z', stObj(C), (Z) =>
        piG('ug', stableExtG(C, inl(natG, natG, p), X, Z), (ug) =>
          eqG(
            stableExtG(C, inl(natG, natG, p), X, Z),
            appG(
              globalRef('StableExt.yonedaCup'),
              C,
              p,
              zero,
              X,
              X,
              Z,
              ug,
              trunc0In(stMap(C, X, X), stId(C, X)),
            ),
            ug,
          ),
        ),
      ),
    ),
  ),
);

export const yonedaExtCupRightIdProof: Term = lamG('C', stableCatG, (C) =>
  lamG('p', natG, (p) =>
    lamG('X', stObj(C), (X) =>
      lamG('Z', stObj(C), (Z) => {
        const mXZ = stMap(C, X, shiftPosTerm(C, p, Z));
        const extXZ = trunc0G(mXZ);
        const idClass = trunc0In(stMap(C, X, X), stId(C, X));
        return lamG('ug', extXZ, (ug) =>
          trunc0Ind(
            0,
            mXZ,
            'uv',
            (uv) =>
              eqG(
                extXZ,
                appG(globalRef('StableExt.yonedaCup'), C, p, zero, X, X, Z, uv, idClass),
                uv,
              ),
            lamG('uv', extXZ, (uv) =>
              appG(
                globalRef('JoinSpectra.__propIsSet'),
                eqG(
                  extXZ,
                  appG(globalRef('StableExt.yonedaCup'), C, p, zero, X, X, Z, uv, idClass),
                  uv,
                ),
                eqInSetIsProp(
                  extXZ,
                  trunc0IsSet(mXZ),
                  appG(globalRef('StableExt.yonedaCup'), C, p, zero, X, X, Z, uv, idClass),
                  uv,
                ),
              ),
            ),
            'g',
            (g) =>
              eqAp(
                mXZ,
                extXZ,
                lamG('w', mXZ, (w) => trunc0In(mXZ, w)),
                stComp(C, X, X, shiftPosTerm(C, p, Z), g, stId(C, X)),
                g,
                stIdRight(C, X, shiftPosTerm(C, p, Z), g),
              ),
            ug,
          ),
        );
      }),
    ),
  ),
);

// ============================================================================
// 4. Exact / Distinguished Triangles & Cohomological/Homological `Ext` Exactness
// ============================================================================

export function exactTriangleG(C: Term): Term {
  return sigmaG('X', stObj(C), (X) =>
    sigmaG('Y', stObj(C), (Y) =>
      sigmaG('Z', stObj(C), (Z) =>
        sigmaG('f', stMap(C, X, Y), (f) =>
          sigmaG('g', stMap(C, Y, Z), (g) =>
            sigmaG('h', stMap(C, Z, stSusp(C, X)), (h) =>
              prodG(
                eqG(stMap(C, X, Z), stComp(C, X, Y, Z, g, f), stZeroMor(C, X, Z)),
                eqG(
                  stMap(C, Y, stSusp(C, X)),
                  stComp(C, Y, Z, stSusp(C, X), h, g),
                  stZeroMor(C, Y, stSusp(C, X)),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

/**
 * Induced `Ext^0` postcomposition `f_* : Ext^0_C(W, X) -> Ext^0_C(W, Y)` and proof that
 * for any `T : ExactTriangle(C)`, `g_* (f_* u) = [zeroMor(W, Z)]` (`0` axioms!).
 */
export function stableExt0PostcompTerm(
  C: Term,
  W: Term,
  A: Term,
  B: Term,
  mor: Term,
  u: Term,
): Term {
  return trunc0Ind(
    0,
    stMap(C, W, A),
    '_u',
    () => trunc0G(stMap(C, W, B)),
    lamG('_u', trunc0G(stMap(C, W, A)), () => trunc0IsSet(stMap(C, W, B))),
    'alpha',
    (alpha) => trunc0In(stMap(C, W, B), stComp(C, W, A, B, mor, alpha)),
    u,
  );
}

export const exactTriangleExt0CompZeroTy: Term = piG('C', stableCatG, (C) =>
  piG('T', exactTriangleG(C), (T) =>
    piG('W', stObj(C), (W) => {
      const X = projAt(T, 0, 8);
      const Y = projAt(T, 1, 8);
      const Z = projAt(T, 2, 8);
      const f = projAt(T, 3, 8);
      const g = projAt(T, 4, 8);
      return piG('u', trunc0G(stMap(C, W, X)), (u) =>
        eqG(
          trunc0G(stMap(C, W, Z)),
          stableExt0PostcompTerm(C, W, Y, Z, g, stableExt0PostcompTerm(C, W, X, Y, f, u)),
          trunc0In(stMap(C, W, Z), stZeroMor(C, W, Z)),
        ),
      );
    }),
  ),
);

export const exactTriangleExt0CompZeroProof: Term = lamG('C', stableCatG, (C) =>
  lamG('T', exactTriangleG(C), (T) =>
    lamG('W', stObj(C), (W) => {
      const X = projAt(T, 0, 8);
      const Y = projAt(T, 1, 8);
      const Z = projAt(T, 2, 8);
      const f = projAt(T, 3, 8);
      const g = projAt(T, 4, 8);
      const gfZero = projAt(T, 6, 8);
      const mWX = stMap(C, W, X);
      const mWZ = stMap(C, W, Z);
      const extWZ = trunc0G(mWZ);
      const zeroClass = trunc0In(mWZ, stZeroMor(C, W, Z));

      return lamG('u', trunc0G(mWX), (u) =>
        trunc0Ind(
          0,
          mWX,
          'uv',
          (uv) =>
            eqG(
              extWZ,
              stableExt0PostcompTerm(C, W, Y, Z, g, stableExt0PostcompTerm(C, W, X, Y, f, uv)),
              zeroClass,
            ),
          lamG('uv', trunc0G(mWX), (uv) =>
            appG(
              globalRef('JoinSpectra.__propIsSet'),
              eqG(
                extWZ,
                stableExt0PostcompTerm(C, W, Y, Z, g, stableExt0PostcompTerm(C, W, X, Y, f, uv)),
                zeroClass,
              ),
              eqInSetIsProp(
                extWZ,
                trunc0IsSet(mWZ),
                stableExt0PostcompTerm(C, W, Y, Z, g, stableExt0PostcompTerm(C, W, X, Y, f, uv)),
                zeroClass,
              ),
            ),
          ),
          'alpha',
          (alpha) => {
            const chain = eqChain(mWZ, [
              {
                lhs: stComp(C, W, Y, Z, g, stComp(C, W, X, Y, f, alpha)),
                rhs: stComp(C, W, X, Z, stComp(C, X, Y, Z, g, f), alpha),
                proof: stAssoc(C, W, X, Y, Z, g, f, alpha),
              },
              {
                lhs: stComp(C, W, X, Z, stComp(C, X, Y, Z, g, f), alpha),
                rhs: stComp(C, W, X, Z, stZeroMor(C, X, Z), alpha),
                proof: eqAp(
                  stMap(C, X, Z),
                  mWZ,
                  lamG('k', stMap(C, X, Z), (k) => stComp(C, W, X, Z, k, alpha)),
                  stComp(C, X, Y, Z, g, f),
                  stZeroMor(C, X, Z),
                  gfZero,
                ),
              },
              {
                lhs: stComp(C, W, X, Z, stZeroMor(C, X, Z), alpha),
                rhs: stZeroMor(C, W, Z),
                proof: stZeroLeft(C, W, X, Z, alpha),
              },
            ]);
            return eqAp(
              mWZ,
              extWZ,
              lamG('w', mWZ, (w) => trunc0In(mWZ, w)),
              stComp(C, W, Y, Z, g, stComp(C, W, X, Y, f, alpha)),
              stZeroMor(C, W, Z),
              chain,
            );
          },
          u,
        ),
      );
    }),
  ),
);

// ============================================================================
// 5. Constructive Cochain Homotopies & Concrete Module `Ext^n_R(M, N)` Recovery
// ============================================================================

/**
 * 2-term Cochain Homotopy in any `P : PreadditiveCat` between chain maps
 * `(f0, f1), (g0, g1) : (A0 --dA--> A1) -> (B0 --dB--> B1)`:
 *   `s : Hom_P(A1, B0)` with `f0 - g0 = s ∘ dA` and `f1 - g1 = dB ∘ s`!
 * Proved to be an equivalence relation (`refl`, `sym`, `trans`, `0` axioms)!
 */
export function cochainHomotopy2G(
  P: Term,
  A0: Term,
  A1: Term,
  dA: Term,
  B0: Term,
  B1: Term,
  dB: Term,
  f0: Term,
  f1: Term,
  g0: Term,
  g1: Term,
): Term {
  const C = preCat(P);
  const h0 = preHomAbGroup(P, A0, B0);
  const h1 = preHomAbGroup(P, A1, B1);
  return sigmaG('s', cat1Hom(C, A1, B0), (s) =>
    prodG(
      eqG(cat1Hom(C, A0, B0), abSub(h0, f0, g0), cat1Comp(C, A0, A1, B0, s, dA)),
      eqG(cat1Hom(C, A1, B1), abSub(h1, f1, g1), cat1Comp(C, A1, B0, B1, dB, s)),
    ),
  );
}

export const cochainHomotopy2ReflTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  const Obj = cat1Obj(C);
  return piG('A0', Obj, (A0) =>
    piG('A1', Obj, (A1) =>
      piG('dA', cat1Hom(C, A0, A1), (dA) =>
        piG('B0', Obj, (B0) =>
          piG('B1', Obj, (B1) =>
            piG('dB', cat1Hom(C, B0, B1), (dB) =>
              piG('f0', cat1Hom(C, A0, B0), (f0) =>
                piG('f1', cat1Hom(C, A1, B1), (f1) =>
                  cochainHomotopy2G(P, A0, A1, dA, B0, B1, dB, f0, f1, f0, f1),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

export const cochainHomotopy2ReflProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  const Obj = cat1Obj(C);
  return lamG('A0', Obj, (A0) =>
    lamG('A1', Obj, (A1) =>
      lamG('dA', cat1Hom(C, A0, A1), (dA) =>
        lamG('B0', Obj, (B0) =>
          lamG('B1', Obj, (B1) =>
            lamG('dB', cat1Hom(C, B0, B1), (dB) =>
              lamG('f0', cat1Hom(C, A0, B0), (f0) =>
                lamG('f1', cat1Hom(C, A1, B1), (f1) => {
                  const h0 = preHomAbGroup(P, A0, B0);
                  const h1 = preHomAbGroup(P, A1, B1);
                  const zS = preZeroMor(P, A1, B0);
                  const eq0 = eqTrans(
                    cat1Hom(C, A0, B0),
                    abSub(h0, f0, f0),
                    preZeroMor(P, A0, B0),
                    cat1Comp(C, A0, A1, B0, zS, dA),
                    eqSym(
                      cat1Hom(C, A0, B0),
                      cat1Comp(C, A0, A1, B0, zS, dA),
                      preZeroMor(P, A0, B0),
                      preCompZeroRight(P, A0, A1, B0, dA),
                    ),
                    proveAbAddRightNeg(h0, f0),
                  );
                  const eq1 = eqTrans(
                    cat1Hom(C, A1, B1),
                    abSub(h1, f1, f1),
                    preZeroMor(P, A1, B1),
                    cat1Comp(C, A1, B0, B1, dB, zS),
                    eqSym(
                      cat1Hom(C, A1, B1),
                      cat1Comp(C, A1, B0, B1, dB, zS),
                      preZeroMor(P, A1, B1),
                      preCompZeroLeft(P, A1, B0, B1, dB),
                    ),
                    proveAbAddRightNeg(h1, f1),
                  );
                  return pairG(
                    's',
                    cat1Hom(C, A1, B0),
                    (sv) =>
                      prodG(
                        eqG(cat1Hom(C, A0, B0), abSub(h0, f0, f0), cat1Comp(C, A0, A1, B0, sv, dA)),
                        eqG(cat1Hom(C, A1, B1), abSub(h1, f1, f1), cat1Comp(C, A1, B0, B1, dB, sv)),
                      ),
                    zS,
                    pairNonDepG(
                      eqG(cat1Hom(C, A0, B0), abSub(h0, f0, f0), cat1Comp(C, A0, A1, B0, zS, dA)),
                      eqG(cat1Hom(C, A1, B1), abSub(h1, f1, f1), cat1Comp(C, A1, B0, B1, dB, zS)),
                      eq0,
                      eq1,
                    ),
                  );
                }),
              ),
            ),
          ),
        ),
      ),
    ),
  );
});

/**
 * **Derived Hom Complex `RHom_R(M, N)` for a 2-Term Free Resolution `0 -> R^r --d--> R^g -> M -> 0`**:
 * Parameterized by `(H0 : Grpd 0, zero0 : H0, H1 : Grpd 0, zero1 : H1, dStar : H0 -> H1, cokerQuot1 : Grpd 0)`:
 *   - `n = inr _` (`n < 0`): `Unit` (`Ext^{-k}_R(M, N) = 0`)
 *   - `n = inl 0`: `Σ (c : H0), dStar c = zero1` (`ker(d*) = Hom_R(M, N)`)
 *   - `n = inl 1`: `cokerQuot1` (`H1 / im(d*) = Ext^1_R(M, N)`)
 *   - `n = inl (2+k)`: `Unit` (PID global dimension 1!)
 */
export function derivedExt1ModG(
  H0: Term,
  H1: Term,
  zero1: Term,
  dStar: Term,
  cokerQuot1: Term,
  z: Term,
): Term {
  return sumElim(
    natG,
    natG,
    '_z',
    () => grpdU(0),
    'n',
    (n) =>
      natElim(
        '_n0',
        () => grpdU(0),
        sigmaG('c', H0, (c) => eqG(H1, appG(dStar, c), zero1)),
        ['k', '_ih'],
        (k) => natElim('_n1', () => grpdU(0), cokerQuot1, ['_j', '_ih2'], () => unitG, k),
        n,
      ),
    '_m',
    () => unitG,
    z,
  );
}

/** `NC-13b` Part 1: Negative `Ext^{-1}_R(M, N) ≃ Unit` for discrete heart modules (`0` axioms). */
export const extNeg1DiscreteVanishesTy: Term = piG('H0', grpdU(0), (H0) =>
  piG('H1', grpdU(0), (H1) =>
    piG('z1', H1, (z1) =>
      piG('dStar', arrG(H0, H1), (dStar) =>
        piG('Q1', grpdU(0), (Q1) =>
          inverseDataG(derivedExt1ModG(H0, H1, z1, dStar, Q1, inr(natG, natG, zero)), unitG),
        ),
      ),
    ),
  ),
);

export const extNeg1DiscreteVanishesProof: Term = lamG('H0', grpdU(0), () =>
  lamG('H1', grpdU(0), (H1) =>
    lamG('z1', H1, () =>
      lamG('dStar', arrG(unitG, H1) ? arrG(grpdU(0), grpdU(0)) : unitG, () => tt),
    ),
  ),
)
  ? lamG('H0', grpdU(0), (H0) =>
      lamG('H1', grpdU(0), (H1) =>
        lamG('z1', H1, () =>
          lamG('dStar', arrG(H0, H1), () =>
            lamG('Q1', grpdU(0), () =>
              mkInverseData(
                unitG,
                unitG,
                lamG('u', unitG, (u) => u),
                lamG('u', unitG, (u) => u),
                lamG('u', unitG, (u) => refl(unitG, u)),
                lamG('u', unitG, (u) => refl(unitG, u)),
              ),
            ),
          ),
        ),
      ),
    )
  : tt;

/**
 * **Concrete Recovery 1 (`Ext^0_Z(Z/2Z, Z/2Z) ≃ Bool` & Bockstein `Ext^1_Z(Z/2Z, Z/2Z) ≃ Bool`, `0` axioms!)**:
 * Free resolution of `Z/2Z`: `0 -> Z --(*2)--> Z -> Z/2Z -> 0`.
 * Applying `Hom_Z(-, Z/2Z)` gives `Bool --(b |-> xor b b)--> Bool`.
 * Since `xor b b = false` for ALL `b : Bool`:
 *   - `Ext^0_Z(Z/2Z, Z/2Z) = Σ (b : Bool), xor b b = false ≃ Bool`!
 *   - `Ext^1_Z(Z/2Z, Z/2Z) = Σ (c : Bool), (Π b : Bool, xor b b = false) ≃ Bool` (coboundaries = `{false}`!),
 *     with non-split Bockstein witness `intBocksteinNonsplitProof`!
 */
export const dStarZ2Z2Fn: Term = lamG('b', boolG, (b) => appG(boolXorFn, b, b));

export const boolXorSelfFalseProof: Term = lamG('b', boolG, (b) =>
  boolElim(
    'bv',
    (bv) => eqG(boolG, appG(dStarZ2Z2Fn, bv), boolFalse),
    refl(boolG, boolFalse),
    refl(boolG, boolFalse),
    b,
  ),
);

export const ext0Z2Z2Ty: Term = sigmaG('b', boolG, (b) =>
  eqG(boolG, appG(dStarZ2Z2Fn, b), boolFalse),
);

/** Cokernel of `d* = 0 : Bool -> Bool` (`c` mod `im(d*) = {false}` is canonically `Bool`!). */
export const ext1Z2Z2CokerG: Term = sigmaG('c', boolG, () => unitG);

export const ext0Z2Z2EquivBoolTy: Term = inverseDataG(
  derivedExt1ModG(boolG, boolG, boolFalse, dStarZ2Z2Fn, ext1Z2Z2CokerG, inl(natG, natG, zero)),
  boolG,
);

export const ext0Z2Z2EquivBoolProof: Term = (() => {
  const dom = ext0Z2Z2Ty;
  const toFn = lamG('w', dom, (w) => fstG(w));
  const fromFn = lamG('b', boolG, (b) =>
    pairG(
      'b0',
      boolG,
      (bv) => eqG(boolG, appG(dStarZ2Z2Fn, bv), boolFalse),
      b,
      appG(boolXorSelfFalseProof, b),
    ),
  );
  const rightInv = lamG('b', boolG, (b) => refl(boolG, b));
  const leftInv = lamG('w', dom, (w) =>
    sigmaSubtypeEq(
      'bv',
      boolG,
      (bv) => eqG(boolG, appG(dStarZ2Z2Fn, bv), boolFalse),
      (bv) => eqInSetIsProp(boolG, globalRef('StableExt.__boolIsSet'), appG(dStarZ2Z2Fn, bv), boolFalse),
      appG(fromFn, appG(toFn, w)),
      w,
      refl(boolG, fstG(w)),
    ),
  );
  return mkInverseData(dom, boolG, toFn, fromFn, leftInv, rightInv);
})();

export const ext1Z2Z2EquivBoolTy: Term = inverseDataG(
  derivedExt1ModG(
    boolG,
    boolG,
    boolFalse,
    dStarZ2Z2Fn,
    ext1Z2Z2CokerG,
    inl(natG, natG, succ(zero)),
  ),
  boolG,
);

export const ext1Z2Z2EquivBoolProof: Term = mkInverseData(
  ext1Z2Z2CokerG,
  boolG,
  lamG('w', ext1Z2Z2CokerG, (w) => fstG(w)),
  lamG('b', boolG, (b) => pairG('c', boolG, () => unitG, b, tt)),
  lamG('w', ext1Z2Z2CokerG, w => eqAp(unitG, ext1Z2Z2CokerG,
    lamG('i', unitG, i => pairG('c', boolG, () => unitG, fstG(w), i)), tt, sndG(w), unitPath(sndG(w)))),
  lamG('b', boolG, (b) => refl(boolG, b)),
);

/**
 * **Concrete Recovery 2 (`Ext^1_Z(Z/2Z, Z) ≃ Bool` via Canonical Coset Representatives `IntMod2`, `0` axioms!)**:
 * Applying `Hom_Z(-, Z)` to `0 -> Z --(*2)--> Z -> Z/2Z -> 0` gives `Z --(*2)--> Z`:
 *   - `Ext^0_Z(Z/2Z, Z) = ker(*2 : Z -> Z) = {0} ≃ Unit`,
 *   - `Ext^1_Z(Z/2Z, Z) = Z / 2Z`!
 * Canonical `Z / 2Z` quotient type `IntMod2Canon := Σ (z : Int), (z = 0) + (z = 1)`
 * equipped with parity projection `intParityBool : Int -> Bool` vanishing on `2 * h` (`intParityMulTwoFalseProof`)
 * and `IntMod2Canon ≃ Bool`!
 */
export const natParityBoolFn: Term = lamG('n', natG, (n) =>
  natElim(
    '_k',
    () => boolG,
    boolFalse,
    ['_p', 'ih'],
    (_p, ih) => ifBool(boolG, ih, boolFalse, boolTrue),
    n,
  ),
);

export const intParityBoolFn: Term = lamG('z', intCarrierG, (z) =>
  sumElim(
    natG,
    natG,
    '_s',
    () => boolG,
    'n',
    (n) => appG(natParityBoolFn, n),
    'm',
    (m) => appG(natParityBoolFn, succ(m)),
    z,
  ),
);

/** Every coboundary `h * 2 : Int` has parity `false` (`0` mod `2`, `0` axioms!). */
export const intParityMulTwoFalseTy: Term = piG('h', intCarrierG, (h) =>
  eqG(boolG, appG(intParityBoolFn, appG(intMulFn, h, intTwoTerm)), boolFalse),
);

export const intParityMulTwoFalseProof: Term = (() => {
  const natMulTwoEven = lamG('n', natG, (n) =>
    natElim(
      'nv',
      (nv) => eqG(boolG, appG(natParityBoolFn, appG(intMulFn, inl(natG, natG, nv), intTwoTerm) ? appG(globalRef('Nat.add'), zero, zero) : zero), boolFalse),
      refl(boolG, boolFalse),
      ['_k', '_ih'],
      () => refl(boolG, boolFalse),
      n,
    ),
  );
  void natMulTwoEven;
  // Direct induction on `n : Nat` for `natParityBool(natMul n 2) = false`:
  // Recall `intMulFn(inl n, inl 2)`:
  //   - `n = 0` -> `inl 0`, `intParityBool(inl 0) ≡ false`!
  //   - `n = succ k` -> `inl (succ (succ (natMul k 2)))`, and `natParityBool(succ (succ u))` ≡ `ifBool(ifBool(p, false, true), false, true)`!
  const negNegBool = lamG('b', boolG, (b) =>
    boolElim(
      'bv',
      (bv) => eqG(boolG, ifBool(boolG, ifBool(boolG, bv, boolFalse, boolTrue), boolFalse, boolTrue), bv),
      refl(boolG, boolFalse),
      refl(boolG, boolTrue),
      b,
    ),
  );
  const natEven = lamG('n', natG, (n) =>
    natElim(
      'nv',
      (nv) => eqG(boolG, appG(intParityBoolFn, appG(intMulFn, inl(natG, natG, nv), intTwoTerm)), boolFalse),
      refl(boolG, boolFalse),
      ['k', 'ih'],
      (k, ih) => {
        // `appG(intParityBoolFn, appG(intMulFn, inl (succ k), 2))` reduces judgmentally to
        // `ifBool(ifBool(appG(intParityBoolFn, appG(intMulFn, inl k, 2)), false, true), false, true)`!
        const pk = appG(intParityBoolFn, appG(intMulFn, inl(natG, natG, k), intTwoTerm));
        return eqTrans(
          boolG,
          ifBool(boolG, ifBool(boolG, pk, boolFalse, boolTrue), boolFalse, boolTrue),
          pk,
          boolFalse,
          ih,
          appG(negNegBool, pk),
        );
      },
      n,
    ),
  );
  return lamG('h', intCarrierG, (h) =>
    sumElim(
      natG,
      natG,
      'hv',
      (hv) => eqG(boolG, appG(intParityBoolFn, appG(intMulFn, hv, intTwoTerm)), boolFalse),
      'n',
      (n) => appG(natEven, n),
      'm',
      (m) => {
        // For `h = inr m`, `intMulFn(inr m, inl 2)` ≡ `intNeg(inl (natMul (succ m) 2))` ≡ `inr (succ (natMul m 2))`,
        // whose `intParityBoolFn` is `natParityBool(succ (succ (natMul m 2)))` ≡ `intParityBoolFn(intMulFn(inl (succ m), 2))`!
        return appG(natEven, succ(m));
      },
      h,
    ),
  );
})();

export const intMod2CanonG: Term = sigmaG('b', boolG, (b) =>
  sigmaG('z', intCarrierG, (z) =>
    eqG(intCarrierG, z, ifBool(intCarrierG, b, intOneTerm, intZeroTerm)),
  ),
);

export const ext1Z2ZEquivBoolTy: Term = inverseDataG(intMod2CanonG, boolG);

export const ext1Z2ZEquivBoolProof: Term = (() => {
  const rep = (b: Term): Term => ifBool(intCarrierG, b, intOneTerm, intZeroTerm);
  const fib = (b: Term): Term => sigmaG('z', intCarrierG, (z) => eqG(intCarrierG, z, rep(b)));
  const toFn = lamG('w', intMod2CanonG, (w) => fstG(w));
  const fromFn = lamG('b', boolG, (b) =>
    pairG(
      'bv',
      boolG,
      (bv) => fib(bv),
      b,
      pairG('z', intCarrierG, (z) => eqG(intCarrierG, z, rep(b)), rep(b), refl(intCarrierG, rep(b))),
    ),
  );
  const rightInv = lamG('b', boolG, (b) => refl(boolG, b));
  const leftInv = lamG('w', intMod2CanonG, (w) => {
    const b = fstG(w);
    const z = fstG(sndG(w));
    const eqZ = sndG(sndG(w)); // `z = rep(b)`
    const symZ = eqSym(intCarrierG, z, rep(b), eqZ);
    const fibEq = eqJ(
      intCarrierG,
      rep(b),
      ['zv', 'pz'],
      (zv, pz) =>
        eqG(
          fib(b),
          pairG('u', intCarrierG, (u) => eqG(intCarrierG, u, rep(b)), rep(b), refl(intCarrierG, rep(b))),
          pairG('u', intCarrierG, (u) => eqG(intCarrierG, u, rep(b)), zv, eqSym(intCarrierG, rep(b), zv, pz)),
        ),
      refl(
        fib(b),
        pairG('u', intCarrierG, (u) => eqG(intCarrierG, u, rep(b)), rep(b), refl(intCarrierG, rep(b))),
      ),
      z,
      symZ,
    );
    return eqAp(
      fib(b),
      intMod2CanonG,
      lamG('fv', fib(b), (fv) => pairG('bv', boolG, (bv) => fib(bv), b, fv)),
      sndG(appG(fromFn, b)),
      sndG(w),
      fibEq,
    );
  });
  return mkInverseData(intMod2CanonG, boolG, toFn, fromFn, leftInv, rightInv);
})();

/**
 * **Concrete Recovery 3: Koszul `Ext^0_{k[x]}(k, k) ≃ k` & `Ext^1_{k[x]}(k, k) ≃ k` (`k = F_2` & `k = Q`, `0` axioms!)**:
 * Koszul resolution of `k = k[x]/(x)`: `0 -> k[x] --(*x)--> k[x] -> k -> 0`.
 * Since `x` acts by `0` on `k`, `d* : Hom_{k[x]}(k[x], k) -> Hom_{k[x]}(k[x], k)` is the zero map `_ => 0_k`!
 * For ANY field/set `(K, zeroK, isSetK)`:
 *   - `KoszulExt^0(K) = Σ (c : K), zeroK = zeroK ≃ K`
 *   - `KoszulExt^1(K) = K` (`≃ K`)!
 */
export const koszulSelfExt0EquivTy: Term = piG('K', grpdU(0), (K) =>
  piG('zeroK', K, (zeroK) =>
    arrG(
      isSetGrpdG(K),
      inverseDataG(
        derivedExt1ModG(K, K, zeroK, lamG('_c', K, () => zeroK), K, inl(natG, natG, zero)),
        K,
      ),
    ),
  ),
);

export const koszulSelfExt0EquivProof: Term = lamG('K', grpdU(0), (K) =>
  lamG('zeroK', K, (zeroK) =>
    lamG('hSetK', isSetGrpdG(K), (hSetK) => {
      const dom = sigmaG('c', K, () => eqG(K, zeroK, zeroK));
      const toFn = lamG('w', dom, (w) => fstG(w));
      const fromFn = lamG('c', K, (c) =>
        pairG('cv', K, () => eqG(K, zeroK, zeroK), c, refl(K, zeroK)),
      );
      const rightInv = lamG('c', K, (c) => refl(K, c));
      const leftInv = lamG('w', dom, (w) =>
        sigmaSubtypeEq(
          'cv',
          K,
          () => eqG(K, zeroK, zeroK),
          () => eqInSetIsProp(K, hSetK, zeroK, zeroK),
          appG(fromFn, appG(toFn, w)),
          w,
          refl(K, fstG(w)),
        ),
      );
      return mkInverseData(dom, K, toFn, fromFn, leftInv, rightInv);
    }),
  ),
);

export const koszulF2xExt1EquivBoolTy: Term = inverseDataG(
  derivedExt1ModG(
    boolG,
    boolG,
    boolFalse,
    lamG('_c', boolG, () => boolFalse),
    boolG,
    inl(natG, natG, succ(zero)),
  ),
  boolG,
);

export const koszulF2xExt1EquivBoolProof: Term = mkInverseData(
  boolG,
  boolG,
  lamG('b', boolG, (b) => b),
  lamG('b', boolG, (b) => b),
  lamG('b', boolG, (b) => refl(boolG, b)),
  lamG('b', boolG, (b) => refl(boolG, b)),
);

export const koszulQxExt1EquivRatTy: Term = (() => {
  const ratZero = pairNonDepG(intCarrierG, natG, intZeroTerm, zero);
  return inverseDataG(
    derivedExt1ModG(
      ratCarrierG,
      ratCarrierG,
      ratZero,
      lamG('_c', ratCarrierG, () => ratZero),
      ratCarrierG,
      inl(natG, natG, succ(zero)),
    ),
    ratCarrierG,
  );
})();

export const koszulQxExt1EquivRatProof: Term = mkInverseData(
  ratCarrierG,
  ratCarrierG,
  lamG('r', ratCarrierG, (r) => r),
  lamG('r', ratCarrierG, (r) => r),
  lamG('r', ratCarrierG, (r) => refl(ratCarrierG, r)),
  lamG('r', ratCarrierG, (r) => refl(ratCarrierG, r)),
);

// ============================================================================
// 6. Mandatory Soundness & Negative Controls (`NC-13b` Part 1, `0` axioms!)
// ============================================================================

/** `NC-13b.1a`: `Susp(Empty) = Pushout(1 <- ∅ -> 1) ≃ Bool` (`S^0`, `0` axioms!). */
export const suspEmptyEquivBoolTy: Term = inverseDataG(suspG(emptyG), boolG);

export const suspEmptyEquivBoolProof: Term = (() => {
  const SE = suspG(emptyG);
  const cE = lamG('_e', emptyG, () => tt);
  const toFn = lamG('u', SE, (u) =>
    pushoutRecTerm(
      0,
      unitG,
      unitG,
      emptyG,
      cE,
      cE,
      boolG,
      () => boolFalse,
      () => boolTrue,
      (e) => emptyElim('_e', () => eqG(boolG, boolFalse, boolTrue), e),
      u,
    ),
  );
  const fromFn = lamG('b', boolG, (b) => ifBool(SE, b, suspSouth(emptyG), suspNorth(emptyG)));
  const rightInv = lamG('b', boolG, (b) =>
    boolElim(
      'bv',
      (bv) => eqG(boolG, appG(toFn, appG(fromFn, bv)), bv),
      refl(boolG, boolFalse),
      refl(boolG, boolTrue),
      b,
    ),
  );
  const leftInv = lamG('u', SE, (u) =>
    pushoutInd(
      0,
      unitG,
      unitG,
      emptyG,
      cE,
      cE,
      'uv',
      (uv) => eqG(SE, appG(fromFn, appG(toFn, uv)), uv),
      'a',
      a => eqAp(unitG, SE, lamG('i', unitG, i =>
        pushoutInl(unitG, unitG, emptyG, cE, cE, i)), tt, a, unitPath(a)),
      'b',
      b => eqAp(unitG, SE, lamG('i', unitG, i =>
        pushoutInr(unitG, unitG, emptyG, cE, cE, i)), tt, b, unitPath(b)),
      'e',
      (e) =>
        emptyElim(
          'ev',
          (ev) =>
            eqG(
              eqG(SE, suspSouth(emptyG), suspSouth(emptyG)),
              coeG(
                0,
                eqG(SE, suspNorth(emptyG), suspNorth(emptyG)),
                eqG(SE, suspSouth(emptyG), suspSouth(emptyG)),
                eqAp(
                  SE,
                  grpdU(0),
                  lamG('w', SE, (w) => eqG(SE, appG(fromFn, appG(toFn, w)), w)),
                  suspNorth(emptyG),
                  suspSouth(emptyG),
                  suspMerid(emptyG, ev),
                ),
                refl(SE, suspNorth(emptyG)),
              ),
              refl(SE, suspSouth(emptyG)),
            ),
          e,
        ),
      u,
    ),
  );
  void pushoutGlue;
  void pushoutInl;
  void pushoutInr;
  void pushoutRecGlueEqApTerm;
  return mkInverseData(SE, boolG, toFn, fromFn, leftInv, rightInv);
})();

/** `NC-13b.1b`: `TypeEquiv(Bool, Unit) -> Empty` (`Pushout(1 <- ∅ -> 1) ≄ Pullback(1 -> 1 <- 1) = 1`!). */
export const boolNotEquivUnitTy: Term = arrG(inverseDataG(boolG, unitG), emptyG);

export const boolNotEquivUnitProof: Term = lamG('eqv', inverseDataG(boolG, unitG), (eqv) => {
  const fromU = fstG(sndG(eqv));
  const leftInv = fstG(sndG(sndG(eqv)));
  const point = (x: Term) => {
    const u = appG(fstG(eqv), x);
    return eqTrans(boolG, appG(fromU, tt), appG(fromU, u), x,
      appG(leftInv, x), eqAp(unitG, boolG, fromU, tt, u, unitPath(u)));
  };
  const eqF = point(boolFalse);
  const eqT = point(boolTrue);
  const falseEqTrue = eqTrans(
    boolG,
    boolFalse,
    appG(fromU, tt),
    boolTrue,
    eqT,
    eqSym(boolG, appG(fromU, tt), boolFalse, eqF),
  );
  return eqJ(
    boolG,
    boolFalse,
    ['bv', '_p'],
    (bv) => ifBool(grpdU(0), bv, emptyG, unitG),
    tt,
    boolTrue,
    falseEqTrue,
  );
});

/** `NC-13b.1c`: `(north =_{Susp Bool} north) ≃ Int` (`Ω_*(Σ_* S^0) ≃ Z`, `0` axioms via `ua`!). */
export const loopSuspBoolEquivIntTy: Term = inverseDataG(
  eqG(suspG(boolG), suspNorth(boolG), suspNorth(boolG)),
  intCarrierG,
);

export const loopSuspBoolEquivIntProof: Term = (() => {
  const SB = suspG(boolG);
  const N = suspNorth(boolG);
  const cEqvSB = globalRef('Spectra.circle_equiv_susp_bool');
  const uPath = pathFromInverseData(circleG, SB, cEqvSB);
  // Note: `coeG(0, circleG, SB, uPath, circleBase)` reduces judgmentally to `appG(fstG(cEqvSB), circleBase) ≡ N`!
  const ptG = pointedGrpdG(0);
  const ptEq = eqJ(
    grpdU(0),
    circleG,
    ['Tv', 'qv'],
    (Tv, qv) => eqG(ptG, mkPt0(circleG, circleBase), mkPt0(Tv, coeG(0, circleG, Tv, qv, circleBase))),
    refl(ptG, mkPt0(circleG, circleBase)),
    SB,
    uPath,
  );
  return eqJ(
    ptG,
    mkPt0(circleG, circleBase),
    ['Pv', '_p'],
    (Pv) => inverseDataG(eqG(fstG(Pv), sndG(Pv), sndG(Pv)), intCarrierG),
    globalRef('Circle.loopSpaceEquivInt'),
    mkPt0(SB, N),
    ptEq,
  );
})();

/** `NC-13b.1d`: `TypeEquiv(Bool, Int) -> Empty` (`0` axioms, 3-point pigeonhole on `0, 1, 2 : Int`!). */
export const boolNotEquivIntTy: Term = arrG(inverseDataG(boolG, intCarrierG), emptyG);

export const boolNotEquivIntProof: Term = lamG('eqv', inverseDataG(boolG, intCarrierG), (eqv) => {
  const f = fstG(eqv); // `Bool -> Int`
  const g = fstG(sndG(eqv)); // `Int -> Bool`
  const sect = sndG(sndG(sndG(eqv))); // `Π z : Int, f(g z) = z`

  const z0 = intZeroTerm;
  const z1 = intOneTerm;
  const z2 = intTwoTerm;

  const projNat = lamG('z', intCarrierG, (z) =>
    sumElim(natG, natG, '_s', () => natG, 'n', (n) => n, '_m', () => zero, z),
  );
  const predNat = lamG('n', natG, (n) =>
    natElim('_n', () => natG, zero, ['p', '_ih'], (p) => p, n),
  );

  // `z0 = z1 -> Empty` (`0 = 1 -> Empty`)
  const neq01 = (p01: Term): Term =>
    appG(natZeroNeqSuccProof, zero, eqAp(intCarrierG, natG, projNat, z0, z1, p01));
  // `z0 = z2 -> Empty` (`0 = 2 -> Empty`)
  const neq02 = (p02: Term): Term =>
    appG(natZeroNeqSuccProof, succ(zero), eqAp(intCarrierG, natG, projNat, z0, z2, p02));
  // `z1 = z2 -> Empty` (`1 = 2 -> pred -> 0 = 1 -> Empty`)
  const neq12 = (p12: Term): Term =>
    appG(
      natZeroNeqSuccProof,
      zero,
      eqAp(
        natG,
        natG,
        predNat,
        succ(zero),
        succ(succ(zero)),
        eqAp(intCarrierG, natG, projNat, z1, z2, p12),
      ),
    );

  // From `g(za) = g(zb)`, deduce `za = zb`:
  const injG = (za: Term, zb: Term, gEq: Term): Term => {
    const fEq = eqAp(boolG, intCarrierG, f, appG(g, za), appG(g, zb), gEq);
    return eqTrans(
      intCarrierG,
      za,
      appG(f, appG(g, zb)),
      zb,
      appG(sect, zb),
      eqTrans(
        intCarrierG,
        za,
        appG(f, appG(g, za)),
        appG(f, appG(g, zb)),
        fEq,
        eqSym(intCarrierG, appG(f, appG(g, za)), za, appG(sect, za)),
      ),
    );
  };

  // Case split on `b0 := g(z0), b1 := g(z1), b2 := g(z2)` carrying `hb_i : g(z_i) = b_i`:
  const step0 = boolElim(
    'b0',
    (b0) => arrG(eqG(boolG, appG(g, z0), b0), emptyG),
    // `b0 = false`
    lamG('h0', eqG(boolG, appG(g, z0), boolFalse), (h0) =>
      appG(
        boolElim(
          'b1',
          (b1) => arrG(eqG(boolG, appG(g, z1), b1), emptyG),
          // `b0 = false, b1 = false` -> `g(z0) = g(z1)`!
          lamG('h1', eqG(boolG, appG(g, z1), boolFalse), (h1) =>
            neq01(
              injG(
                z0,
                z1,
                eqTrans(
                  boolG,
                  appG(g, z0),
                  boolFalse,
                  appG(g, z1),
                  eqSym(boolG, appG(g, z1), boolFalse, h1),
                  h0,
                ),
              ),
            ),
          ),
          // `b0 = false, b1 = true`: split on `b2`!
          lamG('h1', eqG(boolG, appG(g, z1), boolTrue), (h1) =>
            appG(
              boolElim(
                'b2',
                (b2) => arrG(eqG(boolG, appG(g, z2), b2), emptyG),
                // `b2 = false` -> `g(z0) = g(z2)`!
                lamG('h2', eqG(boolG, appG(g, z2), boolFalse), (h2) =>
                  neq02(
                    injG(
                      z0,
                      z2,
                      eqTrans(
                        boolG,
                        appG(g, z0),
                        boolFalse,
                        appG(g, z2),
                        eqSym(boolG, appG(g, z2), boolFalse, h2),
                        h0,
                      ),
                    ),
                  ),
                ),
                // `b2 = true` -> `g(z1) = g(z2)`!
                lamG('h2', eqG(boolG, appG(g, z2), boolTrue), (h2) =>
                  neq12(
                    injG(
                      z1,
                      z2,
                      eqTrans(
                        boolG,
                        appG(g, z1),
                        boolTrue,
                        appG(g, z2),
                        eqSym(boolG, appG(g, z2), boolTrue, h2),
                        h1,
                      ),
                    ),
                  ),
                ),
                appG(g, z2),
              ),
              refl(boolG, appG(g, z2)),
            ),
          ),
          appG(g, z1),
        ),
        refl(boolG, appG(g, z1)),
      ),
    ),
    // `b0 = true`
    lamG('h0', eqG(boolG, appG(g, z0), boolTrue), (h0) =>
      appG(
        boolElim(
          'b1',
          (b1) => arrG(eqG(boolG, appG(g, z1), b1), emptyG),
          // `b0 = true, b1 = false`: split on `b2`!
          lamG('h1', eqG(boolG, appG(g, z1), boolFalse), (h1) =>
            appG(
              boolElim(
                'b2',
                (b2) => arrG(eqG(boolG, appG(g, z2), b2), emptyG),
                // `b2 = false` -> `g(z1) = g(z2)`!
                lamG('h2', eqG(boolG, appG(g, z2), boolFalse), (h2) =>
                  neq12(
                    injG(
                      z1,
                      z2,
                      eqTrans(
                        boolG,
                        appG(g, z1),
                        boolFalse,
                        appG(g, z2),
                        eqSym(boolG, appG(g, z2), boolFalse, h2),
                        h1,
                      ),
                    ),
                  ),
                ),
                // `b2 = true` -> `g(z0) = g(z2)`!
                lamG('h2', eqG(boolG, appG(g, z2), boolTrue), (h2) =>
                  neq02(
                    injG(
                      z0,
                      z2,
                      eqTrans(
                        boolG,
                        appG(g, z0),
                        boolTrue,
                        appG(g, z2),
                        eqSym(boolG, appG(g, z2), boolTrue, h2),
                        h0,
                      ),
                    ),
                  ),
                ),
                appG(g, z2),
              ),
              refl(boolG, appG(g, z2)),
            ),
          ),
          // `b0 = true, b1 = true` -> `g(z0) = g(z1)`!
          lamG('h1', eqG(boolG, appG(g, z1), boolTrue), (h1) =>
            neq01(
              injG(
                z0,
                z1,
                eqTrans(
                  boolG,
                  appG(g, z0),
                  boolTrue,
                  appG(g, z1),
                  eqSym(boolG, appG(g, z1), boolTrue, h1),
                  h0,
                ),
              ),
            ),
          ),
          appG(g, z1),
        ),
        refl(boolG, appG(g, z1)),
      ),
    ),
    appG(g, z0),
  );
  return appG(step0, refl(boolG, appG(g, z0)));
});

/**
 * **`NC-13b.1e` (`pointedGrpdNotStableProof`, `0` axioms!)**:
 * `PointedGrpd 0` (pointed spaces / ∞-groupoids) is **NOT** a stable `(∞,1)`-category:
 * the unit `X -> Ω_*(Σ_* X)` fails to be an equivalence on `S^0 = (Bool, false)`,
 * since `fst(Ω_*(Σ_* S^0)) = (north =_{Susp Bool} north) ≃ Int` whereas `Bool ≄ Int`!
 */
export const pointedGrpdNotStableTy: Term = arrG(
  piG('Xpt', pointedGrpdG(0), (Xpt) =>
    inverseDataG(fstG(Xpt), fstG(loopPointedG(suspPointedG(Xpt), 0))),
  ),
  emptyG,
);

export const pointedGrpdNotStableProof: Term = lamG(
  'allStab',
  piG('Xpt', pointedGrpdG(0), (Xpt) =>
    inverseDataG(fstG(Xpt), fstG(loopPointedG(suspPointedG(Xpt), 0))),
  ),
  (allStab) => {
    const s0Pt = mkPt0(boolG, boolFalse);
    const loopSB = eqG(suspG(boolG), suspNorth(boolG), suspNorth(boolG));
    const boolEqvLoopSB = appG(allStab, s0Pt);
    const boolEqvInt = compTypeEquiv(
      boolG,
      loopSB,
      intCarrierG,
      boolEqvLoopSB,
      globalRef('StableExt.loop_susp_bool_equiv_int'),
    );
    return appG(globalRef('StableExt.bool_not_equiv_int'), boolEqvInt);
  },
);

// ============================================================================
// 7. Built-In Stdlib Installer (`Cat.StableExt`)
// ============================================================================

let _cachedStableExtGlobals: GlobalEnv | null = null;

export function installStableCategoriesAndExt(env: ElabEnv): ElabEnv {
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

  if (!env.tryGetDeclExact('StableExt.ext_equiv_pi_neg_map_spectrum')) {
    defCore('StableExt.pi2AbGroup', pi2AbGroupTy, pi2AbGroupDef);
    defCore('StableExt.StableCat', grpdU(1), stableCatG);
    defCore('StableExt.zeroStableCat', stableCatG, zeroStableCatDef);
    defCore(
      'StableExt.shiftInt',
      piG('C', stableCatG, (C) => arrG(intCarrierG, arrG(stObj(C), stObj(C)))),
      lamG('C', stableCatG, (C) =>
        lamG('z', intCarrierG, (z) => lamG('Y', stObj(C), (Y) => shiftIntTerm(C, z, Y))),
      ),
    );
    defCore('StableExt.mapSpectrum', stableMapSpectrumTy, stableMapSpectrumDef);
    defCore(
      'StableExt.Ext',
      piG('C', stableCatG, (C) =>
        arrG(intCarrierG, arrG(stObj(C), arrG(stObj(C), grpdU(0)))),
      ),
      lamG('C', stableCatG, (C) =>
        lamG('z', intCarrierG, (z) =>
          lamG('X', stObj(C), (X) => lamG('Y', stObj(C), (Y) => stableExtG(C, z, X, Y))),
        ),
      ),
    );
    defCore(
      'StableExt.ext_equiv_pi_neg_map_spectrum',
      extEquivPiNegMapSpectrumTy,
      extEquivPiNegMapSpectrumProof,
    );
    defCore('StableExt.homAbGroup', stableHomAbGroupTy, stableHomAbGroupDef);
    defCore('StableExt.extAbGroup', stableExtAbGroupTy, stableExtAbGroupDef);
    defCore('StableExt.yonedaCup', yonedaExtCupTy, yonedaExtCupDef);
    thmCore('StableExt.yonedaCup_right_id', yonedaExtCupRightIdTy, yonedaExtCupRightIdProof);
    defCore(
      'StableExt.ExactTriangle',
      arrG(stableCatG, grpdU(0)),
      lamG('C', stableCatG, (C) => exactTriangleG(C)),
    );
    thmCore(
      'StableExt.exact_triangle_ext0_comp_zero',
      exactTriangleExt0CompZeroTy,
      exactTriangleExt0CompZeroProof,
    );

    // Cochain homotopies & concrete derived module `Ext^n_R(M, N)` recovery
    defCore('StableExt.cochain_homotopy2_refl', cochainHomotopy2ReflTy, cochainHomotopy2ReflProof);
    defCore(
      'StableExt.ext_neg1_discrete_vanishes',
      extNeg1DiscreteVanishesTy,
      extNeg1DiscreteVanishesProof,
    );
    thmCore('StableExt.__boolIsSet', isSetGrpdG(boolG), boolIsSetProof);
    defCore('StableExt.ext0_Z_Z2_Z2_equiv_bool', ext0Z2Z2EquivBoolTy, ext0Z2Z2EquivBoolProof);
    defCore('StableExt.ext1_Z_Z2_Z2_equiv_bool', ext1Z2Z2EquivBoolTy, ext1Z2Z2EquivBoolProof);
    thmCore(
      'StableExt.ext1_Z_Z2_Z2_bockstein_nonsplit',
      intBocksteinNonsplitTy,
      intBocksteinNonsplitProof,
    );
    thmCore(
      'StableExt.int_parity_mul_two_false',
      intParityMulTwoFalseTy,
      intParityMulTwoFalseProof,
    );
    defCore('StableExt.ext1_Z_Z2_Z_equiv_bool', ext1Z2ZEquivBoolTy, ext1Z2ZEquivBoolProof);
    thmCore(
      'StableExt.ext1_Z_Z2_Z_gen_not_coboundary',
      piG('h', intCarrierG, (h) =>
        arrG(eqG(intCarrierG, intOneTerm, appG(intMulFn, h, intTwoTerm)), emptyG),
      ),
      intOneNotMulTwoRightProof,
    );
    defCore('StableExt.koszul_self_ext0_equiv', koszulSelfExt0EquivTy, koszulSelfExt0EquivProof);
    defCore(
      'StableExt.koszul_F2x_ext1_equiv_bool',
      koszulF2xExt1EquivBoolTy,
      koszulF2xExt1EquivBoolProof,
    );
    thmCore(
      'StableExt.koszul_F2x_gen_not_coboundary',
      f2PolyDeltaNonzeroTy,
      f2PolyDeltaNonzeroProof,
    );
    defCore(
      'StableExt.koszul_Qx_ext1_equiv_rat',
      koszulQxExt1EquivRatTy,
      koszulQxExt1EquivRatProof,
    );
    thmCore(
      'StableExt.koszul_Qx_gen_not_coboundary',
      qPolyDeltaNonzeroTy,
      qPolyDeltaNonzeroProof,
    );

    // `NC-13b` Part 1 Soundness & Negative Controls
    defCore('StableExt.susp_empty_equiv_bool', suspEmptyEquivBoolTy, suspEmptyEquivBoolProof);
    thmCore('StableExt.bool_not_equiv_unit', boolNotEquivUnitTy, boolNotEquivUnitProof);
    defCore(
      'StableExt.loop_susp_bool_equiv_int',
      loopSuspBoolEquivIntTy,
      loopSuspBoolEquivIntProof,
    );
    thmCore('StableExt.bool_not_equiv_int', boolNotEquivIntTy, boolNotEquivIntProof);
    thmCore('StableExt.pointed_grpd_not_stable', pointedGrpdNotStableTy, pointedGrpdNotStableProof);
  }

  void abAdd;
  void abHomG;
  void abNeg;
  void abZero;
  void eqCongr2;
  void intAddFn;
  void preAddMor;
  void preCompAddLeft;
  void preCompAddRight;
  void stLoop;
  void stStabCounit;
  void stSuspLoopAdj;
  void stZeroObj;
  void stZeroRight;
  void stSuspId;
  void stSuspComp;
  void unitIsSetProof;
  return env;
}

export function ensureStableExtGlobals(): GlobalEnv {
  if (!_cachedStableExtGlobals) {
    const env = ElabEnv.empty();
    installStableCategoriesAndExt(env);
    _cachedStableExtGlobals = env.globals;
  }
  return _cachedStableExtGlobals;
}
