/**
 * Phase G2 Standard Library: Cubical Types via Mixed-Variance Dependent Hom (`homdc`),
 * Intrinsic `CubeFaceCode(p, n)` (`{L, R, *}^n`), `SemiCubeCat1`, Horizontal & Vertical
 * Square Pasting, Iterated Lax/Gray Arrow Cubes, and Groupoidal Kan `hcomp2` Open-Box
 * Filling vs. Directed Open-Box Non-Fillability (`NC-11a`)
 * (`endash/src/stdlib/cubical_and_gray_cubes.ts`).
 *
 * Zero new kernel AST tags (`0 LOC` TCB delta) and zero axioms (`axiomsUsed.size === 0`).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolFalse,
  boolG,
  boolTrue,
  cartCat,
  catAsTerm,
  catCart,
  catLax,
  catVar,
  circleBase,
  circleG,
  circleLoop,
  compCell,
  compFun,
  constFun,
  curryCartFun,
  emptyExFalso,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  fapp0,
  fappCell,
  fibreCat,
  fstFun,
  fstG,
  funCat,
  funTypeGrpd,
  globalRef,
  grpdU,
  homCat,
  idCell,
  idFun,
  inl,
  inr,
  lamFun,
  lamG,
  natElim,
  natG,
  natLit,
  objGrpd,
  opCat,
  pairG,
  pairNonDepG,
  piG,
  postcompFun,
  precompFun,
  prodCat,
  prodG,
  prodPairFun,
  refl,
  sigmaG,
  sndFun,
  sndG,
  strictCatU,
  succ,
  sumElim,
  sumG,
  termFun,
  terminalCat,
  tt,
  unitG,
  walkingArrowCat,
  walkingArrowOne,
  walkingArrowSeg,
  walkingArrowZero,
  zero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { cat1G, mkCat1 } from './cat1_additive';
import { walkingArrowHom10EmptyProof } from './eckmann_hilton_gray';

// ============================================================================
// 1. Intrinsic `{L, R, *}^n` Face Codes `CubeFaceCode(p, n) : Grpd 0`
// ============================================================================

/**
 * `cubeFaceFamFn : Nat -> Nat -> Grpd 0` (`(n, p) |-> CubeFaceCode(p, n)`):
 * Uses `Bool` (`false = L`, `true = R`) to unify the two endpoint choices cleanly:
 *   - `C(0, 0) = Unit` (`cubeNil`)
 *   - `C(succ p', 0) = Empty`
 *   - `C(0, succ n') = Bool × C(0, n')` (`(side, rest)`)
 *   - `C(succ p', succ n') = Sum (Bool × C(succ p', n')) (C(p', n'))`
 *     (`inl (side, rest)` = fix endpoint `side ∈ {L, R}`, `inr rest` = `*` keep!)
 */
export const cubeFaceFamFn: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    () => arrG(natG, grpdU(0)),
    lamG('p', natG, (p) =>
      natElim('np', () => grpdU(0), unitG, ['_pp', '_'], () => emptyG, p),
    ),
    ['_nPred', 'recN'],
    (_nPred, recN) =>
      lamG('p', natG, (p) =>
        natElim(
          'np',
          () => grpdU(0),
          prodG(boolG, appG(recN, zero)),
          ['pPred', '_'],
          (pPred) => sumG(prodG(boolG, appG(recN, succ(pPred))), appG(recN, pPred)),
          p,
        ),
      ),
    n,
  ),
);

export const cubeFaceCodeG = (p: Term, n: Term): Term =>
  appG(globalRef('Cubical.__faceFam'), n, p);

export const cubeFaceHomFn: Term = lamG('p', natG, (p) =>
  lamG('n', natG, (n) => cubeFaceCodeG(p, n)),
);

export const cubeNil: Term = tt;

/** Fix the new top coordinate to `side : Bool` (`false = L`, `true = R`). */
export const cubeFixFn: Term = lamG('side', boolG, (side) =>
  lamG('p', natG, (p) =>
    lamG('n', natG, (n) =>
      natElim(
        'np',
        (vp) => arrG(cubeFaceCodeG(vp, n), cubeFaceCodeG(vp, succ(n))),
        lamG('f0', cubeFaceCodeG(zero, n), (f0) =>
          pairNonDepG(boolG, cubeFaceCodeG(zero, n), side, f0),
        ),
        ['pPred', '_'],
        (pPred) => {
          const innerTy = cubeFaceCodeG(succ(pPred), n);
          const fixTy = prodG(boolG, innerTy);
          const keepTy = cubeFaceCodeG(pPred, n);
          return lamG('fS', innerTy, (fS) =>
            inl(fixTy, keepTy, pairNonDepG(boolG, innerTy, side, fS)),
          );
        },
        p,
      ),
    ),
  ),
);

export const cubeFix = (side: Term, p: Term, n: Term, f: Term): Term =>
  appG(globalRef('Cubical.cubeFix'), side, p, n, f);

export const cubeLeft = (p: Term, n: Term, f: Term): Term => cubeFix(boolFalse, p, n, f);
export const cubeRight = (p: Term, n: Term, f: Term): Term => cubeFix(boolTrue, p, n, f);

/** Keep `*` on the new top coordinate (`CubeFaceCode(p, n) -> CubeFaceCode(succ p, succ n)`). */
export const cubeKeepFn: Term = lamG('p', natG, (p) =>
  lamG('n', natG, (n) => {
    const fixTy = prodG(boolG, cubeFaceCodeG(succ(p), n));
    const keepTy = cubeFaceCodeG(p, n);
    return lamG('f', keepTy, (f) => inr(fixTy, keepTy, f));
  }),
);

export const cubeKeep = (p: Term, n: Term, f: Term): Term =>
  appG(globalRef('Cubical.cubeKeep'), p, n, f);

/** All-`*` identity word `cubeId(n) : CubeFaceCode(n, n)`. */
export const cubeIdFn: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) => cubeFaceCodeG(vn, vn),
    cubeNil,
    ['nPred', 'ih'],
    (nPred, ih) => cubeKeep(nPred, nPred, ih),
    n,
  ),
);

export const cubeId = (n: Term): Term => appG(globalRef('Cubical.cubeId'), n);

/** Elementary cubical coface `cubeCoface(side, n, i) : CubeFaceCode(n, succ n)`. */
export const cubeCofaceFn: Term = lamG('side', boolG, (side) =>
  lamG('n', natG, (n) =>
    appG(
      natElim(
        'nn',
        (vn) => arrG(natG, cubeFaceCodeG(vn, succ(vn))),
        lamG('_i', natG, () => cubeFix(side, zero, zero, cubeNil)),
        ['nPred', 'recN'],
        (nPred, recN) =>
          lamG('i', natG, (i) =>
            natElim(
              'ni',
              () => cubeFaceCodeG(succ(nPred), succ(succ(nPred))),
              cubeFix(side, succ(nPred), succ(nPred), cubeId(succ(nPred))),
              ['iPred', '_'],
              (iPred) => cubeKeep(nPred, succ(nPred), appG(recN, iPred)),
              i,
            ),
          ),
        n,
      ),
    ),
  ),
);

export const cubeCoface = (side: Term, n: Term, i: Term): Term =>
  appG(globalRef('Cubical.cubeCoface'), side, n, i);

/**
 * Structural substitution `cubeCompByNFn : Π (n p q : Nat), C(q, n) -> C(p, q) -> C(p, n)`:
 * Substitutes `f` into the `*` slots of `g` while passing fixed `{L, R}` coordinates through!
 */
export const cubeCompByNFn: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) =>
      piG('p', natG, (p) =>
        piG('q', natG, (q) =>
          arrG(cubeFaceCodeG(q, vn), arrG(cubeFaceCodeG(p, q), cubeFaceCodeG(p, vn))),
        ),
      ),
    // `n = 0`:
    lamG('p', natG, (p) =>
      lamG('q', natG, (q) =>
        natElim(
          'nq0',
          (vq) => arrG(cubeFaceCodeG(vq, zero), arrG(cubeFaceCodeG(p, vq), cubeFaceCodeG(p, zero))),
          lamG('_g', unitG, () =>
            natElim(
              'np0',
              (vp) => arrG(cubeFaceCodeG(vp, zero), cubeFaceCodeG(vp, zero)),
              lamG('_f', unitG, () => tt),
              ['pp', '_'],
              (pp) => lamG('fE', emptyG, (fE) => emptyExFalso(cubeFaceCodeG(succ(pp), zero), fE)),
              p,
            ),
          ),
          ['qp', '_'],
          (qp) =>
            lamG('gE', emptyG, (gE) =>
              lamG('_f', cubeFaceCodeG(p, succ(qp)), () => emptyExFalso(cubeFaceCodeG(p, zero), gE)),
            ),
          q,
        ),
      ),
    ),
    // `n = succ nPred`:
    ['nPred', 'ih'],
    (nPred, ih) =>
      lamG('p', natG, (p) =>
        lamG('q', natG, (q) =>
          natElim(
            'nqS',
            (vq) =>
              arrG(
                cubeFaceCodeG(vq, succ(nPred)),
                arrG(cubeFaceCodeG(p, vq), cubeFaceCodeG(p, succ(nPred))),
              ),
            // `q = 0`: `g = (side, gRest) : Bool × C(0, nPred)`
            lamG('g0', prodG(boolG, cubeFaceCodeG(zero, nPred)), (g0) =>
              natElim(
                'npS0',
                (vp) => arrG(cubeFaceCodeG(vp, zero), cubeFaceCodeG(vp, succ(nPred))),
                lamG('_f0', unitG, () =>
                  pairNonDepG(
                    boolG,
                    cubeFaceCodeG(zero, nPred),
                    fstG(g0),
                    appG(ih, zero, zero, sndG(g0), tt),
                  ),
                ),
                ['pp', '_'],
                (pp) =>
                  lamG('fE', emptyG, (fE) =>
                    emptyExFalso(cubeFaceCodeG(succ(pp), succ(nPred)), fE),
                  ),
                p,
              ),
            ),
            // `q = succ qPred`: `g : Sum (Bool × C(succ qPred, nPred)) (C(qPred, nPred))`
            ['qPred', '_'],
            (qPred) => {
              const gFixTy = prodG(boolG, cubeFaceCodeG(succ(qPred), nPred));
              const gKeepTy = cubeFaceCodeG(qPred, nPred);
              return lamG('gS', sumG(gFixTy, gKeepTy), (gS) =>
                lamG('f', cubeFaceCodeG(p, succ(qPred)), (f) =>
                  sumElim(
                    gFixTy,
                    gKeepTy,
                    '_sg',
                    () => cubeFaceCodeG(p, succ(nPred)),
                    'gFix',
                    (gFix) =>
                      cubeFix(
                        fstG(gFix),
                        p,
                        nPred,
                        appG(ih, p, succ(qPred), sndG(gFix), f),
                      ),
                    'gKeep',
                    (gKeep) =>
                      appG(
                        natElim(
                          'npSK',
                          (vp) =>
                            arrG(cubeFaceCodeG(vp, succ(qPred)), cubeFaceCodeG(vp, succ(nPred))),
                          lamG('f0', prodG(boolG, cubeFaceCodeG(zero, qPred)), (f0) =>
                            pairNonDepG(
                              boolG,
                              cubeFaceCodeG(zero, nPred),
                              fstG(f0),
                              appG(ih, zero, qPred, gKeep, sndG(f0)),
                            ),
                          ),
                          ['pPred', '_'],
                          (pPred) => {
                            const fFixTy = prodG(boolG, cubeFaceCodeG(succ(pPred), qPred));
                            const fKeepTy = cubeFaceCodeG(pPred, qPred);
                            const outFixTy = prodG(boolG, cubeFaceCodeG(succ(pPred), nPred));
                            const outKeepTy = cubeFaceCodeG(pPred, nPred);
                            return lamG('fS', sumG(fFixTy, fKeepTy), (fS) =>
                              sumElim(
                                fFixTy,
                                fKeepTy,
                                '_sf',
                                () => sumG(outFixTy, outKeepTy),
                                'fFix',
                                (fFix) =>
                                  inl(
                                    outFixTy,
                                    outKeepTy,
                                    pairNonDepG(
                                      boolG,
                                      cubeFaceCodeG(succ(pPred), nPred),
                                      fstG(fFix),
                                      appG(ih, succ(pPred), qPred, gKeep, sndG(fFix)),
                                    ),
                                  ),
                                'fKeep',
                                (fKeep) =>
                                  inr(outFixTy, outKeepTy, appG(ih, pPred, qPred, gKeep, fKeep)),
                                fS,
                              ),
                            );
                          },
                          p,
                        ),
                        f,
                      ),
                    gS,
                  ),
                ),
              );
            },
            q,
          ),
        ),
      ),
    n,
  ),
);

export const cubeCompCat1Fn: Term = lamG('p', natG, (p) =>
  lamG('q', natG, (q) =>
    lamG('n', natG, (n) => appG(globalRef('Cubical.__cubeCompByN'), n, p, q)),
  ),
);

export const cubeComp = (p: Term, q: Term, n: Term, g: Term, f: Term): Term =>
  appG(globalRef('Cubical.__cubeCompByN'), n, p, q, g, f);

/** Left identity theorem for `CubeFaceCode` (note: `Prod` has judgmental Surjective Pairing η in `endash`!). */
export const cubeIdLeftByNProof: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) =>
      piG('p', natG, (p) =>
        piG('f', cubeFaceCodeG(p, vn), (f) =>
          eqG(cubeFaceCodeG(p, vn), cubeComp(p, vn, vn, cubeId(vn), f), f),
        ),
      ),
    lamG('p', natG, (p) =>
      natElim(
        'np0',
        (vp) =>
          piG('f', cubeFaceCodeG(vp, zero), (f) =>
            eqG(cubeFaceCodeG(vp, zero), cubeComp(vp, zero, zero, cubeNil, f), f),
          ),
        lamG('_f', unitG, () => refl(unitG, tt)),
        ['pp', '_'],
        (pp) =>
          lamG('fE', emptyG, (fE) =>
            emptyExFalso(
              eqG(cubeFaceCodeG(succ(pp), zero), cubeComp(succ(pp), zero, zero, cubeNil, fE), fE),
              fE,
            ),
          ),
        p,
      ),
    ),
    ['nPred', 'ih'],
    (nPred, ih) =>
      lamG('p', natG, (p) =>
        natElim(
          'npS',
          (vp) =>
            piG('f', cubeFaceCodeG(vp, succ(nPred)), (f) =>
              eqG(cubeFaceCodeG(vp, succ(nPred)), cubeComp(vp, succ(nPred), succ(nPred), cubeId(succ(nPred)), f), f),
            ),
          lamG('f0', prodG(boolG, cubeFaceCodeG(zero, nPred)), (f0) =>
            eqAp(
              cubeFaceCodeG(zero, nPred),
              prodG(boolG, cubeFaceCodeG(zero, nPred)),
              lamG('r', cubeFaceCodeG(zero, nPred), (r) =>
                pairNonDepG(boolG, cubeFaceCodeG(zero, nPred), fstG(f0), r),
              ),
              cubeComp(zero, nPred, nPred, cubeId(nPred), sndG(f0)),
              sndG(f0),
              appG(ih, zero, sndG(f0)),
            ),
          ),
          ['pPred', '_'],
          (pPred) => {
            const innerS = cubeFaceCodeG(succ(pPred), nPred);
            const fixTy = prodG(boolG, innerS);
            const keepTy = cubeFaceCodeG(pPred, nPred);
            const sumTy = sumG(fixTy, keepTy);
            return lamG('fS', sumTy, (fS) =>
              sumElim(
                fixTy,
                keepTy,
                'vf',
                (vf) =>
                  eqG(sumTy, cubeComp(succ(pPred), succ(nPred), succ(nPred), cubeId(succ(nPred)), vf), vf),
                'fFix',
                (fFix) =>
                  eqAp(
                    innerS,
                    sumTy,
                    lamG('u', innerS, (u) =>
                      inl(fixTy, keepTy, pairNonDepG(boolG, innerS, fstG(fFix), u)),
                    ),
                    cubeComp(succ(pPred), nPred, nPred, cubeId(nPred), sndG(fFix)),
                    sndG(fFix),
                    appG(ih, succ(pPred), sndG(fFix)),
                  ),
                'fKeep',
                (fKeep) =>
                  eqAp(
                    keepTy,
                    sumTy,
                    lamG('v', keepTy, (v) => inr(fixTy, keepTy, v)),
                    cubeComp(pPred, nPred, nPred, cubeId(nPred), fKeep),
                    fKeep,
                    appG(ih, pPred, fKeep),
                  ),
                fS,
              ),
            );
          },
          p,
        ),
      ),
    n,
  ),
);

export const cubeIdLeftCat1Proof: Term = lamG('p', natG, (p) =>
  lamG('n', natG, (n) => appG(cubeIdLeftByNProof, n, p)),
);

/** Right identity theorem for `CubeFaceCode`. */
export const cubeIdRightByNProof: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) =>
      piG('q', natG, (q) =>
        piG('g', cubeFaceCodeG(q, vn), (g) =>
          eqG(cubeFaceCodeG(q, vn), cubeComp(q, q, vn, g, cubeId(q)), g),
        ),
      ),
    lamG('q', natG, (q) =>
      natElim(
        'nq0',
        (vq) =>
          piG('g', cubeFaceCodeG(vq, zero), (g) =>
            eqG(cubeFaceCodeG(vq, zero), cubeComp(vq, vq, zero, g, cubeId(vq)), g),
          ),
        lamG('_g', unitG, () => refl(unitG, tt)),
        ['qp', '_'],
        (qp) =>
          lamG('gE', emptyG, (gE) =>
            emptyExFalso(
              eqG(cubeFaceCodeG(succ(qp), zero), cubeComp(succ(qp), succ(qp), zero, gE, cubeId(succ(qp))), gE),
              gE,
            ),
          ),
        q,
      ),
    ),
    ['nPred', 'ih'],
    (nPred, ih) =>
      lamG('q', natG, (q) =>
        natElim(
          'nqS',
          (vq) =>
            piG('g', cubeFaceCodeG(vq, succ(nPred)), (g) =>
              eqG(cubeFaceCodeG(vq, succ(nPred)), cubeComp(vq, vq, succ(nPred), g, cubeId(vq)), g),
            ),
          lamG('g0', prodG(boolG, cubeFaceCodeG(zero, nPred)), (g0) =>
            eqAp(
              cubeFaceCodeG(zero, nPred),
              prodG(boolG, cubeFaceCodeG(zero, nPred)),
              lamG('r', cubeFaceCodeG(zero, nPred), (r) =>
                pairNonDepG(boolG, cubeFaceCodeG(zero, nPred), fstG(g0), r),
              ),
              cubeComp(zero, zero, nPred, sndG(g0), tt),
              sndG(g0),
              appG(ih, zero, sndG(g0)),
            ),
          ),
          ['qPred', '_'],
          (qPred) => {
            const innerS = cubeFaceCodeG(succ(qPred), nPred);
            const fixTy = prodG(boolG, innerS);
            const keepTy = cubeFaceCodeG(qPred, nPred);
            const sumTy = sumG(fixTy, keepTy);
            return lamG('gS', sumTy, (gS) =>
              sumElim(
                fixTy,
                keepTy,
                'vg',
                (vg) => eqG(sumTy, cubeComp(succ(qPred), succ(qPred), succ(nPred), vg, cubeId(succ(qPred))), vg),
                'gFix',
                (gFix) =>
                  eqAp(
                    innerS,
                    sumTy,
                    lamG('u', innerS, (u) =>
                      inl(fixTy, keepTy, pairNonDepG(boolG, innerS, fstG(gFix), u)),
                    ),
                    cubeComp(succ(qPred), succ(qPred), nPred, sndG(gFix), cubeId(succ(qPred))),
                    sndG(gFix),
                    appG(ih, succ(qPred), sndG(gFix)),
                  ),
                'gKeep',
                (gKeep) =>
                  eqAp(
                    keepTy,
                    sumTy,
                    lamG('v', keepTy, (v) => inr(fixTy, keepTy, v)),
                    cubeComp(qPred, qPred, nPred, gKeep, cubeId(qPred)),
                    gKeep,
                    appG(ih, qPred, gKeep),
                  ),
                gS,
              ),
            );
          },
          q,
        ),
      ),
    n,
  ),
);

export const cubeIdRightCat1Proof: Term = lamG('q', natG, (q) =>
  lamG('n', natG, (n) => appG(cubeIdRightByNProof, n, q)),
);

/** Associativity theorem for `CubeFaceCode`. */
export const cubeAssocByNProof: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) =>
      piG('p', natG, (p) =>
        piG('q', natG, (q) =>
          piG('r', natG, (r) =>
            piG('h', cubeFaceCodeG(r, vn), (h) =>
              piG('g', cubeFaceCodeG(q, r), (g) =>
                piG('f', cubeFaceCodeG(p, q), (f) =>
                  eqG(
                    cubeFaceCodeG(p, vn),
                    cubeComp(p, r, vn, h, cubeComp(p, q, r, g, f)),
                    cubeComp(p, q, vn, cubeComp(q, r, vn, h, g), f),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    // `n = 0`:
    lamG('p', natG, (p) =>
      lamG('q', natG, (q) =>
        lamG('r', natG, (r) =>
          natElim(
            'nr0',
            (vr) =>
              piG('h', cubeFaceCodeG(vr, zero), (h) =>
                piG('g', cubeFaceCodeG(q, vr), (g) =>
                  piG('f', cubeFaceCodeG(p, q), (f) =>
                    eqG(
                      cubeFaceCodeG(p, zero),
                      cubeComp(p, vr, zero, h, cubeComp(p, q, vr, g, f)),
                      cubeComp(p, q, zero, cubeComp(q, vr, zero, h, g), f),
                    ),
                  ),
                ),
              ),
            lamG('h0', unitG, (h0) =>
              natElim(
                'nq00',
                (vq) =>
                  piG('g', cubeFaceCodeG(vq, zero), (g) =>
                    piG('f', cubeFaceCodeG(p, vq), (f) =>
                      eqG(
                        cubeFaceCodeG(p, zero),
                        cubeComp(p, zero, zero, h0, cubeComp(p, vq, zero, g, f)),
                        cubeComp(p, vq, zero, cubeComp(vq, zero, zero, h0, g), f),
                      ),
                    ),
                  ),
                lamG('g0', unitG, (g0) =>
                  natElim(
                    'np00',
                    (vp) =>
                      piG('f', cubeFaceCodeG(vp, zero), (f) =>
                        eqG(
                          cubeFaceCodeG(vp, zero),
                          cubeComp(vp, zero, zero, h0, cubeComp(vp, zero, zero, g0, f)),
                          cubeComp(vp, zero, zero, cubeComp(zero, zero, zero, h0, g0), f),
                        ),
                      ),
                    lamG('_f0', unitG, () => refl(unitG, tt)),
                    ['pp', '_'],
                    (pp) =>
                      lamG('fE', emptyG, (fE) =>
                        emptyExFalso(
                          eqG(
                            cubeFaceCodeG(succ(pp), zero),
                            cubeComp(succ(pp), zero, zero, h0, cubeComp(succ(pp), zero, zero, g0, fE)),
                            cubeComp(succ(pp), zero, zero, cubeComp(zero, zero, zero, h0, g0), fE),
                          ),
                          fE,
                        ),
                      ),
                    p,
                  ),
                ),
                ['qp', '_'],
                (qp) =>
                  lamG('gE', emptyG, (gE) =>
                    lamG('f', cubeFaceCodeG(p, succ(qp)), (f) =>
                      emptyExFalso(
                        eqG(
                          cubeFaceCodeG(p, zero),
                          cubeComp(p, zero, zero, h0, cubeComp(p, succ(qp), zero, gE, f)),
                          cubeComp(p, succ(qp), zero, cubeComp(succ(qp), zero, zero, h0, gE), f),
                        ),
                        gE,
                      ),
                    ),
                  ),
                q,
              ),
            ),
            ['rp', '_'],
            (rp) =>
              lamG('hE', emptyG, (hE) =>
                lamG('g', cubeFaceCodeG(q, succ(rp)), (g) =>
                  lamG('f', cubeFaceCodeG(p, q), (f) =>
                    emptyExFalso(
                      eqG(
                        cubeFaceCodeG(p, zero),
                        cubeComp(p, succ(rp), zero, hE, cubeComp(p, q, succ(rp), g, f)),
                        cubeComp(p, q, zero, cubeComp(q, succ(rp), zero, hE, g), f),
                      ),
                      hE,
                    ),
                  ),
                ),
              ),
            r,
          ),
        ),
      ),
    ),
    // `n = succ nPred`:
    ['nPred', 'ih'],
    (nPred, ih) =>
      lamG('p', natG, (p) =>
        lamG('q', natG, (q) =>
          lamG('r', natG, (r) =>
            natElim(
              'nrS',
              (vr) =>
                piG('h', cubeFaceCodeG(vr, succ(nPred)), (h) =>
                  piG('g', cubeFaceCodeG(q, vr), (g) =>
                    piG('f', cubeFaceCodeG(p, q), (f) =>
                      eqG(
                        cubeFaceCodeG(p, succ(nPred)),
                        cubeComp(p, vr, succ(nPred), h, cubeComp(p, q, vr, g, f)),
                        cubeComp(p, q, succ(nPred), cubeComp(q, vr, succ(nPred), h, g), f),
                      ),
                    ),
                  ),
                ),
              // `r = 0`: `h0 = (sideH, hRest)`
              lamG('h0', prodG(boolG, cubeFaceCodeG(zero, nPred)), (h0) =>
                natElim(
                  'nqS0',
                  (vq) =>
                    piG('g', cubeFaceCodeG(vq, zero), (g) =>
                      piG('f', cubeFaceCodeG(p, vq), (f) =>
                        eqG(
                          cubeFaceCodeG(p, succ(nPred)),
                          cubeComp(p, zero, succ(nPred), h0, cubeComp(p, vq, zero, g, f)),
                          cubeComp(p, vq, succ(nPred), cubeComp(vq, zero, succ(nPred), h0, g), f),
                        ),
                      ),
                    ),
                  lamG('g0', unitG, (g0) =>
                    natElim(
                      'npS00',
                      (vp) =>
                        piG('f', cubeFaceCodeG(vp, zero), (f) =>
                          eqG(
                            cubeFaceCodeG(vp, succ(nPred)),
                            cubeComp(vp, zero, succ(nPred), h0, cubeComp(vp, zero, zero, g0, f)),
                            cubeComp(vp, zero, succ(nPred), cubeComp(zero, zero, succ(nPred), h0, g0), f),
                          ),
                        ),
                      lamG('f0', unitG, (f0) =>
                        eqAp(
                          cubeFaceCodeG(zero, nPred),
                          prodG(boolG, cubeFaceCodeG(zero, nPred)),
                          lamG('u', cubeFaceCodeG(zero, nPred), (u) =>
                            pairNonDepG(boolG, cubeFaceCodeG(zero, nPred), fstG(h0), u),
                          ),
                          cubeComp(zero, zero, nPred, sndG(h0), tt),
                          cubeComp(zero, zero, nPred, cubeComp(zero, zero, nPred, sndG(h0), tt), tt),
                          appG(ih, zero, zero, zero, sndG(h0), g0, f0),
                        ),
                      ),
                      ['pp', '_'],
                      (pp) =>
                        lamG('fE', emptyG, (fE) =>
                          emptyExFalso(
                            eqG(
                              cubeFaceCodeG(succ(pp), succ(nPred)),
                              cubeComp(succ(pp), zero, succ(nPred), h0, cubeComp(succ(pp), zero, zero, g0, fE)),
                              cubeComp(succ(pp), zero, succ(nPred), cubeComp(zero, zero, succ(nPred), h0, g0), fE),
                            ),
                            fE,
                          ),
                        ),
                      p,
                    ),
                  ),
                  ['qp', '_'],
                  (qp) =>
                    lamG('gE', emptyG, (gE) =>
                      lamG('f', cubeFaceCodeG(p, succ(qp)), (f) =>
                        emptyExFalso(
                          eqG(
                            cubeFaceCodeG(p, succ(nPred)),
                            cubeComp(p, zero, succ(nPred), h0, cubeComp(p, succ(qp), zero, gE, f)),
                            cubeComp(p, succ(qp), succ(nPred), cubeComp(succ(qp), zero, succ(nPred), h0, gE), f),
                          ),
                          gE,
                        ),
                      ),
                    ),
                  q,
                ),
              ),
              // `r = succ rPred`:
              ['rPred', '_'],
              (rPred) => {
                const hFixTy = prodG(boolG, cubeFaceCodeG(succ(rPred), nPred));
                const hKeepTy = cubeFaceCodeG(rPred, nPred);
                return lamG('hS', sumG(hFixTy, hKeepTy), (hS) =>
                  sumElim(
                    hFixTy,
                    hKeepTy,
                    'vh',
                    (vh) =>
                      piG('g', cubeFaceCodeG(q, succ(rPred)), (g) =>
                        piG('f', cubeFaceCodeG(p, q), (f) =>
                          eqG(
                            cubeFaceCodeG(p, succ(nPred)),
                            cubeComp(p, succ(rPred), succ(nPred), vh, cubeComp(p, q, succ(rPred), g, f)),
                            cubeComp(p, q, succ(nPred), cubeComp(q, succ(rPred), succ(nPred), vh, g), f),
                          ),
                        ),
                      ),
                    // `h = inl hFix`:
                    'hFix',
                    (hFix) =>
                      natElim(
                        'nqHFix',
                        (vq) =>
                          piG('g', cubeFaceCodeG(vq, succ(rPred)), (g) =>
                            piG('f', cubeFaceCodeG(p, vq), (f) =>
                              eqG(
                                cubeFaceCodeG(p, succ(nPred)),
                                cubeComp(p, succ(rPred), succ(nPred), inl(hFixTy, hKeepTy, hFix), cubeComp(p, vq, succ(rPred), g, f)),
                                cubeComp(p, vq, succ(nPred), cubeComp(vq, succ(rPred), succ(nPred), inl(hFixTy, hKeepTy, hFix), g), f),
                              ),
                            ),
                          ),
                        lamG('g0', prodG(boolG, cubeFaceCodeG(zero, rPred)), (g0) =>
                          natElim(
                            'npHFix0',
                            (vp) =>
                              piG('f', cubeFaceCodeG(vp, zero), (f) =>
                                eqG(
                                  cubeFaceCodeG(vp, succ(nPred)),
                                  cubeComp(vp, succ(rPred), succ(nPred), inl(hFixTy, hKeepTy, hFix), cubeComp(vp, zero, succ(rPred), g0, f)),
                                  cubeComp(vp, zero, succ(nPred), cubeComp(zero, succ(rPred), succ(nPred), inl(hFixTy, hKeepTy, hFix), g0), f),
                                ),
                              ),
                            lamG('f0', unitG, (f0) =>
                              eqAp(
                                cubeFaceCodeG(zero, nPred),
                                prodG(boolG, cubeFaceCodeG(zero, nPred)),
                                lamG('u', cubeFaceCodeG(zero, nPred), (u) =>
                                  pairNonDepG(boolG, cubeFaceCodeG(zero, nPred), fstG(hFix), u),
                                ),
                                cubeComp(zero, succ(rPred), nPred, sndG(hFix), cubeComp(zero, zero, succ(rPred), g0, f0)),
                                cubeComp(zero, zero, nPred, cubeComp(zero, succ(rPred), nPred, sndG(hFix), g0), f0),
                                appG(ih, zero, zero, succ(rPred), sndG(hFix), g0, f0),
                              ),
                            ),
                            ['pp', '_'],
                            (pp) =>
                              lamG('fE', emptyG, (fE) =>
                                emptyExFalso(
                                  eqG(
                                    cubeFaceCodeG(succ(pp), succ(nPred)),
                                    cubeComp(succ(pp), succ(rPred), succ(nPred), inl(hFixTy, hKeepTy, hFix), cubeComp(succ(pp), zero, succ(rPred), g0, fE)),
                                    cubeComp(succ(pp), zero, succ(nPred), cubeComp(zero, succ(rPred), succ(nPred), inl(hFixTy, hKeepTy, hFix), g0), fE),
                                  ),
                                  fE,
                                ),
                              ),
                            p,
                          ),
                        ),
                        ['qPred', '_'],
                        (qPred) =>
                          lamG('g', cubeFaceCodeG(succ(qPred), succ(rPred)), (g) =>
                            lamG('f', cubeFaceCodeG(p, succ(qPred)), (f) =>
                              eqAp(
                                cubeFaceCodeG(p, nPred),
                                cubeFaceCodeG(p, succ(nPred)),
                                lamG('u', cubeFaceCodeG(p, nPred), (u) =>
                                  cubeFix(fstG(hFix), p, nPred, u),
                                ),
                                cubeComp(p, succ(rPred), nPred, sndG(hFix), cubeComp(p, succ(qPred), succ(rPred), g, f)),
                                cubeComp(p, succ(qPred), nPred, cubeComp(succ(qPred), succ(rPred), nPred, sndG(hFix), g), f),
                                appG(ih, p, succ(qPred), succ(rPred), sndG(hFix), g, f),
                              ),
                            ),
                          ),
                        q,
                      ),
                    // `h = inr hKeep`:
                    'hKeep',
                    (hKeep) =>
                      natElim(
                        'nqHKeep',
                        (vq) =>
                          piG('g', cubeFaceCodeG(vq, succ(rPred)), (g) =>
                            piG('f', cubeFaceCodeG(p, vq), (f) =>
                              eqG(
                                cubeFaceCodeG(p, succ(nPred)),
                                cubeComp(p, succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), cubeComp(p, vq, succ(rPred), g, f)),
                                cubeComp(p, vq, succ(nPred), cubeComp(vq, succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), g), f),
                              ),
                            ),
                          ),
                        lamG('g0', prodG(boolG, cubeFaceCodeG(zero, rPred)), (g0) =>
                          natElim(
                            'npHKeep0',
                            (vp) =>
                              piG('f', cubeFaceCodeG(vp, zero), (f) =>
                                eqG(
                                  cubeFaceCodeG(vp, succ(nPred)),
                                  cubeComp(vp, succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), cubeComp(vp, zero, succ(rPred), g0, f)),
                                  cubeComp(vp, zero, succ(nPred), cubeComp(zero, succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), g0), f),
                                ),
                              ),
                            lamG('f0', unitG, (f0) =>
                              eqAp(
                                cubeFaceCodeG(zero, nPred),
                                prodG(boolG, cubeFaceCodeG(zero, nPred)),
                                lamG('u', cubeFaceCodeG(zero, nPred), (u) =>
                                  pairNonDepG(boolG, cubeFaceCodeG(zero, nPred), fstG(g0), u),
                                ),
                                cubeComp(zero, rPred, nPred, hKeep, cubeComp(zero, zero, rPred, sndG(g0), tt)),
                                cubeComp(zero, zero, nPred, cubeComp(zero, rPred, nPred, hKeep, sndG(g0)), tt),
                                appG(ih, zero, zero, rPred, hKeep, sndG(g0), f0),
                              ),
                            ),
                            ['pp', '_'],
                            (pp) =>
                              lamG('fE', emptyG, (fE) =>
                                emptyExFalso(
                                  eqG(
                                    cubeFaceCodeG(succ(pp), succ(nPred)),
                                    cubeComp(succ(pp), succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), cubeComp(succ(pp), zero, succ(rPred), g0, fE)),
                                    cubeComp(succ(pp), zero, succ(nPred), cubeComp(zero, succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), g0), fE),
                                  ),
                                  fE,
                                ),
                              ),
                            p,
                          ),
                        ),
                        ['qPred', '_'],
                        (qPred) => {
                          const gFixTy = prodG(boolG, cubeFaceCodeG(succ(qPred), rPred));
                          const gKeepTy = cubeFaceCodeG(qPred, rPred);
                          return lamG('gS', sumG(gFixTy, gKeepTy), (gS) =>
                            sumElim(
                              gFixTy,
                              gKeepTy,
                              'vg',
                              (vg) =>
                                piG('f', cubeFaceCodeG(p, succ(qPred)), (f) =>
                                  eqG(
                                    cubeFaceCodeG(p, succ(nPred)),
                                    cubeComp(p, succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), cubeComp(p, succ(qPred), succ(rPred), vg, f)),
                                    cubeComp(p, succ(qPred), succ(nPred), cubeComp(succ(qPred), succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), vg), f),
                                  ),
                                ),
                              // `g = inl gFix`:
                              'gFix',
                              (gFix) =>
                                natElim(
                                  'npGFix',
                                  (vp) =>
                                    piG('f', cubeFaceCodeG(vp, succ(qPred)), (f) =>
                                      eqG(
                                        cubeFaceCodeG(vp, succ(nPred)),
                                        cubeComp(vp, succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), cubeComp(vp, succ(qPred), succ(rPred), inl(gFixTy, gKeepTy, gFix), f)),
                                        cubeComp(vp, succ(qPred), succ(nPred), cubeComp(succ(qPred), succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), inl(gFixTy, gKeepTy, gFix)), f),
                                      ),
                                    ),
                                  lamG('f0', cubeFaceCodeG(zero, succ(qPred)), (f0) =>
                                    eqAp(
                                      cubeFaceCodeG(zero, nPred),
                                      prodG(boolG, cubeFaceCodeG(zero, nPred)),
                                      lamG('u', cubeFaceCodeG(zero, nPred), (u) =>
                                        pairNonDepG(boolG, cubeFaceCodeG(zero, nPred), fstG(gFix), u),
                                      ),
                                      cubeComp(zero, rPred, nPred, hKeep, cubeComp(zero, succ(qPred), rPred, sndG(gFix), f0)),
                                      cubeComp(zero, succ(qPred), nPred, cubeComp(succ(qPred), rPred, nPred, hKeep, sndG(gFix)), f0),
                                      appG(ih, zero, succ(qPred), rPred, hKeep, sndG(gFix), f0),
                                    ),
                                  ),
                                  ['pPred', '_'],
                                  (pPred) => {
                                    const innerOut = cubeFaceCodeG(succ(pPred), nPred);
                                    const outFixTy = prodG(boolG, innerOut);
                                    const outKeepTy = cubeFaceCodeG(pPred, nPred);
                                    return lamG('fS', cubeFaceCodeG(succ(pPred), succ(qPred)), (fS) =>
                                      eqAp(
                                        innerOut,
                                        sumG(outFixTy, outKeepTy),
                                        lamG('u', innerOut, (u) =>
                                          inl(outFixTy, outKeepTy, pairNonDepG(boolG, innerOut, fstG(gFix), u)),
                                        ),
                                        cubeComp(succ(pPred), rPred, nPred, hKeep, cubeComp(succ(pPred), succ(qPred), rPred, sndG(gFix), fS)),
                                        cubeComp(succ(pPred), succ(qPred), nPred, cubeComp(succ(qPred), rPred, nPred, hKeep, sndG(gFix)), fS),
                                        appG(ih, succ(pPred), succ(qPred), rPred, hKeep, sndG(gFix), fS),
                                      ),
                                    );
                                  },
                                  p,
                                ),
                              // `g = inr gKeep`:
                              'gKeep',
                              (gKeep) =>
                                natElim(
                                  'npGKeep',
                                  (vp) =>
                                    piG('f', cubeFaceCodeG(vp, succ(qPred)), (f) =>
                                      eqG(
                                        cubeFaceCodeG(vp, succ(nPred)),
                                        cubeComp(vp, succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), cubeComp(vp, succ(qPred), succ(rPred), inr(gFixTy, gKeepTy, gKeep), f)),
                                        cubeComp(vp, succ(qPred), succ(nPred), cubeComp(succ(qPred), succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), inr(gFixTy, gKeepTy, gKeep)), f),
                                      ),
                                    ),
                                  lamG('f0', prodG(boolG, cubeFaceCodeG(zero, qPred)), (f0) =>
                                    eqAp(
                                      cubeFaceCodeG(zero, nPred),
                                      prodG(boolG, cubeFaceCodeG(zero, nPred)),
                                      lamG('u', cubeFaceCodeG(zero, nPred), (u) =>
                                        pairNonDepG(boolG, cubeFaceCodeG(zero, nPred), fstG(f0), u),
                                      ),
                                      cubeComp(zero, rPred, nPred, hKeep, cubeComp(zero, qPred, rPred, gKeep, sndG(f0))),
                                      cubeComp(zero, qPred, nPred, cubeComp(qPred, rPred, nPred, hKeep, gKeep), sndG(f0)),
                                      appG(ih, zero, qPred, rPred, hKeep, gKeep, sndG(f0)),
                                    ),
                                  ),
                                  ['pPred', '_'],
                                  (pPred) => {
                                    const fFixTy = prodG(boolG, cubeFaceCodeG(succ(pPred), qPred));
                                    const fKeepTy = cubeFaceCodeG(pPred, qPred);
                                    const innerOut = cubeFaceCodeG(succ(pPred), nPred);
                                    const outFixTy = prodG(boolG, innerOut);
                                    const outKeepTy = cubeFaceCodeG(pPred, nPred);
                                    return lamG('fS', sumG(fFixTy, fKeepTy), (fS) =>
                                      sumElim(
                                        fFixTy,
                                        fKeepTy,
                                        'vf',
                                        (vf) =>
                                          eqG(
                                            sumG(outFixTy, outKeepTy),
                                            cubeComp(succ(pPred), succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), cubeComp(succ(pPred), succ(qPred), succ(rPred), inr(gFixTy, gKeepTy, gKeep), vf)),
                                            cubeComp(succ(pPred), succ(qPred), succ(nPred), cubeComp(succ(qPred), succ(rPred), succ(nPred), inr(hFixTy, hKeepTy, hKeep), inr(gFixTy, gKeepTy, gKeep)), vf),
                                          ),
                                        'fFix',
                                        (fFix) =>
                                          eqAp(
                                            innerOut,
                                            sumG(outFixTy, outKeepTy),
                                            lamG('u', innerOut, (u) =>
                                              inl(outFixTy, outKeepTy, pairNonDepG(boolG, innerOut, fstG(fFix), u)),
                                            ),
                                            cubeComp(succ(pPred), rPred, nPred, hKeep, cubeComp(succ(pPred), qPred, rPred, gKeep, sndG(fFix))),
                                            cubeComp(succ(pPred), qPred, nPred, cubeComp(qPred, rPred, nPred, hKeep, gKeep), sndG(fFix)),
                                            appG(ih, succ(pPred), qPred, rPred, hKeep, gKeep, sndG(fFix)),
                                          ),
                                        'fKeep',
                                        (fKeep) =>
                                          eqAp(
                                            outKeepTy,
                                            sumG(outFixTy, outKeepTy),
                                            lamG('v', outKeepTy, (v) => inr(outFixTy, outKeepTy, v)),
                                            cubeComp(pPred, rPred, nPred, hKeep, cubeComp(pPred, qPred, rPred, gKeep, fKeep)),
                                            cubeComp(pPred, qPred, nPred, cubeComp(qPred, rPred, nPred, hKeep, gKeep), fKeep),
                                            appG(ih, pPred, qPred, rPred, hKeep, gKeep, fKeep),
                                          ),
                                        fS,
                                      ),
                                    );
                                  },
                                  p,
                                ),
                              gS,
                            ),
                          );
                        },
                        q,
                      ),
                    hS,
                  ),
                );
              },
              r,
            ),
          ),
        ),
      ),
    n,
  ),
);

export const cubeAssocCat1Proof: Term = lamG('p', natG, (p) =>
  lamG('q', natG, (q) =>
    lamG('r', natG, (r) =>
      lamG('n', natG, (n) => appG(cubeAssocByNProof, n, p, q, r)),
    ),
  ),
);

/** Augmented Semi-Cube Category `SemiCubeCat1 : Cat1` (`Obj = Nat`, `Hom = CubeFaceCode`). */
export const semiCubeCat1Body: Term = mkCat1(
  natG,
  globalRef('Cubical.FaceCode'),
  globalRef('Cubical.cubeId'),
  globalRef('Cubical.cubeComp'),
  globalRef('Cubical.cubeIdLeft'),
  globalRef('Cubical.cubeIdRight'),
  globalRef('Cubical.cubeAssoc'),
);

export const semiCubeCat1: Term = globalRef('Cubical.SemiCubeCat1');

// ============================================================================
// 2. Mixed-Variance Cubical Dependent Hom (`homdc`) & Square Pasting (`0` Axioms!)
// ============================================================================

/**
 * Curried Cartesian Hom bifunctor `homCurriedCartFun(level, C) : Functor(Op(C), Cart(C, CatCart(level)))`
 * sending `x1 |-> (x2 |-> Hom_C(x1, x2))`!
 */
export function homCurriedCartFun(level: number, C: CatTerm): Term {
  const uncurried = lamFun('pr', prodCat(opCat(C), C), catCart(level), (pr) =>
    catAsTerm(homCat(C, fstG(pr), sndG(pr))),
  );
  return curryCartFun(opCat(C), C, catCart(level), uncurried);
}

/**
 * General mixed-variance **Cubical Dependent Hom** (`homdcCat`, `emdash3_2_cubical_dependent_hom.lp`):
 * Given `E : Functor(Op(K1), Cart(K2, CatCart(level)))`, `u : Obj(E[x1][x2])`, `v : Obj(E[y1][y2])`,
 * `a : Hom_K1(x1, y1)`, and `b : Hom_K2(x2, y2)`, forms the cross-fibre Hom category:
 *   `homdcCat(E, u, v, a, b) := Hom_{E[x1][y2]}( E[x1][b](u) , (E[a^op]_{y2})(v) )`!
 */
export function homdcCat(
  level: number,
  K1: CatTerm,
  K2: CatTerm,
  E: Term,
  x1: Term,
  y1: Term,
  x2: Term,
  y2: Term,
  u: Term,
  v: Term,
  a: Term,
  b: Term,
): CatTerm {
  const cartK2 = cartCat(K2, catCart(level));
  const Ex1 = fapp0(opCat(K1), cartK2, E, x1);
  const Ey1 = fapp0(opCat(K1), cartK2, E, y1);
  const crossCat = fibreCat(level, K2, Ex1, y2);

  // Source: `E[x1][b](u) : Obj(E[x1][y2])`
  const Ex1_b = fappCell(K2, catCart(level), Ex1, x2, y2, b);
  const srcObj = fapp0(fibreCat(level, K2, Ex1, x2), crossCat, Ex1_b, u);

  // Target: `(E[a^op]_{y2})(v) : Obj(E[x1][y2])`
  // In `Op(K1)`, `a : Hom_{Op(K1)}(y1, x1)` induces `Ea : Cart(K2, CatCart) (Ey1 -> Ex1)`!
  const Ea = fappCell(opCat(K1), cartK2, E, y1, x1, a);
  const Ea_at_y2 = {
    tag: 'tapp0',
    mode: 'cart',
    dom: K2,
    cod: catCart(level),
    srcFun: Ey1,
    dstFun: Ex1,
    transf: Ea,
    obj: y2,
  } as const;
  const dstObj = fapp0(fibreCat(level, K2, Ey1, y2), crossCat, Ea_at_y2, v);

  return homCat(crossCat, srcObj, dstObj);
}

/**
 * **Judgmental `homdc` Square Specialization Theorem (`homdcRepresentableBetaProof`, by `refl`!)**:
 * Specializing `homdcCat` to `E = homCurriedCartFun(0, C)` evaluates **judgmentally** to
 * `Obj(Hom_{Hom_C(x1, y2)}(b ∘ u, v ∘ a))`!
 */
export const homdcRepresentableBetaTy: Term = piG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  const E = homCurriedCartFun(0, C);
  return piG('x1', objGrpd(C), (x1) =>
    piG('y1', objGrpd(C), (y1) =>
      piG('x2', objGrpd(C), (x2) =>
        piG('y2', objGrpd(C), (y2) =>
          piG('u', objGrpd(homCat(C, x1, x2)), (u) =>
            piG('v', objGrpd(homCat(C, y1, y2)), (v) =>
              piG('a', objGrpd(homCat(C, x1, y1)), (a) =>
                piG('b', objGrpd(homCat(C, x2, y2)), (b) =>
                  eqG(
                    grpdU(0),
                    objGrpd(homdcCat(0, C, C, E, x1, y1, x2, y2, u, v, a, b)),
                    objGrpd(
                      homCat(
                        homCat(C, x1, y2),
                        compCell(C, x1, x2, y2, b, u),
                        compCell(C, x1, y1, y2, v, a),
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
});

export const homdcRepresentableBetaProof: Term = lamG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return lamG('x1', objGrpd(C), (x1) =>
    lamG('y1', objGrpd(C), (y1) =>
      lamG('x2', objGrpd(C), (x2) =>
        lamG('y2', objGrpd(C), (y2) =>
          lamG('u', objGrpd(homCat(C, x1, x2)), (u) =>
            lamG('v', objGrpd(homCat(C, y1, y2)), (v) =>
              lamG('a', objGrpd(homCat(C, x1, y1)), (a) =>
                lamG('b', objGrpd(homCat(C, x2, y2)), (b) =>
                  refl(
                    grpdU(0),
                    objGrpd(
                      homCat(
                        homCat(C, x1, y2),
                        compCell(C, x1, x2, y2, b, u),
                        compCell(C, x1, y1, y2, v, a),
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
});

/**
 * **Vertical Pasting of Directed Cubical 2-Cells (`pasteSquaresVert`)**:
 * Given `σ1 : b1 ∘ u => v ∘ a` (top square: `u : x0 -> x1`, `v : y0 -> y1`, `a : x0 -> y0`, `b1 : x1 -> y1`)
 * and `σ2 : b2 ∘ u' => v' ∘ b1` (bottom square: `u' : x1 -> x2`, `v' : y1 -> y2`, `b2 : x2 -> y2`),
 * wait — for vertical pasting of `(u : x0 -> x1, u' : x1 -> x2)` and `(v : y0 -> y1, v' : y1 -> y2)`
 * with horizontal rungs `a0 : x0 -> y0`, `a1 : x1 -> y1`, `a2 : x2 -> y2`:
 *   - `σ_top : a1 ∘ u => v ∘ a0` in `Hom(x0, y1)`
 *   - `σ_bot : a2 ∘ u' => v' ∘ a1` in `Hom(x1, y2)`
 * Pastes `(v' ▷ σ_top) ∘ (σ_bot ◁ u) : a2 ∘ (u' ∘ u) => (v' ∘ v) ∘ a0`!
 */
export function pasteSquaresVert(
  C: CatTerm,
  x0: Term,
  x1: Term,
  x2: Term,
  y0: Term,
  y1: Term,
  y2: Term,
  u: Term,
  uPrime: Term,
  v: Term,
  vPrime: Term,
  a0: Term,
  a1: Term,
  a2: Term,
  sigmaTop: Term,
  sigmaBot: Term,
): Term {
  const homX0Y2 = homCat(C, x0, y2);
  const a2_uP = compCell(C, x1, x2, y2, a2, uPrime);
  const vP_a1 = compCell(C, x1, y1, y2, vPrime, a1);
  // Step 1: `σ_bot ◁ u : a2 ∘ u' ∘ u => v' ∘ a1 ∘ u`
  const step1 = fappCell(
    homCat(C, x1, y2),
    homX0Y2,
    precompFun(C, x0, x1, y2, u),
    a2_uP,
    vP_a1,
    sigmaBot,
  );
  // Step 2: `v' ▷ σ_top : v' ∘ a1 ∘ u => v' ∘ v ∘ a0`
  const a1_u = compCell(C, x0, x1, y1, a1, u);
  const v_a0 = compCell(C, x0, y0, y1, v, a0);
  const step2 = fappCell(
    homCat(C, x0, y1),
    homX0Y2,
    postcompFun(C, x0, y1, y2, vPrime),
    a1_u,
    v_a0,
    sigmaTop,
  );
  return compCell(
    homX0Y2,
    compCell(C, x0, x1, y2, a2_uP, u),
    compCell(C, x0, x1, y2, vP_a1, u),
    compCell(C, x0, y1, y2, vPrime, v_a0),
    step2,
    step1,
  );
}

// ============================================================================
// 3. Iterated Lax Arrow Cubes, Cartesian Cubes, & Kan `hcomp2` vs. Directed Non-Fillability (`NC-11a`)
// ============================================================================

/** `n`-fold Cartesian cube category `WalkingArrow^n : StrictCat 0`. */
export function walkingCubeCartCat(n: number): CatTerm {
  let acc: CatTerm = terminalCat;
  for (let i = 0; i < n; i++) {
    acc = prodCat(walkingArrowCat, acc);
  }
  return acc;
}

/** `n`-fold Lax Arrow Cube category `FunCat('lax', WalkingArrow, ... C) : GrayCat 0`. */
export function laxArrowCubeCat(n: number, C: CatTerm): CatTerm {
  let acc: CatTerm = C;
  for (let i = 0; i < n; i++) {
    acc = funCat('lax', walkingArrowCat, acc);
  }
  return acc;
}

/**
 * In Cartesian `WalkingArrow × WalkingArrow`, the two corner-to-corner composites
 * `(id_1, seg) ∘ (seg, id_0)` and `(seg, id_1) ∘ (id_0, seg)` are **strictly equal by `refl`**!
 */
export const cartesianSquareCommutesTy: Term = (() => {
  const sq = prodCat(walkingArrowCat, walkingArrowCat);
  const v00 = pairNonDepG(objGrpd(walkingArrowCat), objGrpd(walkingArrowCat), walkingArrowZero, walkingArrowZero);
  const v10 = pairNonDepG(objGrpd(walkingArrowCat), objGrpd(walkingArrowCat), walkingArrowOne, walkingArrowZero);
  const v01 = pairNonDepG(objGrpd(walkingArrowCat), objGrpd(walkingArrowCat), walkingArrowZero, walkingArrowOne);
  const v11 = pairNonDepG(objGrpd(walkingArrowCat), objGrpd(walkingArrowCat), walkingArrowOne, walkingArrowOne);
  const h00 = objGrpd(homCat(walkingArrowCat, walkingArrowZero, walkingArrowZero));
  const h01 = objGrpd(homCat(walkingArrowCat, walkingArrowZero, walkingArrowOne));
  const h11 = objGrpd(homCat(walkingArrowCat, walkingArrowOne, walkingArrowOne));
  const bot = pairNonDepG(h01, h00, walkingArrowSeg, idCell(walkingArrowCat, walkingArrowZero));
  const right = pairNonDepG(h11, h01, idCell(walkingArrowCat, walkingArrowOne), walkingArrowSeg);
  const left = pairNonDepG(h00, h01, idCell(walkingArrowCat, walkingArrowZero), walkingArrowSeg);
  const top = pairNonDepG(h01, h11, walkingArrowSeg, idCell(walkingArrowCat, walkingArrowOne));
  return eqG(
    objGrpd(homCat(sq, v00, v11)),
    compCell(sq, v00, v10, v11, right, bot),
    compCell(sq, v00, v01, v11, top, left),
  );
})();

export const cartesianSquareCommutesProof: Term = (() => {
  const sq = prodCat(walkingArrowCat, walkingArrowCat);
  const v00 = pairNonDepG(objGrpd(walkingArrowCat), objGrpd(walkingArrowCat), walkingArrowZero, walkingArrowZero);
  const v11 = pairNonDepG(objGrpd(walkingArrowCat), objGrpd(walkingArrowCat), walkingArrowOne, walkingArrowOne);
  const h01 = objGrpd(homCat(walkingArrowCat, walkingArrowZero, walkingArrowOne));
  return refl(
    objGrpd(homCat(sq, v00, v11)),
    pairNonDepG(h01, h01, walkingArrowSeg, walkingArrowSeg),
  );
})();

/**
 * **Groupoidal Kan Open-Square Filler (`grpdOpenSquareHcomp2Proof`, `0` Axioms)**:
 * For ANY `X : Grpd 0` (including non-set HoTT types like `Circle`!), given an open 2-box
 * `(a0 : x00 = x01, u : x00 = x10, v : x01 = x11)`, synthesizes the missing bottom lid
 * `b := (v ∙ a0) ∙ sym(u) : x10 = x11` together with its 2-cell filler `b ∙ u = v ∙ a0`!
 */
export const grpdOpenSquareHcomp2Ty: Term = piG('X', grpdU(0), (X) =>
  piG('x00', X, (x00) =>
    piG('x01', X, (x01) =>
      piG('x10', X, (x10) =>
        piG('x11', X, (x11) =>
          piG('a0', eqG(X, x00, x01), (a0) =>
            piG('u', eqG(X, x00, x10), (u) =>
              piG('v', eqG(X, x01, x11), (v) =>
                sigmaG('b', eqG(X, x10, x11), (b) =>
                  eqG(
                    eqG(X, x00, x11),
                    eqTrans(X, x00, x10, x11, b, u),
                    eqTrans(X, x00, x01, x11, v, a0),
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

export const grpdOpenSquareHcomp2Proof: Term = lamG('X', grpdU(0), (X) =>
  lamG('x00', X, (x00) =>
    lamG('x01', X, (x01) =>
      lamG('x10', X, (x10) =>
        lamG('x11', X, (x11) =>
          lamG('a0', eqG(X, x00, x01), (a0) =>
            lamG('u', eqG(X, x00, x10), (u) =>
              lamG('v', eqG(X, x01, x11), (v) =>
                // Induction on `u : x00 = x10` (`eqJ`): at `u = refl(x00)`, `b := v ∙ a0`,
                // and `(v ∙ a0) ∙ refl ≡ v ∙ a0` holds judgmentally by `refl`!
                eqJ(
                  X,
                  x00,
                  ['vx10', 'vu'],
                  (vx10, vu) =>
                    sigmaG('b', eqG(X, vx10, x11), (b) =>
                      eqG(
                        eqG(X, x00, x11),
                        eqTrans(X, x00, vx10, x11, b, vu),
                        eqTrans(X, x00, x01, x11, v, a0),
                      ),
                    ),
                  pairG(
                    'b',
                    eqG(X, x00, x11),
                    (b) =>
                      eqG(
                        eqG(X, x00, x11),
                        eqTrans(X, x00, x00, x11, b, refl(X, x00)),
                        eqTrans(X, x00, x01, x11, v, a0),
                      ),
                    eqTrans(X, x00, x01, x11, v, a0),
                    refl(eqG(X, x00, x11), eqTrans(X, x00, x01, x11, v, a0)),
                  ),
                  x10,
                  u,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

/**
 * **Directed Open-Box Non-Fillability (`directedOpenHornUnfillableProof`, `NC-11a`)**:
 * Contrasts directly with `grpdOpenSquareHcomp2Proof`:
 * In `WalkingArrow : StrictCat 0`, the open 2-box with `x00 = 0, x01 = 0, x10 = 1, x11 = 0`
 * and edges `(a0 = id_0 : 0 -> 0, u = seg : 0 -> 1, v = id_0 : 0 -> 0)` has **NO** bottom
 * lid `b : Hom(1, 0)` closing `b ∘ seg = v ∘ a0` (`Σ b, (b ∘ seg = v ∘ a0) -> Empty`)!
 * Meanwhile, under groupoidification `WalkingArrow -> Path(Circle)` (`0,1 |-> base`, `seg |-> loop`),
 * the exact same open box `(refl, loop, refl)` **DOES** fill via `grpdOpenSquareHcomp2Proof`!
 */
export const directedOpenHornUnfillableTy: Term = (() => {
  const hom10 = objGrpd(homCat(walkingArrowCat, walkingArrowOne, walkingArrowZero));
  const hom00 = objGrpd(homCat(walkingArrowCat, walkingArrowZero, walkingArrowZero));
  const id0 = idCell(walkingArrowCat, walkingArrowZero);
  return arrG(
    sigmaG('b', hom10, (b) =>
      eqG(
        hom00,
        compCell(walkingArrowCat, walkingArrowZero, walkingArrowOne, walkingArrowZero, b, walkingArrowSeg),
        compCell(walkingArrowCat, walkingArrowZero, walkingArrowZero, walkingArrowZero, id0, id0),
      ),
    ),
    emptyG,
  );
})();

export const directedOpenHornUnfillableProof: Term = lamG(
  'fil',
  (() => {
    const hom10 = objGrpd(homCat(walkingArrowCat, walkingArrowOne, walkingArrowZero));
    const hom00 = objGrpd(homCat(walkingArrowCat, walkingArrowZero, walkingArrowZero));
    const id0 = idCell(walkingArrowCat, walkingArrowZero);
    return sigmaG('b', hom10, (b) =>
      eqG(
        hom00,
        compCell(walkingArrowCat, walkingArrowZero, walkingArrowOne, walkingArrowZero, b, walkingArrowSeg),
        compCell(walkingArrowCat, walkingArrowZero, walkingArrowZero, walkingArrowZero, id0, id0),
      ),
    );
  })(),
  (fil) => appG(walkingArrowHom10EmptyProof, fstG(fil)),
);

/** Concrete `Circle` instantiation of `grpdOpenSquareHcomp2Proof` on `(refl, loop, refl)`. */
export const circleOpenBoxFillerTerm: Term = appG(
  grpdOpenSquareHcomp2Proof,
  circleG,
  circleBase,
  circleBase,
  circleBase,
  circleBase,
  refl(circleG, circleBase),
  circleLoop,
  refl(circleG, circleBase),
);

// ============================================================================
// 4. `GlobalEnv` & `ElabEnv` Installers for `Cat.Cubical`
// ============================================================================

const cubeIdLeftCat1Ty: Term = piG('p', natG, (p) =>
  piG('n', natG, (n) =>
    piG('f', cubeFaceCodeG(p, n), (f) =>
      eqG(cubeFaceCodeG(p, n), cubeComp(p, n, n, cubeId(n), f), f),
    ),
  ),
);

const cubeIdRightCat1Ty: Term = piG('q', natG, (q) =>
  piG('n', natG, (n) =>
    piG('g', cubeFaceCodeG(q, n), (g) =>
      eqG(cubeFaceCodeG(q, n), cubeComp(q, q, n, g, cubeId(q)), g),
    ),
  ),
);

const cubeAssocCat1Ty: Term = piG('p', natG, (p) =>
  piG('q', natG, (q) =>
    piG('r', natG, (r) =>
      piG('n', natG, (n) =>
        piG('h', cubeFaceCodeG(r, n), (h) =>
          piG('g', cubeFaceCodeG(q, r), (g) =>
            piG('f', cubeFaceCodeG(p, q), (f) =>
              eqG(
                cubeFaceCodeG(p, n),
                cubeComp(p, r, n, h, cubeComp(p, q, r, g, f)),
                cubeComp(p, q, n, cubeComp(q, r, n, h, g), f),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

let cachedDefaultCubicalGlobals: GlobalEnv | undefined;

export function ensureCubicalGlobals(globals: GlobalEnv = GlobalEnv.empty()): GlobalEnv {
  if (globals.size === 0 && cachedDefaultCubicalGlobals) {
    return cachedDefaultCubicalGlobals;
  }
  if (globals.has('Cubical.SemiCubeCat1')) {
    return globals;
  }
  let g = globals;
  g = declareDef(g, 'Cubical.__faceFam', arrG(natG, arrG(natG, grpdU(0))), cubeFaceFamFn);
  g = declareDef(g, 'Cubical.FaceCode', arrG(natG, arrG(natG, grpdU(0))), cubeFaceHomFn);
  g = declareDef(g, 'Cubical.cubeNil', cubeFaceCodeG(zero, zero), cubeNil);
  g = declareDef(
    g,
    'Cubical.cubeFix',
    piG('_side', boolG, () =>
      piG('p', natG, (p) =>
        piG('n', natG, (n) => arrG(cubeFaceCodeG(p, n), cubeFaceCodeG(p, succ(n)))),
      ),
    ),
    cubeFixFn,
  );
  g = declareDef(
    g,
    'Cubical.cubeKeep',
    piG('p', natG, (p) =>
      piG('n', natG, (n) => arrG(cubeFaceCodeG(p, n), cubeFaceCodeG(succ(p), succ(n)))),
    ),
    cubeKeepFn,
  );
  g = declareDef(g, 'Cubical.cubeId', piG('n', natG, (n) => cubeFaceCodeG(n, n)), cubeIdFn);
  g = declareDef(
    g,
    'Cubical.cubeCoface',
    piG('_side', boolG, () =>
      piG('n', natG, (n) => arrG(natG, cubeFaceCodeG(n, succ(n)))),
    ),
    cubeCofaceFn,
  );
  g = declareDef(
    g,
    'Cubical.__cubeCompByN',
    piG('n', natG, (n) =>
      piG('p', natG, (p) =>
        piG('q', natG, (q) =>
          arrG(cubeFaceCodeG(q, n), arrG(cubeFaceCodeG(p, q), cubeFaceCodeG(p, n))),
        ),
      ),
    ),
    cubeCompByNFn,
  );
  g = declareDef(
    g,
    'Cubical.cubeComp',
    piG('p', natG, (p) =>
      piG('q', natG, (q) =>
        piG('n', natG, (n) =>
          arrG(cubeFaceCodeG(q, n), arrG(cubeFaceCodeG(p, q), cubeFaceCodeG(p, n))),
        ),
      ),
    ),
    cubeCompCat1Fn,
  );
  g = declareTheorem(g, 'Cubical.cubeIdLeft', cubeIdLeftCat1Ty, cubeIdLeftCat1Proof);
  g = declareTheorem(g, 'Cubical.cubeIdRight', cubeIdRightCat1Ty, cubeIdRightCat1Proof);
  g = declareTheorem(g, 'Cubical.cubeAssoc', cubeAssocCat1Ty, cubeAssocCat1Proof);
  g = declareDef(g, 'Cubical.SemiCubeCat1', cat1G, semiCubeCat1Body);
  if (globals.size === 0) {
    cachedDefaultCubicalGlobals = g;
  }
  return g;
}

export function installCubicalAndGrayCubes(env: ElabEnv): ElabEnv {
  env.withNamespace('Cubical', () => {
    if (!env.tryGetDeclExact('Cubical.FaceCode')) {
      elabDef(env, {
        name: '__faceFam',
        ty: E.core(arrG(natG, arrG(natG, grpdU(0)))),
        body: E.core(cubeFaceFamFn),
      });
      elabDef(env, {
        name: 'FaceCode',
        ty: E.core(arrG(natG, arrG(natG, grpdU(0)))),
        body: E.core(cubeFaceHomFn),
      });
      elabDef(env, {
        name: 'cubeNil',
        ty: E.core(cubeFaceCodeG(zero, zero)),
        body: E.core(cubeNil),
      });
      elabDef(env, {
        name: 'cubeFix',
        ty: E.core(
          piG('_side', boolG, () =>
            piG('p', natG, (p) =>
              piG('n', natG, (n) => arrG(cubeFaceCodeG(p, n), cubeFaceCodeG(p, succ(n)))),
            ),
          ),
        ),
        body: E.core(cubeFixFn),
      });
      elabDef(env, {
        name: 'cubeKeep',
        ty: E.core(
          piG('p', natG, (p) =>
            piG('n', natG, (n) => arrG(cubeFaceCodeG(p, n), cubeFaceCodeG(succ(p), succ(n)))),
          ),
        ),
        body: E.core(cubeKeepFn),
      });
      elabDef(env, {
        name: 'cubeId',
        ty: E.core(piG('n', natG, (n) => cubeFaceCodeG(n, n))),
        body: E.core(cubeIdFn),
      });
      elabDef(env, {
        name: 'cubeCoface',
        ty: E.core(
          piG('_side', boolG, () =>
            piG('n', natG, (n) => arrG(natG, cubeFaceCodeG(n, succ(n)))),
          ),
        ),
        body: E.core(cubeCofaceFn),
      });
      elabDef(env, {
        name: '__cubeCompByN',
        ty: E.core(
          piG('n', natG, (n) =>
            piG('p', natG, (p) =>
              piG('q', natG, (q) =>
                arrG(cubeFaceCodeG(q, n), arrG(cubeFaceCodeG(p, q), cubeFaceCodeG(p, n))),
              ),
            ),
          ),
        ),
        body: E.core(cubeCompByNFn),
      });
      elabDef(env, {
        name: 'cubeComp',
        ty: E.core(
          piG('p', natG, (p) =>
            piG('q', natG, (q) =>
              piG('n', natG, (n) =>
                arrG(cubeFaceCodeG(q, n), arrG(cubeFaceCodeG(p, q), cubeFaceCodeG(p, n))),
              ),
            ),
          ),
        ),
        body: E.core(cubeCompCat1Fn),
      });
      elabTheorem(env, {
        name: 'cubeIdLeft',
        ty: E.core(cubeIdLeftCat1Ty),
        proof: E.core(cubeIdLeftCat1Proof),
      });
      elabTheorem(env, {
        name: 'cubeIdRight',
        ty: E.core(cubeIdRightCat1Ty),
        proof: E.core(cubeIdRightCat1Proof),
      });
      elabTheorem(env, {
        name: 'cubeAssoc',
        ty: E.core(cubeAssocCat1Ty),
        proof: E.core(cubeAssocCat1Proof),
      });
      elabDef(env, {
        name: 'SemiCubeCat1',
        ty: E.core(cat1G),
        body: E.core(semiCubeCat1Body),
      });
      elabTheorem(env, {
        name: 'homdc_representable_beta',
        ty: E.core(homdcRepresentableBetaTy),
        proof: E.core(homdcRepresentableBetaProof),
      });
      elabTheorem(env, {
        name: 'cartesian_square_commutes',
        ty: E.core(cartesianSquareCommutesTy),
        proof: E.core(cartesianSquareCommutesProof),
      });
      elabTheorem(env, {
        name: 'grpd_open_square_hcomp2',
        ty: E.core(grpdOpenSquareHcomp2Ty),
        proof: E.core(grpdOpenSquareHcomp2Proof),
      });
      elabTheorem(env, {
        name: 'directed_open_horn_unfillable',
        ty: E.core(directedOpenHornUnfillableTy),
        proof: E.core(directedOpenHornUnfillableProof),
      });
      elabDef(env, {
        name: 'cubeCodeg2_0',
        ty: E.core(funTypeGrpd(prodCat(walkingArrowCat, walkingArrowCat), walkingArrowCat)),
        body: E.core(cubeCodegProj2_0Fun),
      });
      elabDef(env, {
        name: 'cubeCodeg2_1',
        ty: E.core(funTypeGrpd(prodCat(walkingArrowCat, walkingArrowCat), walkingArrowCat)),
        body: E.core(cubeCodegProj2_1Fun),
      });
      elabTheorem(env, {
        name: 'cube_codeg_coface_triangles',
        ty: E.core(cubeCodegCofaceTrianglesTy),
        proof: E.core(cubeCodegCofaceTrianglesProof),
      });
    }
  });

  void catLax;
  void natLit;
  return env;
}

// ============================================================================
// 7. Phase S4 (`NF-4C`): Cubical Codegeneracy Projections & Triangle Identities by `refl`
// ============================================================================

const cube2Cat: CatTerm = prodCat(walkingArrowCat, walkingArrowCat);

/** Cubical codegeneracies `s_0 = fstFun : I^2 -> I` and `s_1 = sndFun : I^2 -> I`. */
export const cubeCodegProj2_0Fun: Term = fstFun(walkingArrowCat, walkingArrowCat);
export const cubeCodegProj2_1Fun: Term = sndFun(walkingArrowCat, walkingArrowCat);

/** Cubical cofaces `(id_I, const_0) : I -> I^2` and `(const_1, id_I) : I -> I^2`. */
export const cubeCoface2_Axis1ZeroFun: Term = prodPairFun(
  walkingArrowCat,
  walkingArrowCat,
  walkingArrowCat,
  idFun(walkingArrowCat),
  compFun(
    walkingArrowCat,
    terminalCat,
    walkingArrowCat,
    constFun(terminalCat, walkingArrowCat, walkingArrowZero),
    termFun(walkingArrowCat),
  ),
);

export const cubeCoface2_Axis0OneFun: Term = prodPairFun(
  walkingArrowCat,
  walkingArrowCat,
  walkingArrowCat,
  compFun(
    walkingArrowCat,
    terminalCat,
    walkingArrowCat,
    constFun(terminalCat, walkingArrowCat, walkingArrowOne),
    termFun(walkingArrowCat),
  ),
  idFun(walkingArrowCat),
);

/**
 * **Cubical Codegeneracy–Coface Triangle Identities (`NF-4C`, `0` axioms, proved by `refl`!)**:
 *   `(fstProj ∘ ⟨id_I, 0⟩ = id_I) × (sndProj ∘ ⟨1, id_I⟩ = id_I)` in `Functor(I, I)`!
 */
export const cubeCodegCofaceTrianglesTy: Term = prodG(
  eqG(
    funTypeGrpd(walkingArrowCat, walkingArrowCat),
    compFun(walkingArrowCat, cube2Cat, walkingArrowCat, cubeCodegProj2_0Fun, cubeCoface2_Axis1ZeroFun),
    idFun(walkingArrowCat),
  ),
  eqG(
    funTypeGrpd(walkingArrowCat, walkingArrowCat),
    compFun(walkingArrowCat, cube2Cat, walkingArrowCat, cubeCodegProj2_1Fun, cubeCoface2_Axis0OneFun),
    idFun(walkingArrowCat),
  ),
);

export const cubeCodegCofaceTrianglesProof: Term = pairNonDepG(
  eqG(
    funTypeGrpd(walkingArrowCat, walkingArrowCat),
    compFun(walkingArrowCat, cube2Cat, walkingArrowCat, cubeCodegProj2_0Fun, cubeCoface2_Axis1ZeroFun),
    idFun(walkingArrowCat),
  ),
  eqG(
    funTypeGrpd(walkingArrowCat, walkingArrowCat),
    compFun(walkingArrowCat, cube2Cat, walkingArrowCat, cubeCodegProj2_1Fun, cubeCoface2_Axis0OneFun),
    idFun(walkingArrowCat),
  ),
  refl(funTypeGrpd(walkingArrowCat, walkingArrowCat), idFun(walkingArrowCat)),
  refl(funTypeGrpd(walkingArrowCat, walkingArrowCat), idFun(walkingArrowCat)),
);
