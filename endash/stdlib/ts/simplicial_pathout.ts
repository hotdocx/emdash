/**
 * Phase G1 Standard Library: Simplicial Types via Iterated `PathOut`,
 * Intrinsic `SimplexFaceCode(p, n)` (`skip` / `keep`), Semi-Simplex Category
 * `DeltaInjCat1`, Decalage, Directed Triangles (`α_012 : p_12 ∘ p_01 => p_02`),
 * 4-Face Directed Tetrahedra (`Θ : t_012 -> t_013`), Variable-Dimension `S_n`,
 * and Strict Nerve Functor (`endash/src/stdlib/simplicial_pathout.ts`).
 *
 * Zero new kernel AST tags (`0 LOC` TCB delta) and zero axioms (`axiomsUsed.size === 0`).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  catAsTerm,
  catCart,
  catVar,
  compCell,
  compFun,
  constFun,
  emptyElim as rawEmptyElim,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  fapp0,
  fappCell,
  fstG,
  funTypeGrpd,
  globalRef,
  grpdU,
  homCat,
  homRepFun,
  idCell,
  idFun,
  inl,
  inr,
  lamG,
  natElim,
  natG,
  natLit,
  objGrpd,
  pairG,
  pairNonDepG,
  piG,
  prodG,
  refl,
  sigmaCat,
  sigmaFstFun,
  sigmaG,
  sigmaMapFun,
  sndG,
  strictCatU,
  succ,
  sumElim,
  sumG,
  termCat,
  termFun,
  terminalCat,
  transfTypeGrpd,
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
import { cat1G, functor1G, mkCat1 } from './cat1_additive';
import { isSetGrpdG } from './equiv';
import { pathOutCat, pathOutObj, reflOutObj } from './yoneda';

const emptyElim = (ty: Term, scrutinee: Term): Term =>
  rawEmptyElim('_e', () => ty, scrutinee);

// ============================================================================
// 1. Intrinsic GADT `SimplexFaceCode(p, n) : Grpd 0` via `Nat` Large Elimination
// ============================================================================

/**
 * `simplexFaceFamFn : Nat -> Nat -> Grpd 0` (`(n, p) |-> SimplexFaceCode(p, n)`):
 *   - `F(0, 0) = Unit` (`faceNil`)
 *   - `F(succ p', 0) = Empty` (impossible: cannot pick >0 vertices from 0!)
 *   - `F(0, succ n') = F(0, n')` (must skip the new vertex)
 *   - `F(succ p', succ n') = Sum (F(succ p', n')) (F(p', n'))`
 *     (`inl` = `skip`, `inr` = `keep`)
 */
export const simplexFaceFamFn: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    () => arrG(natG, grpdU(0)),
    lamG('p', natG, (p) =>
      natElim('np', () => grpdU(0), unitG, ['_pp', '_ihp'], () => emptyG, p),
    ),
    ['_nPred', 'recN'],
    (_nPred, recN) =>
      lamG('p', natG, (p) =>
        natElim(
          'np',
          () => grpdU(0),
          appG(recN, zero),
          ['pPred', '_ihp'],
          (pPred) => sumG(appG(recN, succ(pPred)), appG(recN, pPred)),
          p,
        ),
      ),
    n,
  ),
);

/** `SimplexFaceCode(p, n) : Grpd 0` — injective monotone maps `[p]_+ -> [n]_+` (shared via `GlobalEnv`). */
export const simplexFaceCodeG = (p: Term, n: Term): Term =>
  appG(globalRef('Simplicial.__faceFam'), n, p);

export const simplexFaceHomFn: Term = lamG('p', natG, (p) =>
  lamG('n', natG, (n) => simplexFaceCodeG(p, n)),
);

/** Empty face code `faceNil : SimplexFaceCode(0, 0)`. */
export const faceNil: Term = tt;

/** `faceSkip(p, n, f) : SimplexFaceCode(p, succ n)` for `f : SimplexFaceCode(p, n)`. */
export const faceSkipFn: Term = lamG('p', natG, (p) =>
  lamG('n', natG, (n) =>
    natElim(
      'np',
      (vp) => arrG(simplexFaceCodeG(vp, n), simplexFaceCodeG(vp, succ(n))),
      lamG('f', simplexFaceCodeG(zero, n), (f) => f),
      ['pPred', '_ih'],
      (pPred) => {
        const sTy = simplexFaceCodeG(succ(pPred), n);
        const kTy = simplexFaceCodeG(pPred, n);
        return lamG('f', sTy, (f) => inl(sTy, kTy, f));
      },
      p,
    ),
  ),
);

export const faceSkip = (p: Term, n: Term, f: Term): Term =>
  appG(globalRef('Simplicial.faceSkip'), p, n, f);

/** `faceKeep(p, n, f) : SimplexFaceCode(succ p, succ n)` for `f : SimplexFaceCode(p, n)`. */
export const faceKeepFn: Term = lamG('p', natG, (p) =>
  lamG('n', natG, (n) => {
    const sTy = simplexFaceCodeG(succ(p), n);
    const kTy = simplexFaceCodeG(p, n);
    return lamG('f', kTy, (f) => inr(sTy, kTy, f));
  }),
);

export const faceKeep = (p: Term, n: Term, f: Term): Term =>
  appG(globalRef('Simplicial.faceKeep'), p, n, f);

/** Identity face code `faceId(n) : SimplexFaceCode(n, n)` (all-`keep` word). */
export const faceIdFn: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) => simplexFaceCodeG(vn, vn),
    faceNil,
    ['nPred', 'ih'],
    (nPred, ih) => faceKeep(nPred, nPred, ih),
    n,
  ),
);

export const faceId = (n: Term): Term => appG(globalRef('Simplicial.faceId'), n);

/**
 * Elementary coface `cofaceDelta(n, i) : SimplexFaceCode(n, succ n)` (`0 <= i <= n` from top):
 *   - `i = 0`: skips the top vertex `n` (`faceSkip(n, n, faceId(n))`)
 *   - `i = succ i'`: keeps the top vertex `n` and skips `i'` below (`faceKeep(..., cofaceDelta(n', i'))`)
 */
export const cofaceDeltaFn: Term = lamG('n', natG, (n) =>
  appG(
    natElim(
      'nn',
      (vn) => arrG(natG, simplexFaceCodeG(vn, succ(vn))),
      lamG('_i', natG, () => faceSkip(zero, zero, faceNil)),
      ['nPred', 'recN'],
      (nPred, recN) =>
        lamG('i', natG, (i) =>
          natElim(
            'ni',
            () => simplexFaceCodeG(succ(nPred), succ(succ(nPred))),
            faceSkip(succ(nPred), succ(nPred), faceId(succ(nPred))),
            ['iPred', '_'],
            (iPred) => faceKeep(nPred, succ(nPred), appG(recN, iPred)),
            i,
          ),
        ),
      n,
    ),
  ),
);

export const cofaceDelta = (n: Term, i: Term): Term =>
  appG(globalRef('Simplicial.cofaceDelta'), n, i);

// ============================================================================
// 2. Structural Face Composition & Category Laws (`0` Axioms!)
// ============================================================================

/**
 * `faceCompByNFn : Π (n p q : Nat), F(q, n) -> F(p, q) -> F(p, n)`
 * Substitutes `f` into the kept slots of `g` by structural recursion on `n`.
 */
export const faceCompByNFn: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) =>
      piG('p', natG, (p) =>
        piG('q', natG, (q) =>
          arrG(simplexFaceCodeG(q, vn), arrG(simplexFaceCodeG(p, q), simplexFaceCodeG(p, vn))),
        ),
      ),
    // Base `n = 0`:
    lamG('p', natG, (p) =>
      lamG('q', natG, (q) =>
        natElim(
          'nq0',
          (vq) =>
            arrG(simplexFaceCodeG(vq, zero), arrG(simplexFaceCodeG(p, vq), simplexFaceCodeG(p, zero))),
          lamG('_g', unitG, () =>
            natElim(
              'np0',
              (vp) => arrG(simplexFaceCodeG(vp, zero), simplexFaceCodeG(vp, zero)),
              lamG('_f', unitG, () => tt),
              ['pp', '_'],
              (pp) => lamG('f', emptyG, (f) => emptyElim(simplexFaceCodeG(succ(pp), zero), f)),
              p,
            ),
          ),
          ['qp', '_'],
          (qp) =>
            lamG('g', emptyG, (g) =>
              lamG('_f', simplexFaceCodeG(p, succ(qp)), () => emptyElim(simplexFaceCodeG(p, zero), g)),
            ),
          q,
        ),
      ),
    ),
    // Step `n = succ nPred`:
    ['nPred', 'ih'],
    (nPred, ih) =>
      lamG('p', natG, (p) =>
        lamG('q', natG, (q) =>
          natElim(
            'nqS',
            (vq) =>
              arrG(
                simplexFaceCodeG(vq, succ(nPred)),
                arrG(simplexFaceCodeG(p, vq), simplexFaceCodeG(p, succ(nPred))),
              ),
            // `q = 0`: `g : F(0, nPred)`
            lamG('g', simplexFaceCodeG(zero, nPred), (g) =>
              natElim(
                'npS0',
                (vp) => arrG(simplexFaceCodeG(vp, zero), simplexFaceCodeG(vp, succ(nPred))),
                lamG('f', unitG, f => appG(ih, zero, zero, g, f)),
                ['pp', '_'],
                (pp) =>
                  lamG('f', emptyG, (f) => emptyElim(simplexFaceCodeG(succ(pp), succ(nPred)), f)),
                p,
              ),
            ),
            // `q = succ qPred`: `g : Sum (F(succ qPred, nPred)) (F(qPred, nPred))`
            ['qPred', '_'],
            (qPred) => {
              const gSkipTy = simplexFaceCodeG(succ(qPred), nPred);
              const gKeepTy = simplexFaceCodeG(qPred, nPred);
              return lamG('g', sumG(gSkipTy, gKeepTy), (g) =>
                lamG('f', simplexFaceCodeG(p, succ(qPred)), (f) =>
                  sumElim(
                    gSkipTy,
                    gKeepTy,
                    '_sg',
                    () => simplexFaceCodeG(p, succ(nPred)),
                    'gSkip',
                    (gSkip) => faceSkip(p, nPred, appG(ih, p, succ(qPred), gSkip, f)),
                    'gKeep',
                    (gKeep) =>
                      appG(
                        natElim(
                          'npSK',
                          (vp) =>
                            arrG(simplexFaceCodeG(vp, succ(qPred)), simplexFaceCodeG(vp, succ(nPred))),
                          lamG('f0', simplexFaceCodeG(zero, qPred), (f0) =>
                            appG(ih, zero, qPred, gKeep, f0),
                          ),
                          ['pPred', '_'],
                          (pPred) => {
                            const fSkipTy = simplexFaceCodeG(succ(pPred), qPred);
                            const fKeepTy = simplexFaceCodeG(pPred, qPred);
                            const outSkipTy = simplexFaceCodeG(succ(pPred), nPred);
                            const outKeepTy = simplexFaceCodeG(pPred, nPred);
                            return lamG('fS', sumG(fSkipTy, fKeepTy), (fS) =>
                              sumElim(
                                fSkipTy,
                                fKeepTy,
                                '_sf',
                                () => sumG(outSkipTy, outKeepTy),
                                'fSkip',
                                (fSkip) => inl(outSkipTy, outKeepTy, appG(ih, succ(pPred), qPred, gKeep, fSkip)),
                                'fKeep',
                                (fKeep) => inr(outSkipTy, outKeepTy, appG(ih, pPred, qPred, gKeep, fKeep)),
                                fS,
                              ),
                            );
                          },
                          p,
                        ),
                        f,
                      ),
                    g,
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

/** `Cat1`-ordered face composition `(p, q, n, g, f) |-> g ∘ f`. */
export const faceCompCat1Fn: Term = lamG('p', natG, (p) =>
  lamG('q', natG, (q) =>
    lamG('n', natG, (n) => appG(globalRef('Simplicial.__faceCompByN'), n, p, q)),
  ),
);

export const faceComp = (p: Term, q: Term, n: Term, g: Term, f: Term): Term =>
  appG(globalRef('Simplicial.__faceCompByN'), n, p, q, g, f);

/** Left identity theorem: `∀ p n (f : F(p, n)), faceComp(p, n, n, faceId(n), f) = f`. */
// At the empty face the composition returns tt. In a computational
// family it takes the contraction of Unit to identify it with f.
const emptyFaceLaw = (computational: boolean) => computational
  ? appG(globalRef('Unit.isProp'), tt)
  : lamG('_', unitG, () => refl(unitG, tt));

const faceIdLeftByN = (computational: boolean): Term => lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) =>
      piG('p', natG, (p) =>
        piG('f', simplexFaceCodeG(p, vn), (f) =>
          eqG(simplexFaceCodeG(p, vn), faceComp(p, vn, vn, faceId(vn), f), f),
        ),
      ),
    lamG('p', natG, (p) =>
      natElim(
        'np0',
        (vp) =>
          piG('f', simplexFaceCodeG(vp, zero), (f) =>
            eqG(simplexFaceCodeG(vp, zero), faceComp(vp, zero, zero, faceNil, f), f),
          ),
        emptyFaceLaw(computational),
        ['pp', '_'],
        (pp) =>
          lamG('f', emptyG, (f) =>
            emptyElim(
              eqG(simplexFaceCodeG(succ(pp), zero), faceComp(succ(pp), zero, zero, faceNil, f), f),
              f,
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
            piG('f', simplexFaceCodeG(vp, succ(nPred)), (f) =>
              eqG(
                simplexFaceCodeG(vp, succ(nPred)),
                faceComp(vp, succ(nPred), succ(nPred), faceId(succ(nPred)), f),
                f,
              ),
            ),
          lamG('f0', simplexFaceCodeG(zero, nPred), (f0) => appG(ih, zero, f0)),
          ['pPred', '_'],
          (pPred) => {
            const sTy = simplexFaceCodeG(succ(pPred), nPred);
            const kTy = simplexFaceCodeG(pPred, nPred);
            const sumTy = sumG(sTy, kTy);
            return lamG('fS', sumTy, (fS) =>
              sumElim(
                sTy,
                kTy,
                'vf',
                (vf) =>
                  eqG(
                    sumTy,
                    faceComp(succ(pPred), succ(nPred), succ(nPred), faceId(succ(nPred)), vf),
                    vf,
                  ),
                'fSkip',
                (fSkip) =>
                  eqAp(
                    sTy,
                    sumTy,
                    lamG('u', sTy, (u) => inl(sTy, kTy, u)),
                    faceComp(succ(pPred), nPred, nPred, faceId(nPred), fSkip),
                    fSkip,
                    appG(ih, succ(pPred), fSkip),
                  ),
                'fKeep',
                (fKeep) =>
                  eqAp(
                    kTy,
                    sumTy,
                    lamG('v', kTy, (v) => inr(sTy, kTy, v)),
                    faceComp(pPred, nPred, nPred, faceId(nPred), fKeep),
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

const byFaceSize = (proof: Term) =>
  lamG('p', natG, p => lamG('n', natG, n => appG(proof, n, p)));

export const faceIdLeftByNProof = faceIdLeftByN(false);
export const faceIdLeftCat1Proof = byFaceSize(faceIdLeftByNProof);

/** Right identity theorem: `∀ q n (g : F(q, n)), faceComp(q, q, n, g, faceId(q)) = g`. */
const faceIdRightByN = (computational: boolean): Term => lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) =>
      piG('q', natG, (q) =>
        piG('g', simplexFaceCodeG(q, vn), (g) =>
          eqG(simplexFaceCodeG(q, vn), faceComp(q, q, vn, g, faceId(q)), g),
        ),
      ),
    lamG('q', natG, (q) =>
      natElim(
        'nq0',
        (vq) =>
          piG('g', simplexFaceCodeG(vq, zero), (g) =>
            eqG(simplexFaceCodeG(vq, zero), faceComp(vq, vq, zero, g, faceId(vq)), g),
          ),
        emptyFaceLaw(computational),
        ['qp', '_'],
        (qp) =>
          lamG('g', emptyG, (g) =>
            emptyElim(
              eqG(simplexFaceCodeG(succ(qp), zero), faceComp(succ(qp), succ(qp), zero, g, faceId(succ(qp))), g),
              g,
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
            piG('g', simplexFaceCodeG(vq, succ(nPred)), (g) =>
              eqG(
                simplexFaceCodeG(vq, succ(nPred)),
                faceComp(vq, vq, succ(nPred), g, faceId(vq)),
                g,
              ),
            ),
          lamG('g0', simplexFaceCodeG(zero, nPred), (g0) => appG(ih, zero, g0)),
          ['qPred', '_'],
          (qPred) => {
            const sTy = simplexFaceCodeG(succ(qPred), nPred);
            const kTy = simplexFaceCodeG(qPred, nPred);
            const sumTy = sumG(sTy, kTy);
            return lamG('gS', sumTy, (gS) =>
              sumElim(
                sTy,
                kTy,
                'vg',
                (vg) => eqG(sumTy, faceComp(succ(qPred), succ(qPred), succ(nPred), vg, faceId(succ(qPred))), vg),
                'gSkip',
                (gSkip) =>
                  eqAp(
                    sTy,
                    sumTy,
                    lamG('u', sTy, (u) => inl(sTy, kTy, u)),
                    faceComp(succ(qPred), succ(qPred), nPred, gSkip, faceId(succ(qPred))),
                    gSkip,
                    appG(ih, succ(qPred), gSkip),
                  ),
                'gKeep',
                (gKeep) =>
                  eqAp(
                    kTy,
                    sumTy,
                    lamG('v', kTy, (v) => inr(sTy, kTy, v)),
                    faceComp(qPred, qPred, nPred, gKeep, faceId(qPred)),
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

export const faceIdRightByNProof = faceIdRightByN(false);
export const faceIdRightCat1Proof = byFaceSize(faceIdRightByNProof);

/** Associativity theorem: `h ∘ (g ∘ f) = (h ∘ g) ∘ f`. */
export const faceAssocByNProof: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) =>
      piG('p', natG, (p) =>
        piG('q', natG, (q) =>
          piG('r', natG, (r) =>
            piG('h', simplexFaceCodeG(r, vn), (h) =>
              piG('g', simplexFaceCodeG(q, r), (g) =>
                piG('f', simplexFaceCodeG(p, q), (f) =>
                  eqG(
                    simplexFaceCodeG(p, vn),
                    faceComp(p, r, vn, h, faceComp(p, q, r, g, f)),
                    faceComp(p, q, vn, faceComp(q, r, vn, h, g), f),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    // Base `n = 0`:
    lamG('p', natG, (p) =>
      lamG('q', natG, (q) =>
        lamG('r', natG, (r) =>
          natElim(
            'nr0',
            (vr) =>
              piG('h', simplexFaceCodeG(vr, zero), (h) =>
                piG('g', simplexFaceCodeG(q, vr), (g) =>
                  piG('f', simplexFaceCodeG(p, q), (f) =>
                    eqG(
                      simplexFaceCodeG(p, zero),
                      faceComp(p, vr, zero, h, faceComp(p, q, vr, g, f)),
                      faceComp(p, q, zero, faceComp(q, vr, zero, h, g), f),
                    ),
                  ),
                ),
              ),
            lamG('h0', unitG, (h0) =>
              natElim(
                'nq00',
                (vq) =>
                  piG('g', simplexFaceCodeG(vq, zero), (g) =>
                    piG('f', simplexFaceCodeG(p, vq), (f) =>
                      eqG(
                        simplexFaceCodeG(p, zero),
                        faceComp(p, zero, zero, h0, faceComp(p, vq, zero, g, f)),
                        faceComp(p, vq, zero, faceComp(vq, zero, zero, h0, g), f),
                      ),
                    ),
                  ),
                lamG('g0', unitG, (g0) =>
                  natElim(
                    'np00',
                    (vp) =>
                      piG('f', simplexFaceCodeG(vp, zero), (f) =>
                        eqG(
                          simplexFaceCodeG(vp, zero),
                          faceComp(vp, zero, zero, h0, faceComp(vp, zero, zero, g0, f)),
                          faceComp(vp, zero, zero, faceComp(zero, zero, zero, h0, g0), f),
                        ),
                      ),
                    lamG('_f0', unitG, () => refl(unitG, tt)),
                    ['pp', '_'],
                    (pp) =>
                      lamG('fE', emptyG, (fE) =>
                        emptyElim(
                          eqG(
                            simplexFaceCodeG(succ(pp), zero),
                            faceComp(succ(pp), zero, zero, h0, faceComp(succ(pp), zero, zero, g0, fE)),
                            faceComp(succ(pp), zero, zero, faceComp(zero, zero, zero, h0, g0), fE),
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
                    lamG('f', simplexFaceCodeG(p, succ(qp)), (f) =>
                      emptyElim(
                        eqG(
                          simplexFaceCodeG(p, zero),
                          faceComp(p, zero, zero, h0, faceComp(p, succ(qp), zero, gE, f)),
                          faceComp(p, succ(qp), zero, faceComp(succ(qp), zero, zero, h0, gE), f),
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
                lamG('g', simplexFaceCodeG(q, succ(rp)), (g) =>
                  lamG('f', simplexFaceCodeG(p, q), (f) =>
                    emptyElim(
                      eqG(
                        simplexFaceCodeG(p, zero),
                        faceComp(p, succ(rp), zero, hE, faceComp(p, q, succ(rp), g, f)),
                        faceComp(p, q, zero, faceComp(q, succ(rp), zero, hE, g), f),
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
    // Step `n = succ nPred`:
    ['nPred', 'ih'],
    (nPred, ih) =>
      lamG('p', natG, (p) =>
        lamG('q', natG, (q) =>
          lamG('r', natG, (r) =>
            natElim(
              'nrS',
              (vr) =>
                piG('h', simplexFaceCodeG(vr, succ(nPred)), (h) =>
                  piG('g', simplexFaceCodeG(q, vr), (g) =>
                    piG('f', simplexFaceCodeG(p, q), (f) =>
                      eqG(
                        simplexFaceCodeG(p, succ(nPred)),
                        faceComp(p, vr, succ(nPred), h, faceComp(p, q, vr, g, f)),
                        faceComp(p, q, succ(nPred), faceComp(q, vr, succ(nPred), h, g), f),
                      ),
                    ),
                  ),
                ),
              // `r = 0`:
              lamG('h0', simplexFaceCodeG(zero, nPred), (h0) =>
                natElim(
                  'nqS0',
                  (vq) =>
                    piG('g', simplexFaceCodeG(vq, zero), (g) =>
                      piG('f', simplexFaceCodeG(p, vq), (f) =>
                        eqG(
                          simplexFaceCodeG(p, succ(nPred)),
                          faceComp(p, zero, succ(nPred), h0, faceComp(p, vq, zero, g, f)),
                          faceComp(p, vq, succ(nPred), faceComp(vq, zero, succ(nPred), h0, g), f),
                        ),
                      ),
                    ),
                  lamG('g0', unitG, (g0) =>
                    natElim(
                      'npS00',
                      (vp) =>
                        piG('f', simplexFaceCodeG(vp, zero), (f) =>
                          eqG(
                            simplexFaceCodeG(vp, succ(nPred)),
                            faceComp(vp, zero, succ(nPred), h0, faceComp(vp, zero, zero, g0, f)),
                            faceComp(vp, zero, succ(nPred), faceComp(zero, zero, succ(nPred), h0, g0), f),
                          ),
                        ),
                      lamG('f0', unitG, (f0) => appG(ih, zero, zero, zero, h0, g0, f0)),
                      ['pp', '_'],
                      (pp) =>
                        lamG('fE', emptyG, (fE) =>
                          emptyElim(
                            eqG(
                              simplexFaceCodeG(succ(pp), succ(nPred)),
                              faceComp(succ(pp), zero, succ(nPred), h0, faceComp(succ(pp), zero, zero, g0, fE)),
                              faceComp(succ(pp), zero, succ(nPred), faceComp(zero, zero, succ(nPred), h0, g0), fE),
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
                      lamG('f', simplexFaceCodeG(p, succ(qp)), (f) =>
                        emptyElim(
                          eqG(
                            simplexFaceCodeG(p, succ(nPred)),
                            faceComp(p, zero, succ(nPred), h0, faceComp(p, succ(qp), zero, gE, f)),
                            faceComp(p, succ(qp), succ(nPred), faceComp(succ(qp), zero, succ(nPred), h0, gE), f),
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
                const hSkipTy = simplexFaceCodeG(succ(rPred), nPred);
                const hKeepTy = simplexFaceCodeG(rPred, nPred);
                return lamG('hS', sumG(hSkipTy, hKeepTy), (hS) =>
                  sumElim(
                    hSkipTy,
                    hKeepTy,
                    'vh',
                    (vh) =>
                      piG('g', simplexFaceCodeG(q, succ(rPred)), (g) =>
                        piG('f', simplexFaceCodeG(p, q), (f) =>
                          eqG(
                            simplexFaceCodeG(p, succ(nPred)),
                            faceComp(p, succ(rPred), succ(nPred), vh, faceComp(p, q, succ(rPred), g, f)),
                            faceComp(p, q, succ(nPred), faceComp(q, succ(rPred), succ(nPred), vh, g), f),
                          ),
                        ),
                      ),
                    // `h = inl hSkip`:
                    'hSkip',
                    (hSkip) =>
                      natElim(
                        'nqHSkip',
                        (vq) =>
                          piG('g', simplexFaceCodeG(vq, succ(rPred)), (g) =>
                            piG('f', simplexFaceCodeG(p, vq), (f) =>
                              eqG(
                                simplexFaceCodeG(p, succ(nPred)),
                                faceComp(p, succ(rPred), succ(nPred), inl(hSkipTy, hKeepTy, hSkip), faceComp(p, vq, succ(rPred), g, f)),
                                faceComp(p, vq, succ(nPred), faceComp(vq, succ(rPred), succ(nPred), inl(hSkipTy, hKeepTy, hSkip), g), f),
                              ),
                            ),
                          ),
                        // `q = 0`:
                        lamG('g0', simplexFaceCodeG(zero, rPred), (g0) =>
                          natElim(
                            'npHSkip0',
                            (vp) =>
                              piG('f', simplexFaceCodeG(vp, zero), (f) =>
                                eqG(
                                  simplexFaceCodeG(vp, succ(nPred)),
                                  faceComp(vp, succ(rPred), succ(nPred), inl(hSkipTy, hKeepTy, hSkip), faceComp(vp, zero, succ(rPred), g0, f)),
                                  faceComp(vp, zero, succ(nPred), faceComp(zero, succ(rPred), succ(nPred), inl(hSkipTy, hKeepTy, hSkip), g0), f),
                                ),
                              ),
                            lamG('f0', unitG, (f0) => appG(ih, zero, zero, succ(rPred), hSkip, g0, f0)),
                            ['pp', '_'],
                            (pp) =>
                              lamG('fE', emptyG, (fE) =>
                                emptyElim(
                                  eqG(
                                    simplexFaceCodeG(succ(pp), succ(nPred)),
                                    faceComp(succ(pp), succ(rPred), succ(nPred), inl(hSkipTy, hKeepTy, hSkip), faceComp(succ(pp), zero, succ(rPred), g0, fE)),
                                    faceComp(succ(pp), zero, succ(nPred), faceComp(zero, succ(rPred), succ(nPred), inl(hSkipTy, hKeepTy, hSkip), g0), fE),
                                  ),
                                  fE,
                                ),
                              ),
                            p,
                          ),
                        ),
                        // `q = succ qPred`:
                        ['qPred', '_'],
                        (qPred) =>
                          lamG('g', simplexFaceCodeG(succ(qPred), succ(rPred)), (g) =>
                            lamG('f', simplexFaceCodeG(p, succ(qPred)), (f) =>
                              eqAp(
                                simplexFaceCodeG(p, nPred),
                                simplexFaceCodeG(p, succ(nPred)),
                                lamG('u', simplexFaceCodeG(p, nPred), (u) => faceSkip(p, nPred, u)),
                                faceComp(p, succ(rPred), nPred, hSkip, faceComp(p, succ(qPred), succ(rPred), g, f)),
                                faceComp(p, succ(qPred), nPred, faceComp(succ(qPred), succ(rPred), nPred, hSkip, g), f),
                                appG(ih, p, succ(qPred), succ(rPred), hSkip, g, f),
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
                          piG('g', simplexFaceCodeG(vq, succ(rPred)), (g) =>
                            piG('f', simplexFaceCodeG(p, vq), (f) =>
                              eqG(
                                simplexFaceCodeG(p, succ(nPred)),
                                faceComp(p, succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), faceComp(p, vq, succ(rPred), g, f)),
                                faceComp(p, vq, succ(nPred), faceComp(vq, succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), g), f),
                              ),
                            ),
                          ),
                        // `q = 0`:
                        lamG('g0', simplexFaceCodeG(zero, rPred), (g0) =>
                          natElim(
                            'npHKeep0',
                            (vp) =>
                              piG('f', simplexFaceCodeG(vp, zero), (f) =>
                                eqG(
                                  simplexFaceCodeG(vp, succ(nPred)),
                                  faceComp(vp, succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), faceComp(vp, zero, succ(rPred), g0, f)),
                                  faceComp(vp, zero, succ(nPred), faceComp(zero, succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), g0), f),
                                ),
                              ),
                            lamG('f0', unitG, (f0) => appG(ih, zero, zero, rPred, hKeep, g0, f0)),
                            ['pp', '_'],
                            (pp) =>
                              lamG('fE', emptyG, (fE) =>
                                emptyElim(
                                  eqG(
                                    simplexFaceCodeG(succ(pp), succ(nPred)),
                                    faceComp(succ(pp), succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), faceComp(succ(pp), zero, succ(rPred), g0, fE)),
                                    faceComp(succ(pp), zero, succ(nPred), faceComp(zero, succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), g0), fE),
                                  ),
                                  fE,
                                ),
                              ),
                            p,
                          ),
                        ),
                        // `q = succ qPred`:
                        ['qPred', '_'],
                        (qPred) => {
                          const gSkipTy = simplexFaceCodeG(succ(qPred), rPred);
                          const gKeepTy = simplexFaceCodeG(qPred, rPred);
                          return lamG('gS', sumG(gSkipTy, gKeepTy), (gS) =>
                            sumElim(
                              gSkipTy,
                              gKeepTy,
                              'vg',
                              (vg) =>
                                piG('f', simplexFaceCodeG(p, succ(qPred)), (f) =>
                                  eqG(
                                    simplexFaceCodeG(p, succ(nPred)),
                                    faceComp(p, succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), faceComp(p, succ(qPred), succ(rPred), vg, f)),
                                    faceComp(p, succ(qPred), succ(nPred), faceComp(succ(qPred), succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), vg), f),
                                  ),
                                ),
                              // `g = inl gSkip`:
                              'gSkip',
                              (gSkip) =>
                                natElim(
                                  'npGSkip',
                                  (vp) =>
                                    piG('f', simplexFaceCodeG(vp, succ(qPred)), (f) =>
                                      eqG(
                                        simplexFaceCodeG(vp, succ(nPred)),
                                        faceComp(vp, succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), faceComp(vp, succ(qPred), succ(rPred), inl(gSkipTy, gKeepTy, gSkip), f)),
                                        faceComp(vp, succ(qPred), succ(nPred), faceComp(succ(qPred), succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), inl(gSkipTy, gKeepTy, gSkip)), f),
                                      ),
                                    ),
                                  lamG('f0', simplexFaceCodeG(zero, qPred), (f0) =>
                                    appG(ih, zero, succ(qPred), rPred, hKeep, gSkip, f0),
                                  ),
                                  ['pPred', '_'],
                                  (pPred) => {
                                    const outSkipTy = simplexFaceCodeG(succ(pPred), nPred);
                                    const outKeepTy = simplexFaceCodeG(pPred, nPred);
                                    return lamG('fS', simplexFaceCodeG(succ(pPred), succ(qPred)), (fS) =>
                                      eqAp(
                                        outSkipTy,
                                        sumG(outSkipTy, outKeepTy),
                                        lamG('u', outSkipTy, (u) => inl(outSkipTy, outKeepTy, u)),
                                        faceComp(succ(pPred), rPred, nPred, hKeep, faceComp(succ(pPred), succ(qPred), rPred, gSkip, fS)),
                                        faceComp(succ(pPred), succ(qPred), nPred, faceComp(succ(qPred), rPred, nPred, hKeep, gSkip), fS),
                                        appG(ih, succ(pPred), succ(qPred), rPred, hKeep, gSkip, fS),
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
                                    piG('f', simplexFaceCodeG(vp, succ(qPred)), (f) =>
                                      eqG(
                                        simplexFaceCodeG(vp, succ(nPred)),
                                        faceComp(vp, succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), faceComp(vp, succ(qPred), succ(rPred), inr(gSkipTy, gKeepTy, gKeep), f)),
                                        faceComp(vp, succ(qPred), succ(nPred), faceComp(succ(qPred), succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), inr(gSkipTy, gKeepTy, gKeep)), f),
                                      ),
                                    ),
                                  lamG('f0', simplexFaceCodeG(zero, qPred), (f0) =>
                                    appG(ih, zero, qPred, rPred, hKeep, gKeep, f0),
                                  ),
                                  ['pPred', '_'],
                                  (pPred) => {
                                    const fSkipTy = simplexFaceCodeG(succ(pPred), qPred);
                                    const fKeepTy = simplexFaceCodeG(pPred, qPred);
                                    const outSkipTy = simplexFaceCodeG(succ(pPred), nPred);
                                    const outKeepTy = simplexFaceCodeG(pPred, nPred);
                                    return lamG('fS', sumG(fSkipTy, fKeepTy), (fS) =>
                                      sumElim(
                                        fSkipTy,
                                        fKeepTy,
                                        'vf',
                                        (vf) =>
                                          eqG(
                                            sumG(outSkipTy, outKeepTy),
                                            faceComp(succ(pPred), succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), faceComp(succ(pPred), succ(qPred), succ(rPred), inr(gSkipTy, gKeepTy, gKeep), vf)),
                                            faceComp(succ(pPred), succ(qPred), succ(nPred), faceComp(succ(qPred), succ(rPred), succ(nPred), inr(hSkipTy, hKeepTy, hKeep), inr(gSkipTy, gKeepTy, gKeep)), vf),
                                          ),
                                        'fSkip',
                                        (fSkip) =>
                                          eqAp(
                                            outSkipTy,
                                            sumG(outSkipTy, outKeepTy),
                                            lamG('u', outSkipTy, (u) => inl(outSkipTy, outKeepTy, u)),
                                            faceComp(succ(pPred), rPred, nPred, hKeep, faceComp(succ(pPred), qPred, rPred, gKeep, fSkip)),
                                            faceComp(succ(pPred), qPred, nPred, faceComp(qPred, rPred, nPred, hKeep, gKeep), fSkip),
                                            appG(ih, succ(pPred), qPred, rPred, hKeep, gKeep, fSkip),
                                          ),
                                        'fKeep',
                                        (fKeep) =>
                                          eqAp(
                                            outKeepTy,
                                            sumG(outSkipTy, outKeepTy),
                                            lamG('v', outKeepTy, (v) => inr(outSkipTy, outKeepTy, v)),
                                            faceComp(pPred, rPred, nPred, hKeep, faceComp(pPred, qPred, rPred, gKeep, fKeep)),
                                            faceComp(pPred, qPred, nPred, faceComp(qPred, rPred, nPred, hKeep, gKeep), fKeep),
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

export const faceAssocCat1Proof: Term = lamG('p', natG, (p) =>
  lamG('q', natG, (q) =>
    lamG('r', natG, (r) =>
      lamG('n', natG, (n) => appG(faceAssocByNProof, n, p, q, r)),
    ),
  ),
);

/** Augmented Semi-Simplex Category `DeltaInjCat1 : Cat1` (`Obj = Nat`, `Hom = SimplexFaceCode`). */
export const deltaInjCat1Body: Term = mkCat1(
  natG,
  globalRef('Simplicial.FaceCode'),
  globalRef('Simplicial.faceId'),
  globalRef('Simplicial.faceComp'),
  globalRef('Simplicial.faceIdLeft'),
  globalRef('Simplicial.faceIdRight'),
  globalRef('Simplicial.faceAssoc'),
);

export const deltaInjCat1: Term = globalRef('Simplicial.DeltaInjCat1');

/**
 * **Decalage Endofunctor** `decalageFunctor1 : Functor1(DeltaInjCat1, DeltaInjCat1)`:
 * Sends `p |-> succ p` on objects and `f : Face(p, q) |-> faceKeep(p, q, f)` on morphisms;
 * both `map_id` and `map_comp` hold **judgmentally by `refl`**!
 */
export const decalageFunctor1: Term = pairG(
  'map0',
  arrG(natG, natG),
  (m0) =>
    sigmaG(
      'map1',
      piG('p', natG, (p) =>
        piG('q', natG, (q) =>
          arrG(simplexFaceCodeG(p, q), simplexFaceCodeG(appG(m0, p), appG(m0, q))),
        ),
      ),
      (m1) =>
        prodG(
          piG('p', natG, (p) =>
            eqG(
              simplexFaceCodeG(appG(m0, p), appG(m0, p)),
              appG(m1, p, p, faceId(p)),
              faceId(appG(m0, p)),
            ),
          ),
          piG('p', natG, (p) =>
            piG('q', natG, (q) =>
              piG('n', natG, (n) =>
                piG('g', simplexFaceCodeG(q, n), (g) =>
                  piG('f', simplexFaceCodeG(p, q), (f) =>
                    eqG(
                      simplexFaceCodeG(appG(m0, p), appG(m0, n)),
                      appG(m1, p, n, faceComp(p, q, n, g, f)),
                      faceComp(
                        appG(m0, p),
                        appG(m0, q),
                        appG(m0, n),
                        appG(m1, q, n, g),
                        appG(m1, p, q, f),
                      ),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
    ),
  lamG('p', natG, (p) => succ(p)),
  pairG(
    'map1',
    piG('p', natG, (p) =>
      piG('q', natG, (q) => arrG(simplexFaceCodeG(p, q), simplexFaceCodeG(succ(p), succ(q)))),
    ),
    (m1) =>
      prodG(
        piG('p', natG, (p) =>
          eqG(
            simplexFaceCodeG(succ(p), succ(p)),
            appG(m1, p, p, faceId(p)),
            faceId(succ(p)),
          ),
        ),
        piG('p', natG, (p) =>
          piG('q', natG, (q) =>
            piG('n', natG, (n) =>
              piG('g', simplexFaceCodeG(q, n), (g) =>
                piG('f', simplexFaceCodeG(p, q), (f) =>
                  eqG(
                    simplexFaceCodeG(succ(p), succ(n)),
                    appG(m1, p, n, faceComp(p, q, n, g, f)),
                    faceComp(succ(p), succ(q), succ(n), appG(m1, q, n, g), appG(m1, p, q, f)),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    faceKeepFn,
    pairNonDepG(
      piG('p', natG, (p) =>
        eqG(simplexFaceCodeG(succ(p), succ(p)), faceKeep(p, p, faceId(p)), faceId(succ(p))),
      ),
      piG('p', natG, (p) =>
        piG('q', natG, (q) =>
          piG('n', natG, (n) =>
            piG('g', simplexFaceCodeG(q, n), (g) =>
              piG('f', simplexFaceCodeG(p, q), (f) =>
                eqG(
                  simplexFaceCodeG(succ(p), succ(n)),
                  faceKeep(p, n, faceComp(p, q, n, g, f)),
                  faceComp(succ(p), succ(q), succ(n), faceKeep(q, n, g), faceKeep(p, q, f)),
                ),
              ),
            ),
          ),
        ),
      ),
      lamG('p', natG, (p) => refl(simplexFaceCodeG(succ(p), succ(p)), faceId(succ(p)))),
      lamG('p', natG, (p) =>
        lamG('q', natG, (q) =>
          lamG('n', natG, (n) =>
            lamG('g', simplexFaceCodeG(q, n), (g) =>
              lamG('f', simplexFaceCodeG(p, q), (f) =>
                refl(simplexFaceCodeG(succ(p), succ(n)), faceKeep(p, n, faceComp(p, q, n, g, f))),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

/**
 * **Boundary Non-Inhabitation Theorem (`faceCodeGtEmptyProof`, `NC-11a` Guard)**:
 * For every `n, d : Nat`, `SimplexFaceCode(succ (n + d), n) -> Empty`!
 */
const natAddFn: Term = lamG('a', natG, (a) =>
  lamG('b', natG, (b) =>
    natElim('na', () => natG, b, ['_k', 'ih'], (_k, ih) => succ(ih), a),
  ),
);

const natAddSuccRightProof: Term = lamG('n', natG, (n) =>
  lamG('d', natG, (d) =>
    natElim(
      'nn',
      (vn) => eqG(natG, appG(natAddFn, vn, succ(d)), succ(appG(natAddFn, vn, d))),
      refl(natG, succ(d)),
      ['_nPred', 'ih'],
      (_nPred, ih) =>
        eqAp(
          natG,
          natG,
          lamG('x', natG, (x) => succ(x)),
          appG(natAddFn, _nPred, succ(d)),
          succ(appG(natAddFn, _nPred, d)),
          ih,
        ),
      n,
    ),
  ),
);

export const faceCodeGtEmptyTy: Term = piG('n', natG, (n) =>
  piG('d', natG, (d) =>
    arrG(simplexFaceCodeG(succ(appG(natAddFn, n, d)), n), emptyG),
  ),
);

export const faceCodeGtEmptyProof: Term = lamG('n', natG, (n) =>
  natElim(
    'nn',
    (vn) => piG('d', natG, (d) => arrG(simplexFaceCodeG(succ(appG(natAddFn, vn, d)), vn), emptyG)),
    lamG('_d', natG, () => lamG('f', emptyG, (f) => f)),
    ['nPred', 'ih'],
    (nPred, ih) =>
      lamG('d', natG, (d) => {
        const pInner = succ(appG(natAddFn, nPred, d));
        const sTy = simplexFaceCodeG(succ(pInner), nPred);
        const kTy = simplexFaceCodeG(pInner, nPred);
        return lamG('f', sumG(sTy, kTy), (f) =>
          sumElim(
            sTy,
            kTy,
            '_s',
            () => emptyG,
            'fSkip',
            (fSkip) => {
              // Transport `fSkip : F(succ(succ(nPred + d)), nPred)` along `sym(natAddSuccRight)`
              // to `F(succ(nPred + succ d), nPred)`, then apply `ih(succ d)`!
              const transported = eqJ(
                natG,
                succ(appG(natAddFn, nPred, d)),
                ['x', '_eq'],
                (x) => simplexFaceCodeG(succ(x), nPred),
                fSkip,
                appG(natAddFn, nPred, succ(d)),
                eqSym(
                  natG,
                  appG(natAddFn, nPred, succ(d)),
                  succ(appG(natAddFn, nPred, d)),
                  appG(natAddSuccRightProof, nPred, d),
                ),
              );
              return appG(ih, succ(d), transported);
            },
            'fKeep',
            (fKeep) => appG(ih, d, fKeep),
            f,
          ),
        );
      }),
    n,
  ),
);

// ============================================================================
// 3. Native Dependent Simplices via Iterated `PathOut` (`StrictCat 0`, `0` Axioms!)
// ============================================================================

/** `S_1(C, x0) := PathOut(C, x0)` (category of outgoing 1-simplices from `x0`). */
export function simplex1Cat(level: number, C: CatTerm, x0: Term): CatTerm {
  return pathOutCat(level, C, x0);
}

/** `S_2(C, x0, e01) := PathOut(PathOut(C, x0), e01)` (category of directed 2-simplices on `e01`). */
export function simplex2Cat(level: number, C: CatTerm, x0: Term, e01: Term): CatTerm {
  return pathOutCat(level, simplex1Cat(level, C, x0), e01);
}

/**
 * Construct a native 2-simplex `t012 : Obj(S_2(C, x0, (x1, p01)))` from vertices `(x0, x1, x2)`,
 * edges `(p01, p12, p02)`, and directed 2-cell filler `α012 : Hom_{Hom_C(x0, x2)}(p12 ∘ p01, p02)`!
 */
export function mkSimplex2(
  level: number,
  C: CatTerm,
  x0: Term,
  x1: Term,
  x2: Term,
  p01: Term,
  p12: Term,
  p02: Term,
  alpha012: Term,
): Term {
  const s1 = simplex1Cat(level, C, x0);
  const e01 = pathOutObj(level, C, x0, x1, p01);
  const e02 = pathOutObj(level, C, x0, x2, p02);
  const q012 = pairG(
    'p12',
    objGrpd(homCat(C, x1, x2)),
    (vp12) => objGrpd(homCat(homCat(C, x0, x2), compCell(C, x0, x1, x2, vp12, p01), p02)),
    p12,
    alpha012,
  );
  return pathOutObj(level, s1, e01, e02, q012);
}

/** Native 2-simplex projections: `(x2, p02, p12, alpha012)` — all compute judgmentally by `refl`! */
export const simplex2Vertex2 = (t012: Term): Term => fstG(fstG(t012));
export const simplex2Edge02 = (t012: Term): Term => sndG(fstG(t012));
export const simplex2Edge12 = (t012: Term): Term => fstG(sndG(t012));
export const simplex2FillerAlpha012 = (t012: Term): Term => sndG(sndG(t012));

/**
 * Judgmental 2-simplex dependent-Hom unpacking theorem (proved by `refl`!):
 * `simplex2FillerAlpha012(mkSimplex2(...)) ≡ alpha012` for any `C : StrictCat 0`!
 */
export const simplex2UnpackBetaTy: Term = piG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return piG('x0', objGrpd(C), (x0) =>
    piG('x1', objGrpd(C), (x1) =>
      piG('x2', objGrpd(C), (x2) =>
        piG('p01', objGrpd(homCat(C, x0, x1)), (p01) =>
          piG('p12', objGrpd(homCat(C, x1, x2)), (p12) =>
            piG('p02', objGrpd(homCat(C, x0, x2)), (p02) => {
              const fillerTy = objGrpd(homCat(homCat(C, x0, x2), compCell(C, x0, x1, x2, p12, p01), p02));
              return piG('alpha', fillerTy, (alpha) =>
                eqG(
                  fillerTy,
                  simplex2FillerAlpha012(mkSimplex2(0, C, x0, x1, x2, p01, p12, p02, alpha)),
                  alpha,
                ),
              );
            }),
          ),
        ),
      ),
    ),
  );
});

export const simplex2UnpackBetaProof: Term = lamG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return lamG('x0', objGrpd(C), (x0) =>
    lamG('x1', objGrpd(C), (x1) =>
      lamG('x2', objGrpd(C), (x2) =>
        lamG('p01', objGrpd(homCat(C, x0, x1)), (p01) =>
          lamG('p12', objGrpd(homCat(C, x1, x2)), (p12) =>
            lamG('p02', objGrpd(homCat(C, x0, x2)), (p02) => {
              const fillerTy = objGrpd(homCat(homCat(C, x0, x2), compCell(C, x0, x1, x2, p12, p01), p02));
              return lamG('alpha', fillerTy, (alpha) => refl(fillerTy, alpha));
            }),
          ),
        ),
      ),
    ),
  );
});

/**
 * **4-Face Tetrahedron Extraction (`tetrahedronFacesTheorem`, Chapter 29 §29.4)**:
 * Given any 3-simplex `Θ : Obj(Hom_{S_2(C, x0, e01)}(t012, t013))`, extracts BOTH
 * missing triangular faces:
 *   - Face `023` (`t023 : Obj(S_2(C, x0, e02))`) via outer `PathOut` projection `π_1[Θ] = fstG(Θ)`,
 *   - Face `123` (`t123 : Obj(S_2(C, x1, e12))`) via inner `Hom`-of-`Sigma` base projection `fstG(sndG(Θ))`!
 */
export function tetrahedronFace023(
  level: number,
  C: CatTerm,
  x0: Term,
  e01: Term,
  t012: Term,
  t013: Term,
  theta: Term,
): Term {
  const s1 = simplex1Cat(level, C, x0);
  const s2 = simplex2Cat(level, C, x0, e01);
  const e02 = fstG(t012);
  const e03 = fstG(t013);
  const proj02Fun = sigmaFstFun('+', level, s1, homRepFun(level, s1, e01));
  const q023 = fappCell(s2, s1, proj02Fun, t012, t013, theta);
  return pathOutObj(level, s1, e02, e03, q023);
}

export function tetrahedronFace123(
  level: number,
  C: CatTerm,
  x1: Term,
  t012: Term,
  t013: Term,
  theta: Term,
): Term {
  const x2 = simplex2Vertex2(t012);
  const x3 = simplex2Vertex2(t013);
  const p12 = simplex2Edge12(t012);
  const p13 = simplex2Edge12(t013);
  const p23 = fstG(fstG(theta));
  const alpha123 = fstG(sndG(theta));
  return mkSimplex2(level, C, x1, x2, x3, p12, p23, p13, alpha123);
}

export const tetrahedronAllFourFacesTy: Term = piG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return piG('x0', objGrpd(C), (x0) =>
    piG('x1', objGrpd(C), (x1) =>
      piG('p01', objGrpd(homCat(C, x0, x1)), (p01) => {
        const s1 = simplex1Cat(0, C, x0);
        const e01 = pathOutObj(0, C, x0, x1, p01);
        const s2 = simplex2Cat(0, C, x0, e01);
        return piG('t012', objGrpd(s2), (t012) =>
          piG('t013', objGrpd(s2), (t013) =>
            piG('theta', objGrpd(homCat(s2, t012, t013)), () => {
              const e02 = fstG(t012);
              const e12 = pathOutObj(0, C, x1, simplex2Vertex2(t012), simplex2Edge12(t012));
              return prodG(
                objGrpd(s2), // face 012
                prodG(
                  objGrpd(s2), // face 013
                  prodG(
                    objGrpd(simplex2Cat(0, C, x0, e02)), // face 023
                    objGrpd(simplex2Cat(0, C, x1, e12)), // face 123
                  ),
                ),
              );
            }),
          ),
        );
      }),
    ),
  );
});

export const tetrahedronAllFourFacesProof: Term = lamG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return lamG('x0', objGrpd(C), (x0) =>
    lamG('x1', objGrpd(C), (x1) =>
      lamG('p01', objGrpd(homCat(C, x0, x1)), (p01) => {
        const s1 = simplex1Cat(0, C, x0);
        const e01 = pathOutObj(0, C, x0, x1, p01);
        const s2 = simplex2Cat(0, C, x0, e01);
        return lamG('t012', objGrpd(s2), (t012) =>
          lamG('t013', objGrpd(s2), (t013) =>
            lamG('theta', objGrpd(homCat(s2, t012, t013)), (theta) => {
              const e02 = fstG(t012);
              const e12 = pathOutObj(0, C, x1, simplex2Vertex2(t012), simplex2Edge12(t012));
              const f023 = tetrahedronFace023(0, C, x0, e01, t012, t013, theta);
              const f123 = tetrahedronFace123(0, C, x1, t012, t013, theta);
              const ty023 = objGrpd(simplex2Cat(0, C, x0, e02));
              const ty123 = objGrpd(simplex2Cat(0, C, x1, e12));
              return pairNonDepG(
                objGrpd(s2),
                prodG(objGrpd(s2), prodG(ty023, ty123)),
                t012,
                pairNonDepG(
                  objGrpd(s2),
                  prodG(ty023, ty123),
                  t013,
                  pairNonDepG(ty023, ty123, f023, f123),
                ),
              );
            }),
          ),
        );
      }),
    ),
  );
});

/**
 * **Variable-Dimension Recursive Dependent Simplex Tower** `iteratedPathOutPointedFn`:
 * Pointed category `PointedCat := Σ (C : StrictCat 0), Obj C` (`: Grpd 1`).
 * Iterates `(C, x) |-> (PathOut(C, x), reflOut(C, x))` for arbitrary `k : Nat`!
 */
export const pointedStrictCatG: Term = sigmaG('C_u', strictCatU(0), (Cu) =>
  objGrpd(termCat(Cu)),
);

export const iteratedPathOutPointedFn: Term = lamG('k', natG, (k) =>
  lamG('pt', pointedStrictCatG, (pt) =>
    natElim(
      'nk',
      () => pointedStrictCatG,
      pt,
      ['_kPred', 'ih'],
      (_kPred, ih) => {
        const curCat = termCat(fstG(ih));
        const curBase = sndG(ih);
        const nextCat = pathOutCat(0, curCat, curBase);
        const nextBase = reflOutObj(0, curCat, curBase);
        return pairG(
          'C_u',
          strictCatU(0),
          (Cu) => objGrpd(termCat(Cu)),
          catAsTerm(nextCat),
          nextBase,
        );
      },
      k,
    ),
  ),
);

// ============================================================================
// 4. Semisimplicial Nerve of Any `C : StrictCat 0` Along `SimplexFaceCode`!
// ============================================================================

/**
 * Composable chain `SimplexNerve(C, n) : Grpd 0` of `n` vertices (`x_0 -> ... -> x_{n-1}`) in `C`:
 *   - `n = 0`: `Unit`
 *   - `n = succ m`: `Σ (xLast : Obj C), ChainInto(C, m, xLast)`
 * where `ChainInto(C, 0, x0) = Unit`,
 *       `ChainInto(C, succ m', xLast) = Σ (xPrev : Obj C), ChainInto(C, m', xPrev) × Hom_C(xPrev, xLast)`.
 */
export function chainIntoFn(C: CatTerm): Term {
  return lamG('m', natG, (m) =>
    natElim(
      'nm',
      () => arrG(objGrpd(C), grpdU(0)),
      lamG('_x', objGrpd(C), () => unitG),
      ['_mPred', 'recM'],
      (_mPred, recM) =>
        lamG('xLast', objGrpd(C), (xLast) =>
          sigmaG('xPrev', objGrpd(C), (xPrev) =>
            prodG(appG(recM, xPrev), objGrpd(homCat(C, xPrev, xLast))),
          ),
        ),
      m,
    ),
  );
}

export function simplexNerveLevelFn(C: CatTerm): Term {
  const cInto = chainIntoFn(C);
  return lamG('n', natG, (n) =>
    natElim(
      'nn',
      () => grpdU(0),
      unitG,
      ['m', '_'],
      (m) => sigmaG('xLast', objGrpd(C), (xLast) => appG(cInto, m, xLast)),
      n,
    ),
  );
}

/**
 * Helper `chainBeforeG(C, p, z) := Σ (y : Obj C), ChainInto(C, p, y) × Hom_C(y, z)`:
 * An augmented `(p+1)`-chain ending at `y` together with a post-composed arrow `y -> z`.
 */
function chainBeforeG(C: CatTerm, cInto: Term, p: Term, z: Term): Term {
  return sigmaG('y', objGrpd(C), (y) => prodG(appG(cInto, p, y), objGrpd(homCat(C, y, z))));
}

/**
 * Full structural face restriction on `SimplexNerve(C, n)` along ANY `f : SimplexFaceCode(p, n)`!
 *   - Skipping an interior vertex `x_k` composes `acc ∘ arr : x_{k-1} -> z` in `C`!
 *   - Keeping `x_k` emits `x_k` with `acc` and resets the accumulator to `arr : x_{k-1} -> x_k`!
 */
export function nerveRestrictFn(C: CatTerm): Term {
  const cInto = chainIntoFn(C);
  const nerveLvl = simplexNerveLevelFn(C);
  const objC = objGrpd(C);

  // `restrictWithAcc(m) : Π (p : Nat) (xLast z : Obj C), Hom_C(xLast, z) -> ChainInto(C, m, xLast) -> F(succ p, succ m) -> ChainBefore(C, p, z)`
  const restrictWithAccByM = lamG('m', natG, (m) =>
    natElim(
      'nm',
      (vm) =>
        piG('p', natG, (p) =>
          piG('xLast', objC, (xLast) =>
            piG('z', objC, (z) =>
              arrG(
                objGrpd(homCat(C, xLast, z)),
                arrG(
                  appG(cInto, vm, xLast),
                  arrG(simplexFaceCodeG(succ(p), succ(vm)), chainBeforeG(C, cInto, p, z)),
                ),
              ),
            ),
          ),
        ),
      // `m = 0`: `F(succ p, 1) = Sum (F(succ p, 0) = Empty) (F(p, 0))`
      lamG('p', natG, (p) =>
        lamG('x0', objC, (x0) =>
          lamG('z', objC, (z) =>
            lamG('acc', objGrpd(homCat(C, x0, z)), (acc) =>
              lamG('_ch0', unitG, () => {
                const sTy = simplexFaceCodeG(succ(p), zero);
                const kTy = simplexFaceCodeG(p, zero);
                return lamG('code', sumG(sTy, kTy), (code) =>
                  sumElim(
                    sTy,
                    kTy,
                    '_sc',
                    () => chainBeforeG(C, cInto, p, z),
                    'cSkip',
                    (cSkip) => emptyElim(chainBeforeG(C, cInto, p, z), cSkip),
                    'cKeep',
                    (cKeep) =>
                      appG(
                        natElim(
                          'np0',
                          (vp) =>
                            arrG(simplexFaceCodeG(vp, zero), chainBeforeG(C, cInto, vp, z)),
                          lamG('_u', unitG, () =>
                            pairG(
                              'y',
                              objC,
                              (y) => prodG(unitG, objGrpd(homCat(C, y, z))),
                              x0,
                              pairNonDepG(unitG, objGrpd(homCat(C, x0, z)), tt, acc),
                            ),
                          ),
                          ['pp', '_'],
                          (pp) =>
                            lamG('cE', emptyG, (cE) =>
                              emptyElim(chainBeforeG(C, cInto, succ(pp), z), cE),
                            ),
                          p,
                        ),
                        cKeep,
                      ),
                    code,
                  ),
                );
              }),
            ),
          ),
        ),
      ),
      // `m = succ mPred`: `ch = (xPrev, (prevCh, arr : xPrev -> xLast))`
      ['mPred', 'ihM'],
      (mPred, ihM) =>
        lamG('p', natG, (p) =>
          lamG('xLast', objC, (xLast) =>
            lamG('z', objC, (z) =>
              lamG('acc', objGrpd(homCat(C, xLast, z)), (acc) =>
                lamG('ch', appG(cInto, succ(mPred), xLast), (ch) => {
                  const xPrev = fstG(ch);
                  const prevCh = fstG(sndG(ch));
                  const arr = sndG(sndG(ch));
                  const sTy = simplexFaceCodeG(succ(p), succ(mPred));
                  const kTy = simplexFaceCodeG(p, succ(mPred));
                  return lamG('code', sumG(sTy, kTy), (code) =>
                    sumElim(
                      sTy,
                      kTy,
                      '_sc',
                      () => chainBeforeG(C, cInto, p, z),
                      // `skip xLast`: compose `acc ∘ arr : xPrev -> z`!
                      'cSkip',
                      (cSkip) =>
                        appG(
                          ihM,
                          p,
                          xPrev,
                          z,
                          compCell(C, xPrev, xLast, z, acc, arr),
                          prevCh,
                          cSkip,
                        ),
                      // `keep xLast`: split on `p = 0` (done!) vs `p = succ pPred` (recurse with `arr : xPrev -> xLast`)!
                      'cKeep',
                      (cKeep) =>
                        appG(
                          natElim(
                            'npK',
                            (vp) =>
                              arrG(
                                simplexFaceCodeG(vp, succ(mPred)),
                                chainBeforeG(C, cInto, vp, z),
                              ),
                            lamG('_c0', simplexFaceCodeG(zero, succ(mPred)), () =>
                              pairG(
                                'y',
                                objC,
                                (y) => prodG(unitG, objGrpd(homCat(C, y, z))),
                                xLast,
                                pairNonDepG(unitG, objGrpd(homCat(C, xLast, z)), tt, acc),
                              ),
                            ),
                            ['pPred', '_'],
                            (pPred) =>
                              lamG('cSub', simplexFaceCodeG(succ(pPred), succ(mPred)), (cSub) => {
                                const subRes = appG(
                                  ihM,
                                  pPred,
                                  xPrev,
                                  xLast,
                                  arr,
                                  prevCh,
                                  cSub,
                                );
                                const ySub = fstG(subRes);
                                const chSub = fstG(sndG(subRes));
                                const arrToXLast = sndG(sndG(subRes));
                                const builtChain = pairG(
                                  'yPrev',
                                  objC,
                                  (yPrev) => prodG(appG(cInto, pPred, yPrev), objGrpd(homCat(C, yPrev, xLast))),
                                  ySub,
                                  pairNonDepG(
                                    appG(cInto, pPred, ySub),
                                    objGrpd(homCat(C, ySub, xLast)),
                                    chSub,
                                    arrToXLast,
                                  ),
                                );
                                return pairG(
                                  'y',
                                  objC,
                                  (y) => prodG(appG(cInto, succ(pPred), y), objGrpd(homCat(C, y, z))),
                                  xLast,
                                  pairNonDepG(
                                    appG(cInto, succ(pPred), xLast),
                                    objGrpd(homCat(C, xLast, z)),
                                    builtChain,
                                    acc,
                                  ),
                                );
                              }),
                            p,
                          ),
                          cKeep,
                        ),
                      code,
                    ),
                  );
                }),
              ),
            ),
          ),
        ),
      m,
    ),
  );

  return lamG('p', natG, (p) =>
    lamG('n', natG, (n) =>
      natElim(
        'nnR',
        (vn) =>
          arrG(simplexFaceCodeG(p, vn), arrG(appG(nerveLvl, vn), appG(nerveLvl, p))),
        // `n = 0`:
        natElim(
          'npR0',
          (vp) => arrG(simplexFaceCodeG(vp, zero), arrG(unitG, appG(nerveLvl, vp))),
          lamG('_code', unitG, () => lamG('_s', unitG, () => tt)),
          ['pp', '_'],
          (pp) =>
            lamG('cE', emptyG, (cE) =>
              lamG('_s', unitG, () => emptyElim(appG(nerveLvl, succ(pp)), cE)),
            ),
          p,
        ),
        // `n = succ m`:
        ['m', '_'],
        (m) =>
          natElim(
            'npRS',
            (vp) =>
              arrG(
                simplexFaceCodeG(vp, succ(m)),
                arrG(appG(nerveLvl, succ(m)), appG(nerveLvl, vp)),
              ),
            lamG('_code0', simplexFaceCodeG(zero, succ(m)), () =>
              lamG('_s', appG(nerveLvl, succ(m)), () => tt),
            ),
            ['pPred', '_'],
            (pPred) =>
              lamG('code', simplexFaceCodeG(succ(pPred), succ(m)), (code) =>
                lamG('s', appG(nerveLvl, succ(m)), (s) => {
                  const xLast = fstG(s);
                  const ch = sndG(s);
                  const res = appG(
                    restrictWithAccByM,
                    m,
                    pPred,
                    xLast,
                    xLast,
                    idCell(C, xLast),
                    ch,
                    code,
                  );
                  return pairG(
                    'yOut',
                    objC,
                    (yOut) => appG(cInto, pPred, yOut),
                    fstG(res),
                    fstG(sndG(res)),
                  );
                }),
              ),
            p,
          ),
        n,
      ),
    ),
  );
}

/** Construct a 2-simplex `(x0 -p01-> x1 -p12-> x2) : SimplexNerve(C, 3)`. */
export function mkNerveTriangle(
  C: CatTerm,
  x0: Term,
  x1: Term,
  x2: Term,
  p01: Term,
  p12: Term,
): Term {
  const cInto = chainIntoFn(C);
  const objC = objGrpd(C);
  const ch1 = pairG(
    'v0',
    objC,
    (v0) => prodG(unitG, objGrpd(homCat(C, v0, x1))),
    x0,
    pairNonDepG(unitG, objGrpd(homCat(C, x0, x1)), tt, p01),
  );
  const ch2 = pairG(
    'v1',
    objC,
    (v1) => prodG(appG(cInto, natLit(1), v1), objGrpd(homCat(C, v1, x2))),
    x1,
    pairNonDepG(appG(cInto, natLit(1), x1), objGrpd(homCat(C, x1, x2)), ch1, p12),
  );
  return pairG('v2', objC, (v2) => appG(cInto, natLit(2), v2), x2, ch2);
}

/** Construct a 1-simplex `(x0 -p01-> x1) : SimplexNerve(C, 2)`. */
export function mkNerveEdge(C: CatTerm, x0: Term, x1: Term, p01: Term): Term {
  const cInto = chainIntoFn(C);
  const objC = objGrpd(C);
  const ch1 = pairG(
    'v0',
    objC,
    (v0) => prodG(unitG, objGrpd(homCat(C, v0, x1))),
    x0,
    pairNonDepG(unitG, objGrpd(homCat(C, x0, x1)), tt, p01),
  );
  return pairG('v1', objC, (v1) => appG(cInto, natLit(1), v1), x1, ch1);
}

/**
 * **Judgmental Inner-Face Composition Theorem (`nerveInnerFaceComposesProof`, proved by `refl`!)**:
 * Restricting a 2-simplex `(x0 -p01-> x1 -p12-> x2)` in ANY `C : StrictCat 0` along the
 * inner coface `δ_1 = keep(skip(keep(nil)))` (skipping middle vertex `x1`) evaluates
 * **judgmentally** to the composite edge `(x0 -(p12 ∘ p01)-> x2)`!
 */
export const nerveInnerFaceComposesTy: Term = piG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  const nerve2Ty = appG(simplexNerveLevelFn(C), natLit(2));
  const restrict23 = appG(nerveRestrictFn(C), natLit(2), natLit(3));
  const delta1 = cofaceDelta(natLit(2), natLit(1)); // keep top (x2), skip middle (x1), keep bottom (x0)
  return piG('x0', objGrpd(C), (x0) =>
    piG('x1', objGrpd(C), (x1) =>
      piG('x2', objGrpd(C), (x2) =>
        piG('p01', objGrpd(homCat(C, x0, x1)), (p01) =>
          piG('p12', objGrpd(homCat(C, x1, x2)), (p12) =>
            eqG(
              nerve2Ty,
              appG(restrict23, delta1, mkNerveTriangle(C, x0, x1, x2, p01, p12)),
              mkNerveEdge(C, x0, x2, compCell(C, x0, x1, x2, p12, p01)),
            ),
          ),
        ),
      ),
    ),
  );
});

export const nerveInnerFaceComposesProof: Term = lamG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  const nerve2Ty = appG(simplexNerveLevelFn(C), natLit(2));
  return lamG('x0', objGrpd(C), (x0) =>
    lamG('x1', objGrpd(C), (x1) =>
      lamG('x2', objGrpd(C), (x2) =>
        lamG('p01', objGrpd(homCat(C, x0, x1)), (p01) =>
          lamG('p12', objGrpd(homCat(C, x1, x2)), (p12) =>
            refl(nerve2Ty, mkNerveEdge(C, x0, x2, compCell(C, x0, x1, x2, p12, p01))),
          ),
        ),
      ),
    ),
  );
});

// ============================================================================
// 5. `GlobalEnv` & `ElabEnv` Installers for `Cat.Simplicial`
// ============================================================================

const faceIdLeftCat1Ty: Term = piG('p', natG, (p) =>
  piG('n', natG, (n) =>
    piG('f', simplexFaceCodeG(p, n), (f) =>
      eqG(simplexFaceCodeG(p, n), faceComp(p, n, n, faceId(n), f), f),
    ),
  ),
);

const faceIdRightCat1Ty: Term = piG('q', natG, (q) =>
  piG('n', natG, (n) =>
    piG('g', simplexFaceCodeG(q, n), (g) =>
      eqG(simplexFaceCodeG(q, n), faceComp(q, q, n, g, faceId(q)), g),
    ),
  ),
);

const faceAssocCat1Ty: Term = piG('p', natG, (p) =>
  piG('q', natG, (q) =>
    piG('r', natG, (r) =>
      piG('n', natG, (n) =>
        piG('h', simplexFaceCodeG(r, n), (h) =>
          piG('g', simplexFaceCodeG(q, r), (g) =>
            piG('f', simplexFaceCodeG(p, q), (f) =>
              eqG(
                simplexFaceCodeG(p, n),
                faceComp(p, r, n, h, faceComp(p, q, r, g, f)),
                faceComp(p, q, n, faceComp(q, r, n, h, g), f),
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

let cachedDefaultSimplicialGlobals: GlobalEnv | undefined;

export function ensureSimplicialGlobals(globals: GlobalEnv = GlobalEnv.empty()): GlobalEnv {
  if (globals.size === 0 && cachedDefaultSimplicialGlobals) {
    return cachedDefaultSimplicialGlobals;
  }
  if (globals.has('Simplicial.DeltaInjCat1')) {
    return globals;
  }
  let g = globals;
  g = declareDef(g, 'Simplicial.__faceFam', arrG(natG, arrG(natG, grpdU(0))), simplexFaceFamFn);
  g = declareDef(g, 'Simplicial.FaceCode', arrG(natG, arrG(natG, grpdU(0))), simplexFaceHomFn);
  g = declareDef(g, 'Simplicial.faceNil', simplexFaceCodeG(zero, zero), faceNil);
  g = declareDef(
    g,
    'Simplicial.faceSkip',
    piG('p', natG, (p) =>
      piG('n', natG, (n) => arrG(simplexFaceCodeG(p, n), simplexFaceCodeG(p, succ(n)))),
    ),
    faceSkipFn,
  );
  g = declareDef(
    g,
    'Simplicial.faceKeep',
    piG('p', natG, (p) =>
      piG('n', natG, (n) => arrG(simplexFaceCodeG(p, n), simplexFaceCodeG(succ(p), succ(n)))),
    ),
    faceKeepFn,
  );
  g = declareDef(g, 'Simplicial.faceId', piG('n', natG, (n) => simplexFaceCodeG(n, n)), faceIdFn);
  g = declareDef(
    g,
    'Simplicial.cofaceDelta',
    piG('n', natG, (n) => arrG(natG, simplexFaceCodeG(n, succ(n)))),
    cofaceDeltaFn,
  );
  g = declareDef(
    g,
    'Simplicial.__faceCompByN',
    piG('n', natG, (n) =>
      piG('p', natG, (p) =>
        piG('q', natG, (q) =>
          arrG(simplexFaceCodeG(q, n), arrG(simplexFaceCodeG(p, q), simplexFaceCodeG(p, n))),
        ),
      ),
    ),
    faceCompByNFn,
  );
  g = declareDef(
    g,
    'Simplicial.faceComp',
    piG('p', natG, (p) =>
      piG('q', natG, (q) =>
        piG('n', natG, (n) =>
          arrG(simplexFaceCodeG(q, n), arrG(simplexFaceCodeG(p, q), simplexFaceCodeG(p, n))),
        ),
      ),
    ),
    faceCompCat1Fn,
  );
  g = declareTheorem(g, 'Simplicial.faceIdLeft', faceIdLeftCat1Ty, faceIdLeftCat1Proof);
  g = declareTheorem(g, 'Simplicial.faceIdRight', faceIdRightCat1Ty, faceIdRightCat1Proof);
  g = declareTheorem(g, 'Simplicial.faceAssoc', faceAssocCat1Ty, faceAssocCat1Proof);
  g = declareDef(g, 'Simplicial.DeltaInjCat1', cat1G, deltaInjCat1Body);
  if (globals.size === 0) {
    cachedDefaultSimplicialGlobals = g;
  }
  return g;
}

export function installSimplicialPathOut(env: ElabEnv): ElabEnv {
  env.withNamespace('Simplicial', () => {
    if (!env.tryGetDeclExact('Simplicial.FaceCode')) {
      elabDef(env, {
        name: '__faceFam',
        ty: E.core(arrG(natG, arrG(natG, grpdU(0)))),
        body: E.core(simplexFaceFamFn),
      });
      elabDef(env, {
        name: 'FaceCode',
        ty: E.core(arrG(natG, arrG(natG, grpdU(0)))),
        body: E.core(simplexFaceHomFn),
      });
      elabDef(env, {
        name: 'faceNil',
        ty: E.core(simplexFaceCodeG(zero, zero)),
        body: E.core(faceNil),
      });
      elabDef(env, {
        name: 'faceSkip',
        ty: E.core(
          piG('p', natG, (p) =>
            piG('n', natG, (n) =>
              arrG(simplexFaceCodeG(p, n), simplexFaceCodeG(p, succ(n))),
            ),
          ),
        ),
        body: E.core(faceSkipFn),
      });
      elabDef(env, {
        name: 'faceKeep',
        ty: E.core(
          piG('p', natG, (p) =>
            piG('n', natG, (n) =>
              arrG(simplexFaceCodeG(p, n), simplexFaceCodeG(succ(p), succ(n))),
            ),
          ),
        ),
        body: E.core(faceKeepFn),
      });
      elabDef(env, {
        name: 'faceId',
        ty: E.core(piG('n', natG, (n) => simplexFaceCodeG(n, n))),
        body: E.core(faceIdFn),
      });
      elabDef(env, {
        name: 'cofaceDelta',
        ty: E.core(piG('n', natG, (n) => arrG(natG, simplexFaceCodeG(n, succ(n))))),
        body: E.core(cofaceDeltaFn),
      });
      elabDef(env, {
        name: '__faceCompByN',
        ty: E.core(
          piG('n', natG, (n) =>
            piG('p', natG, (p) =>
              piG('q', natG, (q) =>
                arrG(simplexFaceCodeG(q, n), arrG(simplexFaceCodeG(p, q), simplexFaceCodeG(p, n))),
              ),
            ),
          ),
        ),
        body: E.core(faceCompByNFn),
      });
      elabDef(env, {
        name: 'faceComp',
        ty: E.core(
          piG('p', natG, (p) =>
            piG('q', natG, (q) =>
              piG('n', natG, (n) =>
                arrG(simplexFaceCodeG(q, n), arrG(simplexFaceCodeG(p, q), simplexFaceCodeG(p, n))),
              ),
            ),
          ),
        ),
        body: E.core(faceCompCat1Fn),
      });
      elabTheorem(env, {
        name: 'faceIdLeft',
        ty: E.core(faceIdLeftCat1Ty),
        proof: E.core(byFaceSize(faceIdLeftByN(true))),
      });
      elabTheorem(env, {
        name: 'faceIdRight',
        ty: E.core(faceIdRightCat1Ty),
        proof: E.core(byFaceSize(faceIdRightByN(true))),
      });
      elabTheorem(env, {
        name: 'faceAssoc',
        ty: E.core(faceAssocCat1Ty),
        proof: E.core(faceAssocCat1Proof),
      });
      elabDef(env, {
        name: 'DeltaInjCat1',
        ty: E.core(cat1G),
        body: E.core(deltaInjCat1Body),
      });
      elabDef(env, {
        name: 'Decalage',
        ty: E.core(functor1G(deltaInjCat1, deltaInjCat1)),
        body: E.core(decalageFunctor1),
      });
      elabTheorem(env, {
        name: 'faceCode_gt_empty',
        ty: E.core(faceCodeGtEmptyTy),
        proof: E.core(faceCodeGtEmptyProof),
      });
      elabTheorem(env, {
        name: 'simplex2_unpack_beta',
        ty: E.core(simplex2UnpackBetaTy),
        proof: E.core(simplex2UnpackBetaProof),
      });
      elabTheorem(env, {
        name: 'tetrahedron_all_four_faces',
        ty: E.core(tetrahedronAllFourFacesTy),
        proof: E.core(tetrahedronAllFourFacesProof),
      });
      elabTheorem(env, {
        name: 'nerve_inner_face_composes',
        ty: E.core(nerveInnerFaceComposesTy),
        proof: E.core(nerveInnerFaceComposesProof),
      });
      elabDef(env, {
        name: 'intervalCodegS0',
        ty: E.core(funTypeGrpd(walkingArrowCat, terminalCat)),
        body: E.core(intervalCodegS0Fun),
      });
      elabTheorem(env, {
        name: 'interval_codeg_coface_triangles',
        ty: E.core(intervalCodegCofaceTrianglesTy),
        proof: E.core(intervalCodegCofaceTrianglesProof),
      });
    }
  });

  void sigmaCat;
  void sigmaMapFun;
  void transfTypeGrpd;
  void walkingArrowSeg;
  void isSetGrpdG;
  return env;
}

// ============================================================================
// 8. Phase S4 (`NF-4S`): Simplicial Codegeneracy `s_0 : I -> 1` & Triangle Laws by `refl`
// ============================================================================

/** Coface `d_0 : 1 -> WalkingArrow` (omits `0`, hits `1`) & `d_1 : 1 -> WalkingArrow` (omits `1`, hits `0`). */
export const intervalCofaceD0Fun: Term = constFun(terminalCat, walkingArrowCat, walkingArrowOne);
export const intervalCofaceD1Fun: Term = constFun(terminalCat, walkingArrowCat, walkingArrowZero);

/** Codegeneracy `s_0 : WalkingArrow -> 1` collapsing `0 -> 1` onto `*`. */
export const intervalCodegS0Fun: Term = termFun(walkingArrowCat);

/**
 * **Cosimplicial Triangle Identities (`NF-4S`, `0` axioms, proved by judgmental `refl`!)**:
 *   `(s_0 ∘ d_0 = id_1) × (s_0 ∘ d_1 = id_1)` in `Functor(1, 1)`!
 */
export const intervalCodegCofaceTrianglesTy: Term = prodG(
  eqG(
    funTypeGrpd(terminalCat, terminalCat),
    compFun(terminalCat, walkingArrowCat, terminalCat, intervalCodegS0Fun, intervalCofaceD0Fun),
    idFun(terminalCat),
  ),
  eqG(
    funTypeGrpd(terminalCat, terminalCat),
    compFun(terminalCat, walkingArrowCat, terminalCat, intervalCodegS0Fun, intervalCofaceD1Fun),
    idFun(terminalCat),
  ),
);

export const intervalCodegCofaceTrianglesProof: Term = pairNonDepG(
  eqG(
    funTypeGrpd(terminalCat, terminalCat),
    compFun(terminalCat, walkingArrowCat, terminalCat, intervalCodegS0Fun, intervalCofaceD0Fun),
    idFun(terminalCat),
  ),
  eqG(
    funTypeGrpd(terminalCat, terminalCat),
    compFun(terminalCat, walkingArrowCat, terminalCat, intervalCodegS0Fun, intervalCofaceD1Fun),
    idFun(terminalCat),
  ),
  refl(funTypeGrpd(terminalCat, terminalCat), idFun(terminalCat)),
  refl(funTypeGrpd(terminalCat, terminalCat), idFun(terminalCat)),
);
