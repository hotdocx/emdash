/**
 * Phase S4 Exploratory Standalone Module (`Cat.DirectedSpectra` — `NC-13b` Part 3):
 *   1. **2026-09-20 Corrected Marked-Arrow Cone–Coslice Adjunction (`L_1 ⊣ R_1`, `0` axioms!)**:
 *      - `PointedFunctor1((C, c_*), (D, d_*))` in `Cat_+`,
 *      - `MarkedConeMap1((C, c_*), (E, e_0, e_1, p_*))` representing morphisms in `Cat⟨→⟩` out of
 *        `L_1(C, c_*) := (1 ⋆ C, north, inr c_*, χ_{c_*})` into `(E, e_0, e_1, p_*)`,
 *      - `markedConeCosliceAdjEquivProof`:
 *          `MarkedConeMap1((C, c_*), (E, e_0, e_1, p_*)) ≃ PointedFunctor1((C, c_*), ((e_0 ↓ E), (e_1, p_*)))`!
 *   2. **Bare-Cone Collapse vs. Relative Cone-Pair Cofiber Recovery (`0` axioms!)**:
 *      - `bareConeGroupoidifyEquivUnitProof`: for EVERY `A : StrictCat 0`, `Groupoidify(1 ⋆ A) ≃ Unit`,
 *        hence bare cone cohomology collapses (`Trunc0(Groupoidify(1 ⋆ Path Bool) -> Circle) ≃ Unit`),
 *      - `relativeConeCofiberEquivSuspProof`: for EVERY `A : StrictCat 0`, the homotopy cofiber of the
 *        base inclusion `ι_A : Groupoidify(A) -> Groupoidify(1 ⋆ A)` satisfies
 *          `Cofiber(ι_A) ≃ Susp(Groupoidify A)`!
 *      - `relativeConeBoolCofiberEquivCircleProof` & `relativeConeBoolH1EquivIntProof`:
 *          `Cofiber(ι_{Path Bool}) ≃ Circle` and **`H^1(Cone(Bool), Bool; Z) ≃ Int`**!
 *   3. **Diagonal Projection Bridge to Loop / Endomorphism Towers (`0` axioms!)**:
 *      - `diagonalCosliceFiberEquivLoopProof`: on `Path(G)` at `g_0 : G`, the fiber of `fst : Obj(g_0 ↓ Path G) -> G`
 *        over `g_0` is equivalent to the based loop space `Ω_*(G, g_0) = (g_0 =_G g_0)`!
 *   4. **Mandatory Soundness & Negative Controls (`NC-13b` Part 3, `0` axioms!)**:
 *      - `naiveUnmarkedConeNotInitialProof`: `(WalkingArrow, 0)` has two distinct pointed endofunctors
 *        (`const_0` vs `id`), refuting `TypeEquiv(PointedEndo(WalkingArrow, 0), Unit) -> Empty`
 *        (whereas `(1, tt)` is initial in `Cat_+`! So naive `(A, a_*) ↦ (1 ⋆ A, north)` CANNOT be a left adjoint!),
 *      - `markedWalkingArrowSegNotIsoProof`: the marked arrow `seg : 0 -> 1` in `WalkingArrow` is non-invertible,
 *      - `bareVsRelativeConeBoolH1NeqProof`: `H^1(Cone(Bool), Bool; Z) ≄ H^1(Cone(Bool); Z)` (`Int ≄ Unit`)!
 *
 * Cleanly isolated from mainline `HoTT.Spectra` / `Cat.StableExt` / `Cat.SpectralSeq` (`Q4` decision);
 * **`0 LOC` TCB delta**; **`0` axioms** (`axiomsUsed.size === 0`).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolFalse,
  boolG,
  boolTrue,
  catCart,
  catVar,
  circleBase,
  circleG,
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
  fstG,
  funTypeGrpd,
  globalRef,
  groupoidifyG,
  groupoidifyHomotopy,
  groupoidifyPt,
  grpdU,
  homCat,
  idCell,
  idFun,
  ifBool,
  inl,
  inr,
  joinCat,
  joinInlFun,
  joinInrFun,
  joinObserveCross,
  lamG,
  objGrpd,
  opCat,
  pairG,
  pairNonDepG,
  pathCat,
  piG,
  postcompFun,
  prodCat,
  prodG,
  refl,
  sigmaG,
  sndG,
  strictCatU,
  strictNatEq,
  sumElim,
  sumG,
  tapp0,
  terminalCat,
  trunc0G,
  tt,
  uaG,
  unitG,
  walkingArrowCat,
  walkingArrowOne,
  walkingArrowRec,
  walkingArrowSeg,
  walkingArrowZero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  cat1Comp,
  cat1G,
  cat1Hom,
  cat1Id,
  cat1Obj,
  functor1G,
  functor1Map0,
  functor1Map1,
  projAt,
} from './cat1_additive';
import { isIsoCellG, isSetGrpdG, mkTypeEquiv, typeEquivG } from './equiv';
import {
  groupoidifyMapTerm,
  installGroupoidification,
} from './groupoidification';
import { installHottCircle } from './hott_circle';
import {
  installJoinConesAndSpectra,
  joinHomProfTerm,
  joinTerminalProfTerm,
} from './join_cones_spectra';
import { installNatLemmas } from './nat_lemmas';
import { installPrelude } from './prelude';
import { intCarrierG } from './presented_modules_bridge';
import { boolIsSetProof } from './schemes_projective_line';
import {
  cofiberG,
  installSpectraAndCohomology,
  suspG,
  symTypeEquiv,
} from './spectra_cohomology';
import { unitIsSetProof } from './univalent_sip_dagger';
import {
  walkingArrowHom10EmptyProof as walkingArrowHom10EmptyLocal,
  walkingArrowSegNotIsoProof,
} from './eckmann_hilton_gray';
import {
  compTypeEquiv,
  eqInSetIsProp,
  isSetCat1G,
  sigmaSubtypeEq,
} from './weighted_limits';
import { installSimplicialPathOut } from './simplicial_pathout';
import { installCubicalAndGrayCubes } from './cubical_and_gray_cubes';

// ============================================================================
// 1. 2026-09-20 Marked-Arrow Cone–Coslice Adjunction (`L_1 : Cat_+ -> Cat⟨→⟩ ⊣ R_1`)
// ============================================================================

/** Pointed `Cat1` morphism `Σ (F : Functor1(C, D)), F_0(c_*) = d_*` in `Cat_+`. */
export function pointedFunctor1G(C: Term, cStar: Term, D: Term, dStar: Term): Term {
  return sigmaG('F', functor1G(C, D), (F) =>
    eqG(cat1Obj(D), functor1Map0(F, cStar), dStar),
  );
}

/**
 * Pointed Join Cone on `C` in `E` with apex `e_0` (`JoinSpectra`'s `pointedJoinCone1G`):
 *   `Σ (G : Functor1(C, E)) (leg : Π c : Obj C, Hom_E(e_0, G_0 c)),`
 *     `Π (c1 c2 : Obj C) (f : Hom_C(c1, c2)), G_1(f) ∘ leg(c1) = leg(c2)`.
 */
export function pointedJoinConeLocal1G(C: Term, E: Term, e0: Term): Term {
  const ObjC = cat1Obj(C);
  return sigmaG('G', functor1G(C, E), (G) =>
    sigmaG(
      'leg',
      piG('c', ObjC, (c) => cat1Hom(E, e0, functor1Map0(G, c))),
      (leg) =>
        piG('c1', ObjC, (c1) =>
          piG('c2', ObjC, (c2) =>
            piG('f', cat1Hom(C, c1, c2), (f) =>
              eqG(
                cat1Hom(E, e0, functor1Map0(G, c2)),
                appG(
                  fstG(sndG(sndG(sndG(E)))),
                  e0,
                  functor1Map0(G, c1),
                  functor1Map0(G, c2),
                  appG(fstG(sndG(G)), c1, c2, f),
                  appG(leg, c1),
                ),
                appG(leg, c2),
              ),
            ),
          ),
        ),
    ),
  );
}

function cosliceCatRef(E: Term, hSetE: Term, e0: Term): Term {
  return appG(globalRef('JoinSpectra.CosliceCat1'), E, hSetE, e0);
}

function functor1LawsTyLocal(C: Term, D: Term, m0: Term, m1: Term): Term {
  const ObjC = cat1Obj(C);
  return prodG(
    piG('c', ObjC, (c) =>
      eqG(
        cat1Hom(D, appG(m0, c), appG(m0, c)),
        appG(m1, c, c, cat1Id(C, c)),
        cat1Id(D, appG(m0, c)),
      ),
    ),
    piG('c1', ObjC, (c1) =>
      piG('c2', ObjC, (c2) =>
        piG('c3', ObjC, (c3) =>
          piG('g', cat1Hom(C, c2, c3), (g) =>
            piG('f', cat1Hom(C, c1, c2), (f) =>
              eqG(
                cat1Hom(D, appG(m0, c1), appG(m0, c3)),
                appG(m1, c1, c3, cat1Comp(C, c1, c2, c3, g, f)),
                cat1Comp(D, appG(m0, c1), appG(m0, c2), appG(m0, c3), appG(m1, c2, c3, g), appG(m1, c1, c2, f)),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

/**
 * Morphism in `Cat⟨→⟩` from `L_1(C, c_*) = (1 ⋆ C, north, inr c_*, χ_{c_*})` to `(E, e_0, e_1, p_*)`:
 * A cone `(G, leg, nat)` sending `north ↦ e_0`, paired with preservation of the marked arrow
 * `(G_0(c_*), leg(c_*)) =_{Obj(e_0 ↓ E)} (e_1, p_*)`!
 */
export function markedConeMap1G(
  C: Term,
  cStar: Term,
  E: Term,
  hSetE: Term,
  e0: Term,
  e1: Term,
  pStar: Term,
): Term {
  const CosE = cosliceCatRef(E, hSetE, e0);
  const cosTarget = pairG('e', cat1Obj(E), (e) => cat1Hom(E, e0, e), e1, pStar);
  return sigmaG('cone', pointedJoinConeLocal1G(C, E, e0), (cone) => {
    const G = fstG(cone);
    const leg = fstG(sndG(cone));
    const cosImg = pairG(
      'e',
      cat1Obj(E),
      (e) => cat1Hom(E, e0, e),
      functor1Map0(G, cStar),
      appG(leg, cStar),
    );
    return eqG(cat1Obj(CosE), cosImg, cosTarget);
  });
}

function coneToCosMap0(C: Term, E: Term, e0: Term, cone: Term): Term {
  const G = fstG(cone);
  const leg = fstG(sndG(cone));
  return lamG('c', cat1Obj(C), (c) =>
    pairG('e', cat1Obj(E), (e) => cat1Hom(E, e0, e), functor1Map0(G, c), appG(leg, c)),
  );
}

function coneToCosMap1(C: Term, E: Term, e0: Term, cone: Term): Term {
  const ObjC = cat1Obj(C);
  const G = fstG(cone);
  const leg = fstG(sndG(cone));
  const nat = sndG(sndG(cone));
  return lamG('c1', ObjC, (c1) =>
    lamG('c2', ObjC, (c2) =>
      lamG('f', cat1Hom(C, c1, c2), (f) =>
        pairG(
          'p',
          cat1Hom(E, functor1Map0(G, c1), functor1Map0(G, c2)),
          (p) =>
            eqG(
              cat1Hom(E, e0, functor1Map0(G, c2)),
              cat1Comp(E, e0, functor1Map0(G, c1), functor1Map0(G, c2), p, appG(leg, c1)),
              appG(leg, c2),
            ),
          functor1Map1(G, c1, c2, f),
          appG(nat, c1, c2, f),
        ),
      ),
    ),
  );
}

export const coneToCosLawsTy: Term = piG('C', cat1G, (C) =>
  piG('E', cat1G, (E) =>
    piG('hSetE', isSetCat1G(E), (hSetE) =>
      piG('e0', cat1Obj(E), (e0) =>
        piG('cone', pointedJoinConeLocal1G(C, E, e0), (cone) =>
          functor1LawsTyLocal(
            C,
            cosliceCatRef(E, hSetE, e0),
            coneToCosMap0(C, E, e0, cone),
            coneToCosMap1(C, E, e0, cone),
          ),
        ),
      ),
    ),
  ),
);

export const coneToCosLawsProof: Term = lamG('C', cat1G, (C) =>
  lamG('E', cat1G, (E) =>
    lamG('hSetE', isSetCat1G(E), (hSetE) =>
      lamG('e0', cat1Obj(E), (e0) =>
        lamG('cone', pointedJoinConeLocal1G(C, E, e0), (cone) => {
          const ObjC = cat1Obj(C);
          const CosE = cosliceCatRef(E, hSetE, e0);
          const G = fstG(cone);
          const leg = fstG(sndG(cone));
          const gIdLaw = projAt(G, 2, 4);
          const gCompLaw = projAt(G, 3, 4);
          const m0 = coneToCosMap0(C, E, e0, cone);
          const m1 = coneToCosMap1(C, E, e0, cone);

          const idLaw = lamG('c', ObjC, (c) => {
            const Gc = functor1Map0(G, c);
            return sigmaSubtypeEq(
              'p',
              cat1Hom(E, Gc, Gc),
              (p) => eqG(cat1Hom(E, e0, Gc), cat1Comp(E, e0, Gc, Gc, p, appG(leg, c)), appG(leg, c)),
              (p) =>
                eqInSetIsProp(
                  cat1Hom(E, e0, Gc),
                  appG(hSetE, e0, Gc),
                  cat1Comp(E, e0, Gc, Gc, p, appG(leg, c)),
                  appG(leg, c),
                ),
              appG(m1, c, c, cat1Id(C, c)),
              cat1Id(CosE, appG(m0, c)),
              appG(gIdLaw, c),
            );
          });
          const compLaw = lamG('c1', ObjC, (c1) =>
            lamG('c2', ObjC, (c2) =>
              lamG('c3', ObjC, (c3) =>
                lamG('g', cat1Hom(C, c2, c3), (g) =>
                  lamG('f', cat1Hom(C, c1, c2), (f) => {
                    const Gc1 = functor1Map0(G, c1);
                    const Gc3 = functor1Map0(G, c3);
                    return sigmaSubtypeEq(
                      'p',
                      cat1Hom(E, Gc1, Gc3),
                      (p) =>
                        eqG(
                          cat1Hom(E, e0, Gc3),
                          cat1Comp(E, e0, Gc1, Gc3, p, appG(leg, c1)),
                          appG(leg, c3),
                        ),
                      (p) =>
                        eqInSetIsProp(
                          cat1Hom(E, e0, Gc3),
                          appG(hSetE, e0, Gc3),
                          cat1Comp(E, e0, Gc1, Gc3, p, appG(leg, c1)),
                          appG(leg, c3),
                        ),
                      appG(m1, c1, c3, cat1Comp(C, c1, c2, c3, g, f)),
                      cat1Comp(
                        CosE,
                        appG(m0, c1),
                        appG(m0, c2),
                        appG(m0, c3),
                        appG(m1, c2, c3, g),
                        appG(m1, c1, c2, f),
                      ),
                      appG(gCompLaw, c1, c2, c3, g, f),
                    );
                  }),
                ),
              ),
            ),
          );
          return pairNonDepG(
            piG('c', ObjC, (c) =>
              eqG(
                cat1Hom(CosE, appG(m0, c), appG(m0, c)),
                appG(m1, c, c, cat1Id(C, c)),
                cat1Id(CosE, appG(m0, c)),
              ),
            ),
            piG('c1', ObjC, (c1) =>
            piG('c2', ObjC, (c2) =>
              piG('c3', ObjC, (c3) =>
                piG('g', cat1Hom(C, c2, c3), (g) =>
                  piG('f', cat1Hom(C, c1, c2), (f) =>
                    eqG(
                      cat1Hom(CosE, appG(m0, c1), appG(m0, c3)),
                      appG(m1, c1, c3, cat1Comp(C, c1, c2, c3, g, f)),
                      cat1Comp(CosE, appG(m0, c1), appG(m0, c2), appG(m0, c3), appG(m1, c2, c3, g), appG(m1, c1, c2, f)),
                    ),
                  ),
                ),
              ),
            ),
          ), idLaw, compLaw);
        }),
      ),
    ),
  ),
);

export const coneToCosMapTy: Term = piG('C', cat1G, (C) =>
  piG('E', cat1G, (E) =>
    piG('hSetE', isSetCat1G(E), (hSetE) =>
      piG('e0', cat1Obj(E), (e0) =>
        arrG(pointedJoinConeLocal1G(C, E, e0), functor1G(C, cosliceCatRef(E, hSetE, e0))),
      ),
    ),
  ),
);

export const coneToCosMapDef: Term = lamG('C', cat1G, (C) =>
  lamG('E', cat1G, (E) =>
    lamG('hSetE', isSetCat1G(E), (hSetE) =>
      lamG('e0', cat1Obj(E), (e0) =>
        lamG('cone', pointedJoinConeLocal1G(C, E, e0), (cone) => {
          const ObjC = cat1Obj(C);
          const CosE = cosliceCatRef(E, hSetE, e0);
          const m0 = coneToCosMap0(C, E, e0, cone);
          const m1 = coneToCosMap1(C, E, e0, cone);
          const m1Ty = (m0v: Term): Term =>
            piG('c1', ObjC, (c1) =>
              piG('c2', ObjC, (c2) =>
                arrG(cat1Hom(C, c1, c2), cat1Hom(CosE, appG(m0v, c1), appG(m0v, c2))),
              ),
            );
          return pairG(
            'map0',
            arrG(ObjC, cat1Obj(CosE)),
            (m0v) => sigmaG('map1', m1Ty(m0v), (m1v) => functor1LawsTyLocal(C, CosE, m0v, m1v)),
            m0,
            pairG(
              'map1',
              m1Ty(m0),
              (m1v) => functor1LawsTyLocal(C, CosE, m0, m1v),
              m1,
              appG(globalRef('DirectedSpectra.__coneToCosLaws'), C, E, hSetE, e0, cone),
            ),
          );
        }),
      ),
    ),
  ),
);

function cosToConeMap0(C: Term, K: Term): Term {
  return lamG('c', cat1Obj(C), (c) => fstG(functor1Map0(K, c)));
}

function cosToConeMap1(C: Term, K: Term): Term {
  const ObjC = cat1Obj(C);
  return lamG('c1', ObjC, (c1) =>
    lamG('c2', ObjC, (c2) =>
      lamG('f', cat1Hom(C, c1, c2), (f) => fstG(functor1Map1(K, c1, c2, f))),
    ),
  );
}

export const cosToConeLawsTy: Term = piG('C', cat1G, (C) =>
  piG('E', cat1G, (E) =>
    piG('hSetE', isSetCat1G(E), (hSetE) =>
      piG('e0', cat1Obj(E), (e0) =>
        piG('K', functor1G(C, cosliceCatRef(E, hSetE, e0)), (K) =>
          functor1LawsTyLocal(C, E, cosToConeMap0(C, K), cosToConeMap1(C, K)),
        ),
      ),
    ),
  ),
);

export const cosToConeLawsProof: Term = lamG('C', cat1G, (C) =>
  lamG('E', cat1G, (E) =>
    lamG('hSetE', isSetCat1G(E), (hSetE) =>
      lamG('e0', cat1Obj(E), (e0) =>
        lamG('K', functor1G(C, cosliceCatRef(E, hSetE, e0)), (K) => {
          const ObjC = cat1Obj(C);
          const CosE = cosliceCatRef(E, hSetE, e0);
          const kIdLaw = projAt(K, 2, 4);
          const kCompLaw = projAt(K, 3, 4);
          const m0 = cosToConeMap0(C, K);
          const m1 = cosToConeMap1(C, K);
          const gIdLaw = lamG('c', ObjC, (c) => {
            const Kc = functor1Map0(K, c);
            return eqAp(
              cat1Hom(CosE, Kc, Kc),
              cat1Hom(E, fstG(Kc), fstG(Kc)),
              lamG('m', cat1Hom(CosE, Kc, Kc), (m) => fstG(m)),
              functor1Map1(K, c, c, cat1Id(C, c)),
              cat1Id(CosE, Kc),
              appG(kIdLaw, c),
            );
          });
          const gCompLaw = lamG('c1', ObjC, (c1) =>
            lamG('c2', ObjC, (c2) =>
              lamG('c3', ObjC, (c3) =>
                lamG('g', cat1Hom(C, c2, c3), (g) =>
                  lamG('f', cat1Hom(C, c1, c2), (f) => {
                    const Kc1 = functor1Map0(K, c1);
                    const Kc2 = functor1Map0(K, c2);
                    const Kc3 = functor1Map0(K, c3);
                    return eqAp(
                      cat1Hom(CosE, Kc1, Kc3),
                      cat1Hom(E, fstG(Kc1), fstG(Kc3)),
                      lamG('m', cat1Hom(CosE, Kc1, Kc3), (m) => fstG(m)),
                      functor1Map1(K, c1, c3, cat1Comp(C, c1, c2, c3, g, f)),
                      cat1Comp(
                        CosE,
                        Kc1,
                        Kc2,
                        Kc3,
                        functor1Map1(K, c2, c3, g),
                        functor1Map1(K, c1, c2, f),
                      ),
                      appG(kCompLaw, c1, c2, c3, g, f),
                    );
                  }),
                ),
              ),
            ),
          );
          return pairNonDepG(
            piG('c', ObjC, (c) =>
              eqG(cat1Hom(E, appG(m0, c), appG(m0, c)), appG(m1, c, c, cat1Id(C, c)), cat1Id(E, appG(m0, c))),
            ),
            piG('c1', ObjC, (c1) =>
              piG('c2', ObjC, (c2) =>
                piG('c3', ObjC, (c3) =>
                  piG('g', cat1Hom(C, c2, c3), (g) =>
                    piG('f', cat1Hom(C, c1, c2), (f) =>
                      eqG(
                        cat1Hom(E, appG(m0, c1), appG(m0, c3)),
                        appG(m1, c1, c3, cat1Comp(C, c1, c2, c3, g, f)),
                        cat1Comp(E, appG(m0, c1), appG(m0, c2), appG(m0, c3), appG(m1, c2, c3, g), appG(m1, c1, c2, f)),
                      ),
                    ),
                  ),
                ),
              ),
            ),
            gIdLaw,
            gCompLaw,
          );
        }),
      ),
    ),
  ),
);

export const cosToConeMapTy: Term = piG('C', cat1G, (C) =>
  piG('E', cat1G, (E) =>
    piG('hSetE', isSetCat1G(E), (hSetE) =>
      piG('e0', cat1Obj(E), (e0) =>
        arrG(functor1G(C, cosliceCatRef(E, hSetE, e0)), pointedJoinConeLocal1G(C, E, e0)),
      ),
    ),
  ),
);

export const cosToConeMapDef: Term = lamG('C', cat1G, (C) =>
  lamG('E', cat1G, (E) =>
    lamG('hSetE', isSetCat1G(E), (hSetE) =>
      lamG('e0', cat1Obj(E), (e0) =>
        lamG('K', functor1G(C, cosliceCatRef(E, hSetE, e0)), (K) => {
          const ObjC = cat1Obj(C);
          const m0 = cosToConeMap0(C, K);
          const m1 = cosToConeMap1(C, K);
          const m1Ty = (m0v: Term): Term =>
            piG('c1', ObjC, (c1) =>
              piG('c2', ObjC, (c2) =>
                arrG(cat1Hom(C, c1, c2), cat1Hom(E, appG(m0v, c1), appG(m0v, c2))),
              ),
            );
          const G = pairG(
            'map0',
            arrG(ObjC, cat1Obj(E)),
            (m0v) => sigmaG('map1', m1Ty(m0v), (m1v) => functor1LawsTyLocal(C, E, m0v, m1v)),
            m0,
            pairG(
              'map1',
              m1Ty(m0),
              (m1v) => functor1LawsTyLocal(C, E, m0, m1v),
              m1,
              appG(globalRef('DirectedSpectra.__cosToConeLaws'), C, E, hSetE, e0, K),
            ),
          );
          const leg = lamG('c', ObjC, (c) => sndG(functor1Map0(K, c)));
          const nat = lamG('c1', ObjC, (c1) =>
            lamG('c2', ObjC, (c2) =>
              lamG('f', cat1Hom(C, c1, c2), (f) => sndG(functor1Map1(K, c1, c2, f))),
            ),
          );
          return pairG(
            'G',
            functor1G(C, E),
            (Gv) =>
              sigmaG(
                'leg',
                piG('c', ObjC, (c) => cat1Hom(E, e0, functor1Map0(Gv, c))),
                (lv) =>
                  piG('c1', ObjC, (c1) =>
                    piG('c2', ObjC, (c2) =>
                      piG('f', cat1Hom(C, c1, c2), (f) =>
                        eqG(
                          cat1Hom(E, e0, functor1Map0(Gv, c2)),
                          cat1Comp(E, e0, functor1Map0(Gv, c1), functor1Map0(Gv, c2), functor1Map1(Gv, c1, c2, f), appG(lv, c1)),
                          appG(lv, c2),
                        ),
                      ),
                    ),
                  ),
              ),
            G,
            pairG(
              'leg',
              piG('c', ObjC, (c) => cat1Hom(E, e0, functor1Map0(G, c))),
              (lv) =>
                piG('c1', ObjC, (c1) =>
                  piG('c2', ObjC, (c2) =>
                    piG('f', cat1Hom(C, c1, c2), (f) =>
                      eqG(
                        cat1Hom(E, e0, functor1Map0(G, c2)),
                        cat1Comp(E, e0, functor1Map0(G, c1), functor1Map0(G, c2), functor1Map1(G, c1, c2, f), appG(lv, c1)),
                        appG(lv, c2),
                      ),
                    ),
                  ),
                ),
              leg,
              nat,
            ),
          );
        }),
      ),
    ),
  ),
);

/**
 * **Theorem `markedConeCosliceAdjEquivProof` (`0` axioms!)**:
 * Proves the 2026-09-20 Corrected Marked-Arrow Cone–Coslice Adjunction:
 *   `MarkedConeMap1((C, c_*), (E, e_0, e_1, p_*)) ≃ PointedFunctor1((C, c_*), ((e_0 ↓ E), (e_1, p_*)))`!
 */
export const markedConeCosliceAdjEquivTy: Term = piG('C', cat1G, (C) =>
  piG('cStar', cat1Obj(C), (cStar) =>
    piG('E', cat1G, (E) =>
      piG('hSetE', isSetCat1G(E), (hSetE) =>
        piG('e0', cat1Obj(E), (e0) =>
          piG('e1', cat1Obj(E), (e1) =>
            piG('pStar', cat1Hom(E, e0, e1), (pStar) => {
              const CosE = cosliceCatRef(E, hSetE, e0);
              const cosTarget = pairG('e', cat1Obj(E), (e) => cat1Hom(E, e0, e), e1, pStar);
              return typeEquivG(
                markedConeMap1G(C, cStar, E, hSetE, e0, e1, pStar),
                pointedFunctor1G(C, cStar, CosE, cosTarget),
              );
            }),
          ),
        ),
      ),
    ),
  ),
);

export const markedConeCosliceAdjEquivProof: Term = lamG('C', cat1G, (C) =>
  lamG('cStar', cat1Obj(C), (cStar) =>
    lamG('E', cat1G, (E) =>
      lamG('hSetE', isSetCat1G(E), (hSetE) =>
        lamG('e0', cat1Obj(E), (e0) =>
          lamG('e1', cat1Obj(E), (e1) =>
            lamG('pStar', cat1Hom(E, e0, e1), (pStar) =>
              appG(
                globalRef('DirectedSpectra.__markedAdjCore'),
                C,
                cStar,
                E,
                hSetE,
                e0,
                e1,
                pStar,
              ),
            ),
          ),
        ),
      ),
    ),
  ),
);

export const markedAdjCoreProof: Term = lamG('C', cat1G, (C) =>
  lamG('cStar', cat1Obj(C), (cStar) =>
    lamG('E', cat1G, (E) =>
      lamG('hSetE', isSetCat1G(E), (hSetE) =>
        lamG('e0', cat1Obj(E), (e0) =>
          lamG('e1', cat1Obj(E), (e1) =>
            lamG('pStar', cat1Hom(E, e0, e1), (pStar) => {
              const ObjC = cat1Obj(C);
              const CosE = cosliceCatRef(E, hSetE, e0);
              const cosTarget = pairG('e', cat1Obj(E), (e) => cat1Hom(E, e0, e), e1, pStar);
              const toBase = appG(globalRef('DirectedSpectra.__coneToCosMap'), C, E, hSetE, e0);
              const fromBase = appG(globalRef('DirectedSpectra.__cosToConeMap'), C, E, hSetE, e0);

              const coneTy = pointedJoinConeLocal1G(C, E, e0);
              const funTy = functor1G(C, CosE);
              const lhsTy = markedConeMap1G(C, cStar, E, hSetE, e0, e1, pStar);
              const rhsTy = pointedFunctor1G(C, cStar, CosE, cosTarget);

              const Pcone = (cone: Term): Term =>
                eqG(
                  cat1Obj(CosE),
                  pairG(
                    'e',
                    cat1Obj(E),
                    (e) => cat1Hom(E, e0, e),
                    functor1Map0(fstG(cone), cStar),
                    appG(fstG(sndG(cone)), cStar),
                  ),
                  cosTarget,
                );
              const Pfun = (K: Term): Term =>
                eqG(cat1Obj(CosE), functor1Map0(K, cStar), cosTarget);

              const toFn = lamG('mc', lhsTy, (mc) =>
                pairG('K', funTy, Pfun, appG(toBase, fstG(mc)), sndG(mc)),
              );
              const fromFn = lamG('pf', rhsTy, (pf) =>
                pairG('cone', coneTy, Pcone, appG(fromBase, fstG(pf)), sndG(pf)),
              );

              const lawsTyOf = (D: Term, m0: Term, m1: Term): Term =>
                sigmaG(
                  '_idL',
                  piG('c', ObjC, (c) =>
                    eqG(
                      cat1Hom(D, appG(m0, c), appG(m0, c)),
                      appG(m1, c, c, appG(fstG(sndG(sndG(C))), c)),
                      appG(fstG(sndG(sndG(D))), appG(m0, c)),
                    ),
                  ),
                  () =>
                    piG('c1', ObjC, (c1) =>
                      piG('c2', ObjC, (c2) =>
                        piG('c3', ObjC, (c3) =>
                          piG('g', cat1Hom(C, c2, c3), (g) =>
                            piG('f', cat1Hom(C, c1, c2), (f) =>
                              eqG(
                                cat1Hom(D, appG(m0, c1), appG(m0, c3)),
                                appG(
                                  m1,
                                  c1,
                                  c3,
                                  appG(fstG(sndG(sndG(sndG(C)))), c1, c2, c3, g, f),
                                ),
                                appG(
                                  fstG(sndG(sndG(sndG(D)))),
                                  appG(m0, c1),
                                  appG(m0, c2),
                                  appG(m0, c3),
                                  appG(m1, c2, c3, g),
                                  appG(m1, c1, c2, f),
                                ),
                              ),
                            ),
                          ),
                        ),
                      ),
                    ),
                );

              const leftInv = lamG('mc', lhsTy, (mc) => {
                const cone = fstG(mc);
                const markEq = sndG(mc);
                const rt = appG(fromBase, appG(toBase, cone));
                const G2 = fstG(cone);
                const m0 = fstG(G2);
                const m1 = fstG(sndG(G2));
                const laws1 = sndG(sndG(fstG(rt)));
                const laws2 = sndG(sndG(G2));
                const lTy = lawsTyOf(E, m0, m1);
                const eqLaws = appG(
                  globalRef('JoinSpectra.__functor1LawsIsProp'),
                  C,
                  E,
                  hSetE,
                  m0,
                  m1,
                  laws1,
                  laws2,
                );
                return eqAp(
                  lTy,
                  lhsTy,
                  lamG('lv', lTy, (lv) => {
                    const Gv = pairG(
                      'map0',
                      arrG(ObjC, cat1Obj(E)),
                      (m0v) =>
                        sigmaG(
                          'map1',
                          piG('c1', ObjC, (c1) =>
                            piG('c2', ObjC, (c2) =>
                              arrG(cat1Hom(C, c1, c2), cat1Hom(E, appG(m0v, c1), appG(m0v, c2))),
                            ),
                          ),
                          (m1v) => lawsTyOf(E, m0v, m1v),
                        ),
                      m0,
                      pairG(
                        'map1',
                        piG('c1', ObjC, (c1) =>
                          piG('c2', ObjC, (c2) =>
                            arrG(cat1Hom(C, c1, c2), cat1Hom(E, appG(m0, c1), appG(m0, c2))),
                          ),
                        ),
                        (m1v) => lawsTyOf(E, m0, m1v),
                        m1,
                        lv,
                      ),
                    );
                    const coneV = pairG(
                      'G',
                      functor1G(C, E),
                      (G0) =>
                        sigmaG(
                          'leg',
                          piG('c', ObjC, (c) => cat1Hom(E, e0, functor1Map0(G0, c))),
                          (legv) =>
                            piG('c1', ObjC, (c1) =>
                              piG('c2', ObjC, (c2) =>
                                piG('f', cat1Hom(C, c1, c2), (f) =>
                                  eqG(
                                    cat1Hom(E, e0, functor1Map0(G0, c2)),
                                    appG(
                                      fstG(sndG(sndG(sndG(E)))),
                                      e0,
                                      functor1Map0(G0, c1),
                                      functor1Map0(G0, c2),
                                      appG(fstG(sndG(G0)), c1, c2, f),
                                      appG(legv, c1),
                                    ),
                                    appG(legv, c2),
                                  ),
                                ),
                              ),
                            ),
                        ),
                      Gv,
                      sndG(cone),
                    );
                    return pairG('cone0', coneTy, Pcone, coneV, markEq);
                  }),
                  laws1,
                  laws2,
                  eqLaws,
                );
              });

              const rightInv = lamG('pf', rhsTy, (pf) => {
                const K = fstG(pf);
                const markEq = sndG(pf);
                const rt = appG(toBase, appG(fromBase, K));
                const m0 = fstG(K);
                const m1 = fstG(sndG(K));
                const laws1 = sndG(sndG(rt));
                const laws2 = sndG(sndG(K));
                const lTy = lawsTyOf(CosE, m0, m1);
                const hSetCosE = appG(globalRef('JoinSpectra.__cosHomIsSet'), E, hSetE, e0);
                const eqLaws = appG(
                  globalRef('JoinSpectra.__functor1LawsIsProp'),
                  C,
                  CosE,
                  hSetCosE,
                  m0,
                  m1,
                  laws1,
                  laws2,
                );
                return eqAp(
                  lTy,
                  rhsTy,
                  lamG('lv', lTy, (lv) => {
                    const Kv = pairG(
                      'map0',
                      arrG(ObjC, cat1Obj(CosE)),
                      (m0v) =>
                        sigmaG(
                          'map1',
                          piG('c1', ObjC, (c1) =>
                            piG('c2', ObjC, (c2) =>
                              arrG(
                                cat1Hom(C, c1, c2),
                                cat1Hom(CosE, appG(m0v, c1), appG(m0v, c2)),
                              ),
                            ),
                          ),
                          (m1v) => lawsTyOf(CosE, m0v, m1v),
                        ),
                      m0,
                      pairG(
                        'map1',
                        piG('c1', ObjC, (c1) =>
                          piG('c2', ObjC, (c2) =>
                            arrG(cat1Hom(C, c1, c2), cat1Hom(CosE, appG(m0, c1), appG(m0, c2))),
                          ),
                        ),
                        (m1v) => lawsTyOf(CosE, m0, m1v),
                        m1,
                        lv,
                      ),
                    );
                    return pairG('K0', funTy, Pfun, Kv, markEq);
                  }),
                  laws1,
                  laws2,
                  eqLaws,
                );
              });

              return mkTypeEquiv(lhsTy, rhsTy, toFn, fromFn, leftInv, rightInv);
            }),
          ),
        ),
      ),
    ),
  ),
);

// ============================================================================
// 2. Bare-Cone Contractibility vs. Relative Cone-Pair Cofiber (`H^1(Cone(Bool), Bool) ≃ Z`)
// ============================================================================

export function coneCat(A: CatTerm): CatTerm {
  return joinCat(terminalCat, A);
}

/**
 * **Theorem `bareConeGroupoidifyEquivUnitProof` (`0` axioms!)**:
 * For EVERY `A : StrictCat 0`, `Groupoidify(1 ⋆ A) ≃ Unit`!
 */
export const bareConeGroupoidifyEquivUnitTy: Term = piG('A_u', strictCatU(0), (_Au, sA) =>
  typeEquivG(groupoidifyG(coneCat(catVar(sA))), unitG),
);

export const bareConeGroupoidifyEquivUnitProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const ObjA = objGrpd(A);
  const CA = coneCat(A);
  const GrpCA = groupoidifyG(CA);
  const north = inl(unitG, ObjA, tt);
  const ptN = groupoidifyPt(CA, north);
  const unitFunCA: Term = { tag: 'groupoidify-unit-fun', cat: CA };

  const toFn = lamG('_u', GrpCA, () => tt);
  const fromFn = lamG('_t', unitG, () => ptN);
  const rightInv = lamG('_t', unitG, () => refl(unitG, tt));

  // Pointwise path `ptEq(x) : ptN =_{Groupoidify(1 ⋆ A)} pt(x)`:
  //   - `x = inl u` (`u ≡ tt`): `refl(GrpCA, ptN)`
  //   - `x = inr a`: `η_{1 ⋆ A}(χ_a = tt : Hom_{1 ⋆ A}(north, inr a))`!
  const ptEq = lamG('x', sumG(unitG, ObjA), (x) =>
    sumElim(
      unitG,
      ObjA,
      'sx',
      (sx) => eqG(GrpCA, ptN, groupoidifyPt(CA, sx)),
      '_u',
      () => refl(GrpCA, ptN),
      'a',
      (a) => fappCell(CA, pathCat(GrpCA), unitFunCA, north, inr(unitG, ObjA, a), tt),
      x,
    ),
  );

  // Naturality on all 4 quadrants of `Hom_{1 ⋆ A}(x, y)`!
  // Note `groupoidifyHomotopy` expects `Π x y f, eqTrans(η(f), h0(x)) = h0(y)` (`m2_edge ∘ α_x = α_y`? Let's check exact orientation in `groupoidifyHomotopy`!):
  // Wait: in `join_cones_spectra.ts` line 2124 (`simplex1GroupoidifyEquivUnitProof`), let's match the EXACT orientation used there:
  // `eqG(eqG(GrpS1, pt0, groupoidifyPt(sy)), appG(ptEq, sy), eqTrans(GrpS1, pt0, groupoidifyPt(sx), groupoidifyPt(sy), η(f), appG(ptEq, sx)))`!
  const edgeNat = lamG('x', sumG(unitG, ObjA), (x) =>
    lamG('y', sumG(unitG, ObjA), (y) =>
      sumElim(
        unitG,
        ObjA,
        'sx',
        (sx) =>
          piG('f', objGrpd(homCat(CA, sx, y)), (f) =>
            eqG(
              eqG(GrpCA, ptN, groupoidifyPt(CA, y)),
              appG(ptEq, y),
              eqTrans(
                GrpCA,
                ptN,
                groupoidifyPt(CA, sx),
                groupoidifyPt(CA, y),
                fappCell(CA, pathCat(GrpCA), unitFunCA, sx, y, f),
                appG(ptEq, sx),
              ),
            ),
          ),
        // `x = inl tt` (`north`):
        //   - `y = inl tt`: `f : Unit` (`f ≡ tt = id_north`), `η(id_north) ≡ refl`, `ptEq(north) ≡ refl` -> `refl`!
        //   - `y = inr b`: `f : Unit` (`f ≡ tt = χ_b`), `eqTrans(η(χ_b), refl) ≡ η(χ_b) ≡ ptEq(inr b)` -> `refl`!
        '_ux',
        () =>
          sumElim(
            unitG,
            ObjA,
            'sy',
            (sy) =>
              piG('f', objGrpd(homCat(CA, north, sy)), (f) =>
                eqG(
                  eqG(GrpCA, ptN, groupoidifyPt(CA, sy)),
                  appG(ptEq, sy),
                  eqTrans(
                    GrpCA,
                    ptN,
                    ptN,
                    groupoidifyPt(CA, sy),
                    fappCell(CA, pathCat(GrpCA), unitFunCA, north, sy, f),
                    refl(GrpCA, ptN),
                  ),
                ),
              ),
            '_uy',
            () => lamG('_f', unitG, () => refl(eqG(GrpCA, ptN, ptN), refl(GrpCA, ptN))),
            'b',
            (b) => {
              const inrB = inr(unitG, ObjA, b);
              const chiB = fappCell(CA, pathCat(GrpCA), unitFunCA, north, inrB, tt);
              return lamG('_f', unitG, () => refl(eqG(GrpCA, ptN, groupoidifyPt(CA, inrB)), chiB));
            },
            y,
          ),
        // `x = inr a`:
        //   - `y = inl tt`: `Hom_{1 ⋆ A}(inr a, north) ≡ Empty` (`emptyElim`)!
        //   - `y = inr b`: `f : Hom_A(a, b)`. Notice in `1 ⋆ A`:
        //     `compCell(CA, north, inr a, inr b, f, tt)` (`f ∘_{1 ⋆ A} χ_a`) reduces JUDGMENTALLY to `tt = χ_b`!
        //     And by `Groupoidify` functoriality (`D-ENDASH-025`), `η(f ∘ χ_a) ≡ eqTrans(η(f), η(χ_a))` JUDGMENTALLY BY `refl`!!
        'a',
        (a) => {
          const inrA = inr(unitG, ObjA, a);
          return sumElim(
            unitG,
            ObjA,
            'sy',
            (sy) =>
              piG('f', objGrpd(homCat(CA, inrA, sy)), (f) =>
                eqG(
                  eqG(GrpCA, ptN, groupoidifyPt(CA, sy)),
                  appG(ptEq, sy),
                  eqTrans(
                    GrpCA,
                    ptN,
                    groupoidifyPt(CA, inrA),
                    groupoidifyPt(CA, sy),
                    fappCell(CA, pathCat(GrpCA), unitFunCA, inrA, sy, f),
                    appG(ptEq, inrA),
                  ),
                ),
              ),
            '_uy',
            () =>
              lamG('e', emptyG, (e) =>
                emptyElim(
                  '_e',
                  () =>
                    eqG(
                      eqG(GrpCA, ptN, ptN),
                      refl(GrpCA, ptN),
                      eqTrans(
                        GrpCA,
                        ptN,
                        groupoidifyPt(CA, inrA),
                        ptN,
                        fappCell(CA, pathCat(GrpCA), unitFunCA, inrA, north, e),
                        appG(ptEq, inrA),
                      ),
                    ),
                  e,
                ),
              ),
            'b',
            (b) => {
              const inrB = inr(unitG, ObjA, b);
              const ptA = groupoidifyPt(CA, inrA);
              const ptB = groupoidifyPt(CA, inrB);
              const chiA = fappCell(CA, pathCat(GrpCA), unitFunCA, north, inrA, tt);
              const chiB = fappCell(CA, pathCat(GrpCA), unitFunCA, north, inrB, tt);

              // Extract cross-triangle naturality `η(inr f) ∙ η(χ_a) = η(χ_b)` via `joinObserveCross` + `tlaxity`:
              const pathGrp = pathCat(GrpCA);
              const domP = prodCat(opCat(terminalCat), A);
              const codP = catCart(0);
              const srcP = joinTerminalProfTerm(terminalCat, A, 0);
              const dstP = joinHomProfTerm(
                terminalCat,
                A,
                pathGrp,
                0,
                compFun(terminalCat, CA, pathGrp, unitFunCA, joinInlFun(terminalCat, A)),
                compFun(A, CA, pathGrp, unitFunCA, joinInrFun(terminalCat, A)),
              );
              const obs = joinObserveCross(terminalCat, A, pathGrp, unitFunCA);
              const x0 = pairNonDepG(unitG, ObjA, tt, a);
              const x1 = pairNonDepG(unitG, ObjA, tt, b);
              const homPtNPtB = homCat(pathGrp, ptN, ptB);
              const funToHomTy = funTypeGrpd(terminalCat, homPtNPtB);

              return lamG('f', objGrpd(homCat(A, a, b)), (f) => {
                const arr = pairNonDepG(unitG, objGrpd(homCat(A, a, b)), tt, f);
                const funEq = strictNatEq(domP, codP, srcP, dstP, obs, x0, x1, arr);
                const etaInrF = fappCell(CA, pathGrp, unitFunCA, inrA, inrB, f);
                const lhsFun = compFun(
                  terminalCat,
                  homCat(pathGrp, ptN, ptA),
                  homPtNPtB,
                  postcompFun(pathGrp, ptN, ptA, ptB, etaInrF),
                  tapp0('cart', domP, codP, srcP, dstP, obs, x0),
                );
                const rhsFun = compFun(
                  terminalCat,
                  terminalCat,
                  homPtNPtB,
                  tapp0('cart', domP, codP, srcP, dstP, obs, x1),
                  idFun(terminalCat),
                );
                const cellEq = eqAp(
                  funToHomTy,
                  eqG(GrpCA, ptN, ptB),
                  lamG('Fv', funToHomTy, (Fv) => fapp0(terminalCat, homPtNPtB, Fv, tt)),
                  lhsFun,
                  rhsFun,
                  funEq,
                );
                return eqSym(
                  eqG(GrpCA, ptN, ptB),
                  eqTrans(GrpCA, ptN, ptA, ptB, etaInrF, chiA),
                  chiB,
                  cellEq,
                );
              });
            },
            y,
          );
        },
        x,
      ),
    ),
  );

  const leftInv = lamG('u', GrpCA, (u) =>
    groupoidifyHomotopy(
      CA,
      GrpCA,
      { tag: 'groupoidify-is-groupoid', cat: CA },
      lamG('_w', GrpCA, () => ptN),
      lamG('w', GrpCA, (w) => w),
      ptEq,
      edgeNat,
      u,
    ),
  );

  return mkTypeEquiv(GrpCA, unitG, toFn, fromFn, leftInv, rightInv);
});

/**
 * **Relative Cone-Pair Cofiber Theorem (`relativeConeCofiberEquivSuspProof`, `0` axioms!)**:
 * For EVERY `A : StrictCat 0`, let `ι_A : Groupoidify(A) -> Groupoidify(1 ⋆ A)` be the
 * induced map of the base inclusion `joinInrFun(1, A) : A -> 1 ⋆ A`.
 * Because `Groupoidify(1 ⋆ A) ≃ Unit` (`bareConeGroupoidifyEquivUnitProof`) and `Unit` has
 * judgmental η, `Cofiber(ι_A) ≃ Susp(Groupoidify A)`!
 */
export function coneBaseInclMapTerm(A: CatTerm): Term {
  return groupoidifyMapTerm(A, coneCat(A), joinInrFun(terminalCat, A));
}

export const relativeConeCofiberEquivSuspTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const GA = groupoidifyG(A);
  const GCA = groupoidifyG(coneCat(A));
  return typeEquivG(cofiberG(GA, GCA, coneBaseInclMapTerm(A)), suspG(GA));
});

export const relativeConeCofiberEquivSuspProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const GA = groupoidifyG(A);
  const GCA = groupoidifyG(coneCat(A));
  const contrEqv = appG(globalRef('DirectedSpectra.bare_cone_groupoidify_equiv_unit'), {
    tag: 'cat-as-term',
    cat: A,
  });
  const uPath = uaG(
    0,
    unitG,
    GCA,
    fstG(sndG(contrEqv)),
    fstG(contrEqv),
    sndG(sndG(sndG(contrEqv))),
    fstG(sndG(sndG(contrEqv))),
  );
  // By `eqJ` on `uPath : Unit =_{Grpd 0} GCA`:
  // At `Cv = Unit`, for ANY `fn : GA -> Unit`, `fn ≡ (_ => tt)` by `Unit` η,
  // so `cofiberG(GA, Unit, fn) ≡ suspG(GA)` JUDGMENTALLY!
  const gen = eqJ(
    grpdU(0),
    unitG,
    ['Cv', '_p'],
    (Cv) => piG('fn', arrG(GA, Cv), (fn) => typeEquivG(cofiberG(GA, Cv, fn), suspG(GA))),
    lamG('_fn', arrG(GA, unitG), () =>
      mkTypeEquiv(
        suspG(GA),
        suspG(GA),
        lamG('w', suspG(GA), (w) => w),
        lamG('w', suspG(GA), (w) => w),
        lamG('w', suspG(GA), (w) => refl(suspG(GA), w)),
        lamG('w', suspG(GA), (w) => refl(suspG(GA), w)),
      ),
    ),
    GCA,
    uPath,
  );
  return appG(gen, coneBaseInclMapTerm(A));
});

/**
 * **Concrete Evaluation on `Bool` (`relativeConeBoolCofiberEquivCircleProof`,
 * `relativeConeBoolH1EquivIntProof`, & `bareConeBoolH1EquivUnitProof`, `0` axioms!)**:
 *   - Bare cone `H^1(Cone(Bool); Z) := Trunc0(Groupoidify(1 ⋆ Path Bool) -> Circle) ≃ Unit` (`= 0`)
 *   - Relative cone pair `Cofiber(Groupoidify(Path Bool) -> Groupoidify(1 ⋆ Path Bool)) ≃ Circle`
 *   - Relative cone pair `H^1(Cone(Bool), Bool; Z) := Trunc0(Cofiber(ι_{Path Bool}) -> Circle) ≃ Int`!
 */
const pathBoolCat: CatTerm = pathCat(boolG);

export const bareConeBoolH1EquivUnitTy: Term = typeEquivG(
  trunc0G(arrG(groupoidifyG(coneCat(pathBoolCat)), circleG)),
  unitG,
);

export const bareConeBoolH1EquivUnitProof: Term = (() => {
  const GCB = groupoidifyG(coneCat(pathBoolCat));
  const contr = appG(globalRef('DirectedSpectra.bare_cone_groupoidify_equiv_unit'), {
    tag: 'cat-as-term',
    cat: pathBoolCat,
  });
  // `(GCB -> Circle) ≃ (Unit -> Circle)` by precomposition along `symTypeEquiv(contr)`:
  const uPath = uaG(
    0,
    unitG,
    GCB,
    fstG(sndG(contr)),
    fstG(contr),
    sndG(sndG(sndG(contr))),
    fstG(sndG(sndG(contr))),
  );
  const mapEqv = eqJ(
    grpdU(0),
    unitG,
    ['Tv', '_p'],
    (Tv) => typeEquivG(arrG(Tv, circleG), arrG(unitG, circleG)),
    mkTypeEquiv(
      arrG(unitG, circleG),
      arrG(unitG, circleG),
      lamG('h', arrG(unitG, circleG), (h) => h),
      lamG('h', arrG(unitG, circleG), (h) => h),
      lamG('h', arrG(unitG, circleG), (h) => refl(arrG(unitG, circleG), h)),
      lamG('h', arrG(unitG, circleG), (h) => refl(arrG(unitG, circleG), h)),
    ),
    GCB,
    uPath,
  );
  return compTypeEquiv(
    trunc0G(arrG(GCB, circleG)),
    trunc0G(arrG(unitG, circleG)),
    unitG,
    appG(
      globalRef('Spectra.trunc0_equiv_cong'),
      arrG(GCB, circleG),
      arrG(unitG, circleG),
      mapEqv,
    ),
    globalRef('Spectra.h1_unit_equiv_unit'),
  );
})();

export const relativeConeBoolCofiberEquivCircleTy: Term = typeEquivG(
  cofiberG(
    groupoidifyG(pathBoolCat),
    groupoidifyG(coneCat(pathBoolCat)),
    coneBaseInclMapTerm(pathBoolCat),
  ),
  circleG,
);

export const relativeConeBoolCofiberEquivCircleProof: Term = appG(
  globalRef('DirectedSpectra.__relBoolCofToCircle'),
);

export const relBoolCofToCircleProof: Term = (() => {
  const GPB = groupoidifyG(pathBoolCat);
  const CofB = cofiberG(
    GPB,
    groupoidifyG(coneCat(pathBoolCat)),
    coneBaseInclMapTerm(pathBoolCat),
  );
  const eq1 = appG(globalRef('DirectedSpectra.relative_cone_cofiber_equiv_susp'), {
    tag: 'cat-as-term',
    cat: pathBoolCat,
  });
  const boolIs1Grpd = lamG('x', boolG, (x) =>
    lamG('y', boolG, (y) =>
      appG(
        globalRef('JoinSpectra.__propIsSet'),
        eqG(boolG, x, y),
        lamG('p', eqG(boolG, x, y), (p) =>
          lamG('q', eqG(boolG, x, y), (q) => appG(boolIsSetProof, x, y, p, q)),
        ),
      ),
    ),
  );
  const gpbEqvBool = appG(globalRef('Groupoidify.path_reflection_equiv'), boolG, boolIs1Grpd);
  const uBool = uaG(
    0,
    boolG,
    GPB,
    fstG(sndG(gpbEqvBool)),
    fstG(gpbEqvBool),
    sndG(sndG(sndG(gpbEqvBool))),
    fstG(sndG(sndG(gpbEqvBool))),
  );
  const suspGpbEqvSuspBool = eqJ(
    grpdU(0),
    boolG,
    ['Tv', '_p'],
    (Tv) => typeEquivG(suspG(Tv), suspG(boolG)),
    mkTypeEquiv(
      suspG(boolG),
      suspG(boolG),
      lamG('w', suspG(boolG), (w) => w),
      lamG('w', suspG(boolG), (w) => w),
      lamG('w', suspG(boolG), (w) => refl(suspG(boolG), w)),
      lamG('w', suspG(boolG), (w) => refl(suspG(boolG), w)),
    ),
    GPB,
    uBool,
  );
  const sbEqvCircle = symTypeEquiv(
    circleG,
    suspG(boolG),
    globalRef('Spectra.circle_equiv_susp_bool'),
  );
  return compTypeEquiv(
    CofB,
    suspG(boolG),
    circleG,
    compTypeEquiv(CofB, suspG(GPB), suspG(boolG), eq1, suspGpbEqvSuspBool),
    sbEqvCircle,
  );
})();

export const relativeConeBoolH1EquivIntTy: Term = typeEquivG(
  trunc0G(
    arrG(
      cofiberG(
        groupoidifyG(pathBoolCat),
        groupoidifyG(coneCat(pathBoolCat)),
        coneBaseInclMapTerm(pathBoolCat),
      ),
      circleG,
    ),
  ),
  intCarrierG,
);

export const relativeConeBoolH1EquivIntProof: Term = (() => {
  const CofB = cofiberG(
    groupoidifyG(pathBoolCat),
    groupoidifyG(coneCat(pathBoolCat)),
    coneBaseInclMapTerm(pathBoolCat),
  );
  const cofEqvS1 = globalRef('DirectedSpectra.relative_cone_bool_cofiber_equiv_circle');
  const uPath = uaG(
    0,
    circleG,
    CofB,
    fstG(sndG(cofEqvS1)),
    fstG(cofEqvS1),
    sndG(sndG(sndG(cofEqvS1))),
    fstG(sndG(sndG(cofEqvS1))),
  );
  const mapEqv = eqJ(
    grpdU(0),
    circleG,
    ['Tv', '_p'],
    (Tv) => typeEquivG(arrG(Tv, circleG), arrG(circleG, circleG)),
    mkTypeEquiv(
      arrG(circleG, circleG),
      arrG(circleG, circleG),
      lamG('h', arrG(circleG, circleG), (h) => h),
      lamG('h', arrG(circleG, circleG), (h) => h),
      lamG('h', arrG(circleG, circleG), (h) => refl(arrG(circleG, circleG), h)),
      lamG('h', arrG(circleG, circleG), (h) => refl(arrG(circleG, circleG), h)),
    ),
    CofB,
    uPath,
  );
  return compTypeEquiv(
    trunc0G(arrG(CofB, circleG)),
    trunc0G(arrG(circleG, circleG)),
    intCarrierG,
    appG(
      globalRef('Spectra.trunc0_equiv_cong'),
      arrG(CofB, circleG),
      arrG(circleG, circleG),
      mapEqv,
    ),
    globalRef('Spectra.h1_circle_equiv_int'),
  );
})();

// ============================================================================
// 3. Diagonal Projection Bridge (`c_0 = c_1, p_* = id`) to Loop Towers (`0` axioms!)
// ============================================================================

/**
 * **Theorem `diagonalCosliceFiberEquivLoopProof` (`0` axioms!)**:
 * For any `(G, g0)` in `PointedGrpd 0`, the homotopy fiber of the target projection
 * `fst : (Σ y : G, g0 =_G y) -> G` (the object space of the coslice `g0 ↓ Path(G)`)
 * over the basepoint `g0` is equivalent to the based loop space `Ω_*(G, g0) = (g0 =_G g0)`!
 */
export const diagonalCosliceFiberEquivLoopTy: Term = piG('G', grpdU(0), (G) =>
  piG('g0', G, (g0) => {
    const cosObj = sigmaG('y', G, (y) => eqG(G, g0, y));
    const fibAtG0 = sigmaG('w', cosObj, (w) => eqG(G, fstG(w), g0));
    return typeEquivG(fibAtG0, eqG(G, g0, g0));
  }),
);

export const diagonalCosliceFiberEquivLoopProof: Term = lamG('G', grpdU(0), (G) =>
  lamG('g0', G, (g0) => {
    const cosObj = sigmaG('y', G, (y) => eqG(G, g0, y));
    const fibAtG0 = sigmaG('w', cosObj, (w) => eqG(G, fstG(w), g0));
    const loopG = eqG(G, g0, g0);

    const toFn = lamG('fb', fibAtG0, (fb) => {
      const y = fstG(fstG(fb));
      const p = sndG(fstG(fb)); // `g0 = y`
      const q = sndG(fb); // `y = g0`
      return eqTrans(G, g0, y, g0, q, p);
    });
    const fromFn = lamG('ell', loopG, (ell) =>
      pairG(
        'w',
        cosObj,
        (w) => eqG(G, fstG(w), g0),
        pairG('y', G, (y) => eqG(G, g0, y), g0, ell),
        refl(G, g0),
      ),
    );
    const rightInv = lamG('ell', loopG, (ell) => refl(loopG, ell));
    const leftInv = lamG('fb', fibAtG0, (fb) => {
      const y = fstG(fstG(fb));
      const p = sndG(fstG(fb));
      const q = sndG(fb); // `y = g0`
      const symQ = eqSym(G, y, g0, q); // `g0 = y`
      return appG(
        eqJ(
          G,
          g0,
          ['yv', 'sv'],
          (yv, sv) =>
            piG('pv', eqG(G, g0, yv), (pv) => {
              const fbV = pairG(
                'w',
                cosObj,
                (w) => eqG(G, fstG(w), g0),
                pairG('y0', G, (y0) => eqG(G, g0, y0), yv, pv),
                eqSym(G, g0, yv, sv),
              );
              return eqG(fibAtG0, appG(fromFn, appG(toFn, fbV)), fbV);
            }),
          lamG('pv', loopG, (pv) => refl(fibAtG0, appG(fromFn, pv))),
          y,
          symQ,
        ),
        p,
      );
    });
    return mkTypeEquiv(fibAtG0, loopG, toFn, fromFn, leftInv, rightInv);
  }),
);

// ============================================================================
// 4. Soundness & Negative Controls (`NC-13b` Part 3, `0` axioms!)
// ============================================================================

/**
 * **`NC-13b.3a` (`naiveUnmarkedConeNotInitialProof`, `0` axioms!)**:
 * In pointed strict categories `(C, c_*)`, `(TerminalCat, tt)` has contractible pointed maps out
 * (`≃ Unit`), whereas the unmarked cone `(1 ⋆ 1, north) ≃ (WalkingArrow, 0)` has TWO distinct
 * pointed endofunctors (`const_0` vs `id_WalkingArrow`), refuting contractibility into `Empty`!
 * Hence `(A, a_*) ↦ (1 ⋆ A, north)` does NOT preserve the initial pointed category `(1, tt)`
 * and CANNOT be a left adjoint on `Cat_+`!
 */
export const pointedArrowEndoG: Term = sigmaG(
  'F',
  funTypeGrpd(walkingArrowCat, walkingArrowCat),
  (F) =>
    eqG(
      objGrpd(walkingArrowCat),
      fapp0(walkingArrowCat, walkingArrowCat, F, walkingArrowZero),
      walkingArrowZero,
    ),
);

export const naiveUnmarkedConeNotInitialTy: Term = arrG(
  typeEquivG(pointedArrowEndoG, unitG),
  emptyG,
);

export const naiveUnmarkedConeNotInitialProof: Term = lamG(
  'badEqv',
  typeEquivG(pointedArrowEndoG, unitG),
  (badEqv) => {
    const fromU = fstG(sndG(badEqv));
    const leftInv = fstG(sndG(sndG(badEqv)));
    const objI = objGrpd(walkingArrowCat);

    const constZeroEndo = pairG(
      'F',
      funTypeGrpd(walkingArrowCat, walkingArrowCat),
      (F) => eqG(objI, fapp0(walkingArrowCat, walkingArrowCat, F, walkingArrowZero), walkingArrowZero),
      walkingArrowRec(
        walkingArrowCat,
        walkingArrowZero,
        walkingArrowZero,
        idCell(walkingArrowCat, walkingArrowZero),
      ),
      refl(objI, walkingArrowZero),
    );
    const idEndo = pairG(
      'F',
      funTypeGrpd(walkingArrowCat, walkingArrowCat),
      (F) => eqG(objI, fapp0(walkingArrowCat, walkingArrowCat, F, walkingArrowZero), walkingArrowZero),
      idFun(walkingArrowCat),
      refl(objI, walkingArrowZero),
    );

    const eqC = appG(leftInv, constZeroEndo); // `fromU(tt) = constZeroEndo`
    const eqI = appG(leftInv, idEndo); // `fromU(tt) = idEndo`
    const endoEq = eqTrans(
      pointedArrowEndoG,
      constZeroEndo,
      appG(fromU, tt),
      idEndo,
      eqI,
      eqSym(pointedArrowEndoG, appG(fromU, tt), constZeroEndo, eqC),
    );

    // Evaluate at `walkingArrowOne` and project to `Bool` (`0 ↦ false`, `1 ↦ true`):
    const toBoolAtOne = lamG('pe', pointedArrowEndoG, (pe) => {
      return fapp0(walkingArrowCat, walkingArrowCat, fstG(pe), walkingArrowOne);
    });
    const zeroEqOne = eqAp(
      pointedArrowEndoG,
      objI,
      toBoolAtOne,
      constZeroEndo,
      idEndo,
      endoEq,
    ); // `: walkingArrowZero = walkingArrowOne`!

    // Transport along `zeroEqOne` into `Hom_WalkingArrow(x, 0)` (`Hom(0,0) = Unit`, `Hom(1,0) = Empty`!):
    const homToZeroAtOne = eqJ(
      objI,
      walkingArrowZero,
      ['xv', '_p'],
      (xv) => objGrpd(homCat(walkingArrowCat, xv, walkingArrowZero)),
      idCell(walkingArrowCat, walkingArrowZero),
      walkingArrowOne,
      zeroEqOne,
    );
    return appG(walkingArrowHom10EmptyLocal, homToZeroAtOne);
  },
);

/** `NC-13b.3b`: Marked arrow `seg : 0 -> 1` in `WalkingArrow` is non-invertible (`0` axioms). */
export const markedWalkingArrowSegNotIsoTy: Term = arrG(
  isIsoCellG(walkingArrowCat, walkingArrowZero, walkingArrowOne, walkingArrowSeg),
  emptyG,
);
export const markedWalkingArrowSegNotIsoProof: Term = walkingArrowSegNotIsoProof;

/**
 * **`NC-13b.3c` (`bareVsRelativeConeBoolH1NeqProof`, `0` axioms!)**:
 * `H^1(Cone(Bool), Bool; Z) ≃ Int` is provably NOT equivalent to `H^1(Cone(Bool); Z) ≃ Unit`!
 */
export const bareVsRelativeConeBoolH1NeqTy: Term = arrG(
  typeEquivG(
    trunc0G(
      arrG(
        cofiberG(
          groupoidifyG(pathBoolCat),
          groupoidifyG(coneCat(pathBoolCat)),
          coneBaseInclMapTerm(pathBoolCat),
        ),
        circleG,
      ),
    ),
    trunc0G(arrG(groupoidifyG(coneCat(pathBoolCat)), circleG)),
  ),
  emptyG,
);

export const bareVsRelativeConeBoolH1NeqProof: Term = lamG(
  'badEqv',
  typeEquivG(
    trunc0G(
      arrG(
        cofiberG(
          groupoidifyG(pathBoolCat),
          groupoidifyG(coneCat(pathBoolCat)),
          coneBaseInclMapTerm(pathBoolCat),
        ),
        circleG,
      ),
    ),
    trunc0G(arrG(groupoidifyG(coneCat(pathBoolCat)), circleG)),
  ),
  (badEqv) => {
    const relT = trunc0G(
      arrG(
        cofiberG(
          groupoidifyG(pathBoolCat),
          groupoidifyG(coneCat(pathBoolCat)),
          coneBaseInclMapTerm(pathBoolCat),
        ),
        circleG,
      ),
    );
    const bareT = trunc0G(arrG(groupoidifyG(coneCat(pathBoolCat)), circleG));
    const intToRel = symTypeEquiv(
      relT,
      intCarrierG,
      globalRef('DirectedSpectra.relative_cone_bool_h1_equiv_int'),
    );
    const intEqvUnit = compTypeEquiv(
      intCarrierG,
      bareT,
      unitG,
      compTypeEquiv(intCarrierG, relT, bareT, intToRel, badEqv),
      globalRef('DirectedSpectra.bare_cone_bool_h1_equiv_unit'),
    );
    return appG(globalRef('Spectra.int_not_equiv_unit'), intEqvUnit);
  },
);

// ============================================================================
// 5. Built-In Stdlib Installer (`Cat.DirectedSpectra`)
// ============================================================================

let _cachedDirectedSpectraGlobals: GlobalEnv | null = null;

export function installDirectedConeSpectra(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('Not')) {
    installPrelude(env);
  }
  if (!env.tryGetDeclExact('Nat.add_comm')) {
    installNatLemmas(env);
  }
  if (!env.tryGetDeclExact('Circle.loopSpaceEquivInt')) {
    installHottCircle(env);
  }
  if (!env.tryGetDeclExact('Groupoidify.universal_equiv')) {
    installGroupoidification(env);
  }
  if (!env.tryGetDeclExact('JoinSpectra.cone_coslice_adj_equiv')) {
    installJoinConesAndSpectra(env);
  }
  if (!env.tryGetDeclExact('Spectra.cohomology_equiv_pi_neg_map_spectrum')) {
    installSpectraAndCohomology(env);
  }
  if (!env.tryGetDeclExact('Simplicial.intervalCodegS0')) {
    installSimplicialPathOut(env);
  }
  if (!env.tryGetDeclExact('Cubical.cubeCodeg2_0')) {
    installCubicalAndGrayCubes(env);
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

  if (!env.tryGetDeclExact('DirectedSpectra.marked_cone_coslice_adj_equiv')) {
    thmCore('DirectedSpectra.__coneToCosLaws', coneToCosLawsTy, coneToCosLawsProof);
    defCore('DirectedSpectra.__coneToCosMap', coneToCosMapTy, coneToCosMapDef);
    thmCore('DirectedSpectra.__cosToConeLaws', cosToConeLawsTy, cosToConeLawsProof);
    defCore('DirectedSpectra.__cosToConeMap', cosToConeMapTy, cosToConeMapDef);
    thmCore(
      'DirectedSpectra.__markedAdjCore',
      markedConeCosliceAdjEquivTy,
      markedAdjCoreProof,
    );
    thmCore(
      'DirectedSpectra.marked_cone_coslice_adj_equiv',
      markedConeCosliceAdjEquivTy,
      markedConeCosliceAdjEquivProof,
    );
    thmCore(
      'DirectedSpectra.bare_cone_groupoidify_equiv_unit',
      bareConeGroupoidifyEquivUnitTy,
      bareConeGroupoidifyEquivUnitProof,
    );
    thmCore(
      'DirectedSpectra.relative_cone_cofiber_equiv_susp',
      relativeConeCofiberEquivSuspTy,
      relativeConeCofiberEquivSuspProof,
    );
    thmCore(
      'DirectedSpectra.bare_cone_bool_h1_equiv_unit',
      bareConeBoolH1EquivUnitTy,
      bareConeBoolH1EquivUnitProof,
    );
    thmCore(
      'DirectedSpectra.__relBoolCofToCircle',
      relativeConeBoolCofiberEquivCircleTy,
      relBoolCofToCircleProof,
    );
    thmCore(
      'DirectedSpectra.relative_cone_bool_cofiber_equiv_circle',
      relativeConeBoolCofiberEquivCircleTy,
      relativeConeBoolCofiberEquivCircleProof,
    );
    thmCore(
      'DirectedSpectra.relative_cone_bool_h1_equiv_int',
      relativeConeBoolH1EquivIntTy,
      relativeConeBoolH1EquivIntProof,
    );
    thmCore(
      'DirectedSpectra.diagonal_coslice_fiber_equiv_loop',
      diagonalCosliceFiberEquivLoopTy,
      diagonalCosliceFiberEquivLoopProof,
    );

    // `NC-13b` Part 3 Soundness & Negative Controls
    thmCore(
      'DirectedSpectra.naive_unmarked_cone_not_initial',
      naiveUnmarkedConeNotInitialTy,
      naiveUnmarkedConeNotInitialProof,
    );
    thmCore(
      'DirectedSpectra.marked_walking_arrow_seg_not_iso',
      markedWalkingArrowSegNotIsoTy,
      markedWalkingArrowSegNotIsoProof,
    );
    thmCore(
      'DirectedSpectra.bare_vs_relative_cone_bool_h1_neq',
      bareVsRelativeConeBoolH1NeqTy,
      bareVsRelativeConeBoolH1NeqProof,
    );
  }
  void defCore;

  void circleBase;
  void coeG;
  void ifBool;
  void unitIsSetProof;
  return env;
}

export function ensureDirectedSpectraGlobals(): GlobalEnv {
  if (!_cachedDirectedSpectraGlobals) {
    const env = ElabEnv.empty();
    installDirectedConeSpectra(env);
    _cachedDirectedSpectraGlobals = env.globals;
  }
  return _cachedDirectedSpectraGlobals;
}
