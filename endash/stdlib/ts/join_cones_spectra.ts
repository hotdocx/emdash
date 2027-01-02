/**
 * Phase P4 Standard Library: Chapter 17 Weighted Colimits via Opposite Duality,
 * Computational Directed Join `JoinCat(A, B)` (`A ⋆ B`), Whole Mapping Equivalence,
 * Opposite Symmetry `(A ⋆ B)^op ≃ B^op ⋆ A^op`, `1 ⋆ 1 ≃ WalkingArrow`,
 * Cone–Coslice Adjunction `(1 ⋆ -, north) ⊣ (north ↓ -)`, Marked Meridian Fibre,
 * Native Ordinal Simplices `Δ_cat[n]`, Pointed `Map_*(S^1, G) ≃ Ω_* G`, &
 * `OmegaSpectrum` (`endash/src/stdlib/join_cones_spectra.ts`).
 *
 * Every construction and theorem is machine-checked inside the trusted `endash`
 * kernel with **0 axioms** (`axiomsUsed.size === 0`), while enforcing `NC-12a`
 * Part 2 (strict left-to-right non-invertibility of `A ⋆ B` even on groupoids!).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  catAsTerm,
  catCart,
  catVar,
  circleBase,
  circleG,
  circleInd,
  circleIndLoopBeta,
  circleIsGroupoid,
  compCell,
  compFun,
  constFun,
  constTransf,
  dualCat,
  dualFun,
  emptyExFalso,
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
  groupoidifyIsGroupoid,
  groupoidifyPt,
  groupoidifyRec,
  groupoidifyRecBeta,
  grpdU,
  homCat,
  idCell,
  idFun,
  idTransf,
  inl,
  inr,
  joinCat,
  joinCone1CatTransf,
  joinElimFun,
  joinInlFun,
  joinInrFun,
  joinObserveCross,
  lamFun,
  lamG,
  natG,
  objGrpd,
  opCat,
  pairG,
  pairNonDepG,
  pathCat,
  piFunext,
  piG,
  prodCat,
  prodG,
  refl,
  sigmaG,
  sndG,
  strictCatU,
  strictNatEq,
  succ,
  sumElim,
  sumG,
  tapp0,
  termCat,
  terminalCat,
  transfTypeGrpd,
  tt,
  unitG,
  walkingArrowCat,
  walkingArrowIsOneCat,
  walkingArrowOne,
  walkingArrowRec,
  walkingArrowSeg,
  walkingArrowZero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { DUAL_OP } from '../../prebuilt/types/duality';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  adjMateLeft,
  adjMateRight,
  adjUnit,
  adjunctionG,
  proveAdjMateLeftRight,
  proveAdjMateRightLeft,
} from './adjunction';
import {
  cat1Assoc,
  cat1Comp,
  cat1G,
  cat1Hom,
  cat1Id,
  cat1IdLeft,
  cat1IdRight,
  cat1Obj,
  functor1G,
  functor1Map0,
  functor1Map1,
  mkCat1,
  projAt,
  strictCatToCat1Fn,
} from './cat1_additive';
import { isIsoCellG, isSetGrpdG, mkInverseData, inverseDataG } from './equiv';
import {
  installGroupoidification,
  isGroupoidGrpdG,
} from './groupoidification';
import { installHottCircle } from './hott_circle';
import { installNatLemmas } from './nat_lemmas';
import { installPrelude } from './prelude';
import { intCarrierG, intZeroTerm } from './presented_modules_bridge';
import {
  compTypeEquiv,
  eqInSetIsProp,
  installWeightedLimits,
  isPropGrpdG,
  isSetCat1G,
  piOfPropIsProp,
  sigmaSubtypeEq,
  weight0,
  weight1,
  weightFam1G,
} from './weighted_limits';

const sharedToCat1 = (C: CatTerm): Term =>
  appG(globalRef('WeightedLimits.__toCat1'), catAsTerm(C));

// ============================================================================
// 1. Chapter 17.1–17.4: Weighted Colimits via Opposite Duality & LAPL (`0` axioms)
// ============================================================================

/** Opposite algebraic 1-category `opCat1(J) : Cat1`. */
export const opCat1DefFn: Term = lamG('J', cat1G, (J) => {
  const ObjJ = cat1Obj(J);
  const HomOp = lamG('x', ObjJ, (x) => lamG('y', ObjJ, (y) => cat1Hom(J, y, x)));
  const idOp = lamG('x', ObjJ, (x) => cat1Id(J, x));
  const compOp = lamG('x', ObjJ, (x) =>
    lamG('y', ObjJ, (y) =>
      lamG('z', ObjJ, (z) =>
        lamG('g', cat1Hom(J, z, y), (g) =>
          lamG('f', cat1Hom(J, y, x), (f) => cat1Comp(J, z, y, x, f, g)),
        ),
      ),
    ),
  );
  const idLeftOp = lamG('x', ObjJ, (x) =>
    lamG('y', ObjJ, (y) =>
      lamG('f', cat1Hom(J, y, x), (f) => cat1IdRight(J, y, x, f)),
    ),
  );
  const idRightOp = lamG('x', ObjJ, (x) =>
    lamG('y', ObjJ, (y) =>
      lamG('f', cat1Hom(J, y, x), (f) => cat1IdLeft(J, y, x, f)),
    ),
  );
  const assocOp = lamG('w', ObjJ, (w) =>
    lamG('x', ObjJ, (x) =>
      lamG('y', ObjJ, (y) =>
        lamG('z', ObjJ, (z) =>
          lamG('h', cat1Hom(J, z, y), (h) =>
            lamG('g', cat1Hom(J, y, x), (g) =>
              lamG('f', cat1Hom(J, x, w), (f) =>
                eqSym(
                  cat1Hom(J, z, w),
                  cat1Comp(J, z, x, w, f, cat1Comp(J, z, y, x, g, h)),
                  cat1Comp(J, z, y, w, cat1Comp(J, y, x, w, f, g), h),
                  cat1Assoc(J, z, y, x, w, f, g, h),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  return mkCat1(ObjJ, HomOp, idOp, compOp, idLeftOp, idRightOp, assocOp);
});

export const opCat1 = (J: Term): Term => appG(globalRef('JoinSpectra.opCat1'), J);

/** Opposite functor `opFunctor1(J, C, D) : Functor1(opCat1 J, opCat1 C)`. */
export const opFunctor1DefFn: Term = lamG('J', cat1G, (J) =>
  lamG('C', cat1G, (C) =>
    lamG('D', functor1G(J, C), (D) => {
      const opJ = opCat1(J);
      const opC = opCat1(C);
      const ObjJ = cat1Obj(J);
      const map0 = lamG('j', ObjJ, (j) => functor1Map0(D, j));
      const map1Ty = (m0: Term): Term =>
        piG('x', ObjJ, (x) =>
          piG('y', ObjJ, (y) => arrG(cat1Hom(opJ, x, y), cat1Hom(opC, appG(m0, x), appG(m0, y)))),
        );
      const map1 = lamG('x', ObjJ, (x) =>
        lamG('y', ObjJ, (y) =>
          lamG('f', cat1Hom(J, y, x), (f) => functor1Map1(D, y, x, f)),
        ),
      );
      const idLawTy = (m0: Term, m1: Term): Term =>
        piG('x', ObjJ, (x) =>
          eqG(
            cat1Hom(opC, appG(m0, x), appG(m0, x)),
            appG(m1, x, x, cat1Id(opJ, x)),
            cat1Id(opC, appG(m0, x)),
          ),
        );
      const compLawTy = (m0: Term, m1: Term): Term =>
        piG('x', ObjJ, (x) =>
          piG('y', ObjJ, (y) =>
            piG('z', ObjJ, (z) =>
              piG('g', cat1Hom(opJ, y, z), (g) =>
                piG('f', cat1Hom(opJ, x, y), (f) =>
                  eqG(
                    cat1Hom(opC, appG(m0, x), appG(m0, z)),
                    appG(m1, x, z, cat1Comp(opJ, x, y, z, g, f)),
                    cat1Comp(opC, appG(m0, x), appG(m0, y), appG(m0, z), appG(m1, y, z, g), appG(m1, x, y, f)),
                  ),
                ),
              ),
            ),
          ),
        );
      const dIdLaw = projAt(D, 2, 4);
      const dCompLaw = projAt(D, 3, 4);
      return pairG(
        'map0',
        arrG(ObjJ, cat1Obj(opC)),
        (m0) => sigmaG('map1', map1Ty(m0), (m1) => prodG(idLawTy(m0, m1), compLawTy(m0, m1))),
        map0,
        pairG(
          'map1',
          map1Ty(map0),
          (m1) => prodG(idLawTy(map0, m1), compLawTy(map0, m1)),
          map1,
          pairNonDepG(
            idLawTy(map0, map1),
            compLawTy(map0, map1),
            dIdLaw,
            lamG('x', ObjJ, (x) =>
              lamG('y', ObjJ, (y) =>
                lamG('z', ObjJ, (z) =>
                  lamG('g', cat1Hom(J, z, y), (g) =>
                    lamG('f', cat1Hom(J, y, x), (f) => appG(dCompLaw, z, y, x, f, g)),
                  ),
                ),
              ),
            ),
          ),
        ),
      );
    }),
  ),
);

export const opFunctor1 = (J: Term, C: Term, D: Term): Term =>
  appG(globalRef('JoinSpectra.opFunctor1'), J, C, D);

/**
 * Chapter 17.2 **Weighted Cocone & Weighted Colimit via Opposite Categories**:
 *   `WeightedCocone1(C, J, W, D, b) := WeightedCone1(opCat1 C, opCat1 J, W, opFunctor1(J, C, D), b)`
 *   `WeightedColimit1(C, J, W, D)  := WeightedLimit1(opCat1 C, opCat1 J, W, opFunctor1(J, C, D))`
 * where `W : WeightFam1(opCat1 J)` is a contravariant weight on `J`!
 */
export function weightedCocone1G(C: Term, J: Term, W: Term, D: Term, b: Term): Term {
  return appG(
    globalRef('WeightedLimits.WeightedCone1'),
    opCat1(C),
    opCat1(J),
    W,
    opFunctor1(J, C, D),
    b,
  );
}

export function weightedColimit1G(C: Term, J: Term, W: Term, D: Term): Term {
  return appG(
    globalRef('WeightedLimits.WeightedLimit1'),
    opCat1(C),
    opCat1(J),
    W,
    opFunctor1(J, C, D),
  );
}

/**
 * **Theorem 17.1 (`leftAdjointPreservesWeightedColimitsProof`, `0` axioms!)**:
 * For any native Došen adjunction `S ⊣ R : A <-> B` between locally-`hSet` strict categories,
 * any index category `J : Cat1`, any contravariant weight `W : WeightFam1(opCat1 J)`, and any
 * diagram `Diag : Functor1(J, toCat1 A)`, the left adjoint `S` preserves any `W`-weighted
 * colimit `C = colim^W Diag` (`S[C] = colim^W (S ∘ Diag)`), proved by the exact opposite
 * 3-step mate chain of Chapter 17.4!
 */
export const leftAdjointPreservesWeightedColimitsTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const CA = sharedToCat1(A);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const CB = sharedToCat1(B);
    return piG('hSetA', isSetCat1G(CA), () =>
      piG('hSetB', isSetCat1G(CB), () =>
        piG('S', funTypeGrpd(A, B), (S) =>
          piG('R', funTypeGrpd(B, A), (R) =>
            piG('adj', adjunctionG(A, B, S, R), () =>
              piG('J', cat1G, (J) =>
                piG('W', weightFam1G(opCat1(J)), (W) =>
                  piG('Diag', functor1G(J, CA), (Diag) =>
                    arrG(
                      weightedColimit1G(CA, J, W, Diag),
                      weightedColimit1G(
                        CB,
                        J,
                        W,
                        appG(globalRef('WeightedLimits.__postcompDiag'), catAsTerm(B), catAsTerm(A), S, J, Diag),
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
});

export const leftAdjointPreservesWeightedColimitsProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const CA = sharedToCat1(A);
  const opCA = opCat1(CA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const CB = sharedToCat1(B);
    const opCB = opCat1(CB);
    return lamG('hSetA', isSetCat1G(CA), (hSetA) =>
      lamG('hSetB', isSetCat1G(CB), (hSetB) =>
        lamG('S', funTypeGrpd(A, B), (S) =>
          lamG('R', funTypeGrpd(B, A), (R) =>
            lamG('adj', adjunctionG(A, B, S, R), (adj) =>
              lamG('J', cat1G, (J) =>
                lamG('W', weightFam1G(opCat1(J)), (W) =>
                  lamG('Diag', functor1G(J, CA), (Diag) =>
                    lamG('colimA', weightedColimit1G(CA, J, W, Diag), (colimA) => {
                      const opJ = opCat1(J);
                      const ObjJ = cat1Obj(J);
                      const C0 = fstG(colimA);
                      const repA = sndG(colimA);
                      const SC0 = fapp0(A, B, S, C0);
                      const SDiag = appG(
                        globalRef('WeightedLimits.__postcompDiag'),
                        catAsTerm(B),
                        catAsTerm(A),
                        S,
                        J,
                        Diag,
                      );
                      const opDiag = opFunctor1(J, CA, Diag);
                      const opSDiag = opFunctor1(J, CB, SDiag);
                      const RS = compFun(A, B, A, R, S);

                      const hSetOpA = lamG('x', objGrpd(A), (x) =>
                        lamG('y', objGrpd(A), (y) => appG(hSetA, y, x)),
                      );
                      const hSetOpB = lamG('x', objGrpd(B), (x) =>
                        lamG('y', objGrpd(B), (y) => appG(hSetB, y, x)),
                      );

                      const repB = lamG('b', objGrpd(B), (b) => {
                        const Rb = fapp0(B, A, R, b);
                        const homSCb = objGrpd(homCat(B, SC0, b)); // `cat1Hom(opCB, b, SC0)`
                        const homCRb = objGrpd(homCat(A, C0, Rb)); // `cat1Hom(opCA, Rb, C0)`
                        const coconeATy = weightedCocone1G(CA, J, W, Diag, Rb);
                        const coconeBTy = weightedCocone1G(CB, J, W, SDiag, b);

                        // 1. `Hom_B(S[C0], b) ≃ Hom_A(C0, R[b])` via mate transposition
                        const eq1 = mkInverseData(
                          homSCb,
                          homCRb,
                          lamG('k', homSCb, (k) => adjMateRight(A, B, S, R, adj, C0, b, k)),
                          lamG('h', homCRb, (h) => adjMateLeft(A, B, S, R, adj, C0, b, h)),
                          lamG('k', homSCb, (k) => proveAdjMateLeftRight(A, B, S, R, adj, C0, b, k)),
                          lamG('h', homCRb, (h) => proveAdjMateRightLeft(A, B, S, R, adj, C0, b, h)),
                        );

                        // 2. `Hom_A(C0, R[b]) ≃ WeightedCocone1(CA, J, W, Diag, R[b])`
                        const eq2 = appG(repA, Rb);

                        // 3. `WeightedCocone1(CA, J, W, Diag, R[b]) ≃ WeightedCocone1(CB, J, W, S ∘ Diag, b)`
                        const famATy = piG('j', ObjJ, (j) =>
                          arrG(weight0(W, j), objGrpd(homCat(A, functor1Map0(Diag, j), Rb))),
                        );
                        const famBTy = piG('j', ObjJ, (j) =>
                          arrG(weight0(W, j), objGrpd(homCat(B, fapp0(A, B, S, functor1Map0(Diag, j)), b))),
                        );

                        const coneLawOpA = (al: Term): Term =>
                          appG(globalRef('WeightedLimits.__coneLaw'), opCA, opJ, W, opDiag, Rb, al);
                        const coneLawOpB = (be: Term): Term =>
                          appG(globalRef('WeightedLimits.__coneLaw'), opCB, opJ, W, opSDiag, b, be);

                        const conePhi = lamG('cA', coconeATy, (cA) => {
                          const alpha = fstG(cA);
                          const lawA = sndG(cA);
                          const beta = lamG('j', ObjJ, (j) =>
                            lamG('w', weight0(W, j), (w) =>
                              adjMateLeft(A, B, S, R, adj, functor1Map0(Diag, j), b, appG(alpha, j, w)),
                            ),
                          );
                          // For `u : Hom_{opJ}(j, jp) = Hom_J(jp, j)`:
                          // Need `beta(j, w) ∘_B S[D(u)] = beta(jp, W(u)(w))`!
                          const lawB = lamG('j', ObjJ, (j) =>
                            lamG('jp', ObjJ, (jp) =>
                              lamG('u', cat1Hom(J, jp, j), (u) =>
                                lamG('w', weight0(W, j), (w) => {
                                  const Dj = functor1Map0(Diag, j);
                                  const Djp = functor1Map0(Diag, jp);
                                  const SDj = fapp0(A, B, S, Dj);
                                  const SDjp = fapp0(A, B, S, Djp);
                                  const Du = functor1Map1(Diag, jp, j, u); // `Djp ->_A Dj`
                                  const SDu = fappCell(A, B, S, Djp, Dj, Du);
                                  const alJW = appG(alpha, j, w); // `Dj ->_A Rb`
                                  const alJpWu = appG(alpha, jp, weight1(W, j, jp, u, w)); // `Djp ->_A Rb`
                                  // `lawA j jp u w : alJW ∘_A Du = alJpWu`
                                  const eqInA = appG(lawA, j, jp, u, w);
                                  const mateComp = adjMateLeft(
                                    A,
                                    B,
                                    S,
                                    R,
                                    adj,
                                    Djp,
                                    b,
                                    compCell(A, Djp, Dj, Rb, alJW, Du),
                                  );
                                  const step2 = eqAp(
                                    objGrpd(homCat(A, Djp, Rb)),
                                    objGrpd(homCat(B, SDjp, b)),
                                    lamG('z', objGrpd(homCat(A, Djp, Rb)), (z) =>
                                      adjMateLeft(A, B, S, R, adj, Djp, b, z),
                                    ),
                                    compCell(A, Djp, Dj, Rb, alJW, Du),
                                    alJpWu,
                                    eqInA,
                                  );
                                  // Naturality of `adjMateLeft`: `eps_b ∘ S[alJW] ∘ S[Du] = eps_b ∘ S[alJW ∘ Du]` (judgmental in StrictCat!)
                                  const lhsTerm = compCell(B, SDjp, SDj, b, appG(beta, j, w), SDu);
                                  return eqTrans(
                                    objGrpd(homCat(B, SDjp, b)),
                                    lhsTerm,
                                    mateComp,
                                    appG(beta, jp, weight1(W, j, jp, u, w)),
                                    step2,
                                    refl(objGrpd(homCat(B, SDjp, b)), mateComp),
                                  );
                                }),
                              ),
                            ),
                          );
                          return pairG('be', famBTy, coneLawOpB, beta, lawB);
                        });

                        const conePsi = lamG('cB', coconeBTy, (cB) => {
                          const beta = fstG(cB);
                          const lawB = sndG(cB);
                          const alpha = lamG('j', ObjJ, (j) =>
                            lamG('w', weight0(W, j), (w) =>
                              adjMateRight(A, B, S, R, adj, functor1Map0(Diag, j), b, appG(beta, j, w)),
                            ),
                          );
                          // Need `alpha(j, w) ∘_A Du = alpha(jp, W(u)(w))`!
                          // `alpha(j, w) ∘_A Du = R[beta(j, w)] ∘ η_{Dj} ∘ Du = R[beta(j, w)] ∘ R[S[Du]] ∘ η_{Djp} = R[beta(j, w) ∘ S[Du]] ∘ η_{Djp}`!
                          const lawA = lamG('j', ObjJ, (j) =>
                            lamG('jp', ObjJ, (jp) =>
                              lamG('u', cat1Hom(J, jp, j), (u) =>
                                lamG('w', weight0(W, j), (w) => {
                                  const Dj = functor1Map0(Diag, j);
                                  const Djp = functor1Map0(Diag, jp);
                                  const SDj = fapp0(A, B, S, Dj);
                                  const SDjp = fapp0(A, B, S, Djp);
                                  const Du = functor1Map1(Diag, jp, j, u); // `Djp ->_A Dj`
                                  const SDu = fappCell(A, B, S, Djp, Dj, Du);
                                  const beJW = appG(beta, j, w); // `SDj ->_B b`
                                  const R_beJW = fappCell(B, A, R, SDj, b, beJW);
                                  const etaDj = tapp0('cart', A, A, idFun(A), RS, adjUnit(adj), Dj);
                                  const etaDjp = tapp0('cart', A, A, idFun(A), RS, adjUnit(adj), Djp);
                                  const RS_Du = fappCell(A, A, RS, Djp, Dj, Du);
                                  // `strictNatEq(η, Du) : RS[Du] ∘ η_{Djp} = η_{Dj} ∘ Du`
                                  const natEtaSym = eqSym(
                                    objGrpd(homCat(A, Djp, fapp0(A, A, RS, Dj))),
                                    compCell(A, Djp, fapp0(A, A, RS, Djp), fapp0(A, A, RS, Dj), RS_Du, etaDjp),
                                    compCell(A, Djp, Dj, fapp0(A, A, RS, Dj), etaDj, Du),
                                    strictNatEq(A, A, idFun(A), RS, adjUnit(adj), Djp, Dj, Du),
                                  );
                                  const step1 = eqAp(
                                    objGrpd(homCat(A, Djp, fapp0(A, A, RS, Dj))),
                                    objGrpd(homCat(A, Djp, Rb)),
                                    lamG('q', objGrpd(homCat(A, Djp, fapp0(A, A, RS, Dj))), (q) =>
                                      compCell(A, Djp, fapp0(A, A, RS, Dj), Rb, R_beJW, q),
                                    ),
                                    compCell(A, Djp, Dj, fapp0(A, A, RS, Dj), etaDj, Du),
                                    compCell(A, Djp, fapp0(A, A, RS, Djp), fapp0(A, A, RS, Dj), RS_Du, etaDjp),
                                    natEtaSym,
                                  );
                                  const eqInB = appG(lawB, j, jp, u, w);
                                  const step2 = eqAp(
                                    objGrpd(homCat(B, SDjp, b)),
                                    objGrpd(homCat(A, Djp, Rb)),
                                    lamG('v', objGrpd(homCat(B, SDjp, b)), (v) =>
                                      adjMateRight(A, B, S, R, adj, Djp, b, v),
                                    ),
                                    compCell(B, SDjp, SDj, b, beJW, SDu),
                                    appG(beta, jp, weight1(W, j, jp, u, w)),
                                    eqInB,
                                  );
                                  return eqTrans(
                                    objGrpd(homCat(A, Djp, Rb)),
                                    compCell(A, Djp, Dj, Rb, appG(alpha, j, w), Du),
                                    adjMateRight(A, B, S, R, adj, Djp, b, compCell(B, SDjp, SDj, b, beJW, SDu)),
                                    appG(alpha, jp, weight1(W, j, jp, u, w)),
                                    step2,
                                    step1,
                                  );
                                }),
                              ),
                            ),
                          );
                          return pairG('al', famATy, coneLawOpA, alpha, lawA);
                        });

                        const leftConeInv = lamG('cA', coconeATy, (cA) => {
                          const alpha = fstG(cA);
                          const fstRound = lamG('j', ObjJ, (j) =>
                            lamG('w', weight0(W, j), (w) => {
                              const Dj = functor1Map0(Diag, j);
                              return adjMateRight(A, B, S, R, adj, Dj, b, adjMateLeft(A, B, S, R, adj, Dj, b, appG(alpha, j, w)));
                            }),
                          );
                          const eqFst = piFunext(
                            'j',
                            ObjJ,
                            (j) => arrG(weight0(W, j), objGrpd(homCat(A, functor1Map0(Diag, j), Rb))),
                            fstRound,
                            alpha,
                            lamG('j', ObjJ, (j) => {
                              const Dj = functor1Map0(Diag, j);
                              return piFunext(
                                'w',
                                weight0(W, j),
                                () => objGrpd(homCat(A, Dj, Rb)),
                                appG(fstRound, j),
                                appG(alpha, j),
                                lamG('w', weight0(W, j), (w) =>
                                  proveAdjMateRightLeft(A, B, S, R, adj, Dj, b, appG(alpha, j, w)),
                                ),
                              );
                            }),
                          );
                          return sigmaSubtypeEq(
                            'al',
                            famATy,
                            coneLawOpA,
                            (al) =>
                              appG(
                                globalRef('WeightedLimits.__coneLawIsProp'),
                                opCA,
                                hSetOpA,
                                opJ,
                                W,
                                opDiag,
                                Rb,
                                al,
                              ),
                            pairG('al', famATy, coneLawOpA, fstRound, sndG(appG(conePsi, appG(conePhi, cA)))),
                            cA,
                            eqFst,
                          );
                        });

                        const rightConeInv = lamG('cB', coconeBTy, (cB) => {
                          const beta = fstG(cB);
                          const fstRound = lamG('j', ObjJ, (j) =>
                            lamG('w', weight0(W, j), (w) => {
                              const Dj = functor1Map0(Diag, j);
                              return adjMateLeft(A, B, S, R, adj, Dj, b, adjMateRight(A, B, S, R, adj, Dj, b, appG(beta, j, w)));
                            }),
                          );
                          const eqFst = piFunext(
                            'j',
                            ObjJ,
                            (j) => arrG(weight0(W, j), objGrpd(homCat(B, fapp0(A, B, S, functor1Map0(Diag, j)), b))),
                            fstRound,
                            beta,
                            lamG('j', ObjJ, (j) => {
                              const Dj = functor1Map0(Diag, j);
                              const SDj = fapp0(A, B, S, Dj);
                              return piFunext(
                                'w',
                                weight0(W, j),
                                () => objGrpd(homCat(B, SDj, b)),
                                appG(fstRound, j),
                                appG(beta, j),
                                lamG('w', weight0(W, j), (w) =>
                                  proveAdjMateLeftRight(A, B, S, R, adj, Dj, b, appG(beta, j, w)),
                                ),
                              );
                            }),
                          );
                          return sigmaSubtypeEq(
                            'be',
                            famBTy,
                            coneLawOpB,
                            (be) =>
                              appG(
                                globalRef('WeightedLimits.__coneLawIsProp'),
                                opCB,
                                hSetOpB,
                                opJ,
                                W,
                                opSDiag,
                                b,
                                be,
                              ),
                            pairG('be', famBTy, coneLawOpB, fstRound, sndG(appG(conePhi, appG(conePsi, cB)))),
                            cB,
                            eqFst,
                          );
                        });

                        const eq3 = mkInverseData(coconeATy, coconeBTy, conePhi, conePsi, leftConeInv, rightConeInv);
                        const eq12 = compTypeEquiv(homSCb, homCRb, coconeATy, eq1, eq2);
                        return compTypeEquiv(homSCb, coconeATy, coconeBTy, eq12, eq3);
                      });

                      return pairG(
                        'L',
                        objGrpd(B),
                        (Lv) => piG('b', objGrpd(B), (b) => inverseDataG(objGrpd(homCat(B, Lv, b)), weightedCocone1G(CB, J, W, SDiag, b))),
                        SC0,
                        repB,
                      );
                    }),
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

// ============================================================================
// 2. Chapter 17.6–17.10: Computational `JoinCat(A, B)`, Whole Mapping Equivalence,
//    Opposite Symmetry `(A ⋆ B)^op ≃ B^op ⋆ A^op`, `1 ⋆ 1`, & `NC-12a` Part 2
// ============================================================================

export function joinTerminalProfTerm(A: CatTerm, B: CatTerm, codLevel = 0): Term {
  return constFun(prodCat(opCat(A), B), catCart(codLevel), catAsTerm(terminalCat));
}

export function joinHomProfTerm(
  A: CatTerm,
  B: CatTerm,
  E: CatTerm,
  codLevel: number,
  F: Term,
  G: Term,
): Term {
  const prodDom = prodCat(opCat(A), B);
  return lamFun('ab', prodDom, catCart(codLevel), (ab) =>
    catAsTerm(
      homCat(
        E,
        fapp0(A, E, F, fstG(ab)),
        fapp0(B, E, G, sndG(ab)),
      ),
    ),
  );
}

export function joinCrossTransfTypeG(
  A: CatTerm,
  B: CatTerm,
  E: CatTerm,
  codLevel: number,
  F: Term,
  G: Term,
): Term {
  return transfTypeGrpd(
    'cart',
    prodCat(opCat(A), B),
    catCart(codLevel),
    joinTerminalProfTerm(A, B, codLevel),
    joinHomProfTerm(A, B, E, codLevel, F, G),
  );
}

/** Universal cross transformation `joinCrossTransf(A, B) : TerminalProf => Hom_{A ⋆ B}(inl -, inr -)`. */
export function joinUniversalCrossTransf(A: CatTerm, B: CatTerm, level = 0): Term {
  return idTransf('cart', prodCat(opCat(A), B), catCart(level), joinTerminalProfTerm(A, B, level));
}

/** Whole object classifier `JoinMapData(A, B, E) := Σ (F : A -> E) (G : B -> E), JoinCrossTransf(A, B, E, F, G)`. */
export function joinMapDataG(A: CatTerm, B: CatTerm, E: CatTerm, codLevel = 0): Term {
  return sigmaG('F', funTypeGrpd(A, E), (F) =>
    sigmaG('G', funTypeGrpd(B, E), (G) => joinCrossTransfTypeG(A, B, E, codLevel, F, G)),
  );
}

/**
 * **Whole `JoinCat(A, B)` Universal Mapping Equivalence (`joinUniversalEquivProof`, `0` axioms!)**:
 *   `Functor(A ⋆ B, E) ≃ Σ (F : Functor(A, E)) (G : Functor(B, E)), JoinCrossTransf(A, B, E, F, G)`
 * where **BOTH** `extend(observe(H)) ≡ H` and `observe(extend(d)) ≡ d` hold **by judgmental `refl`**!
 */
export const joinUniversalEquivTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('E_u', strictCatU(0), (_Eu, sE) => {
      const E = catVar(sE);
      return inverseDataG(funTypeGrpd(joinCat(A, B), E), joinMapDataG(A, B, E, 0));
    });
  });
});

export const joinUniversalEquivProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('E_u', strictCatU(0), (_Eu, sE) => {
      const E = catVar(sE);
      const J = joinCat(A, B);
      const funJE = funTypeGrpd(J, E);
      const dataTy = joinMapDataG(A, B, E, 0);
      const observe = lamG('H', funJE, (H) => {
        const F = compFun(A, J, E, H, joinInlFun(A, B));
        const G = compFun(B, J, E, H, joinInrFun(A, B));
        const gamma = joinObserveCross(A, B, E, H);
        return pairG(
          'F',
          funTypeGrpd(A, E),
          (Fv) => sigmaG('G', funTypeGrpd(B, E), (Gv) => joinCrossTransfTypeG(A, B, E, 0, Fv, Gv)),
          F,
          pairG(
            'G',
            funTypeGrpd(B, E),
            (Gv) => joinCrossTransfTypeG(A, B, E, 0, F, Gv),
            G,
            gamma,
          ),
        );
      });
      const extend = lamG('d', dataTy, (d) =>
        joinElimFun(A, B, E, fstG(d), fstG(sndG(d)), sndG(sndG(d))),
      );
      return mkInverseData(
        funJE,
        dataTy,
        observe,
        extend,
        lamG('H', funJE, (H) => refl(funJE, H)),
        lamG('d', dataTy, (d) => refl(dataTy, d)),
      );
    });
  });
});

/** Bifunctorial join map `joinMapFun(F, G) : A ⋆ B -> A2 ⋆ B2`. */
export function joinMapFunTerm(
  A: CatTerm,
  B: CatTerm,
  A2: CatTerm,
  B2: CatTerm,
  F: Term,
  G: Term,
  level = 0,
): Term {
  const J2 = joinCat(A2, B2);
  return joinElimFun(
    A,
    B,
    J2,
    compFun(A, A2, J2, joinInlFun(A2, B2), F),
    compFun(B, B2, J2, joinInrFun(A2, B2), G),
    joinUniversalCrossTransf(A, B, level),
  );
}

/**
 * **Opposite Symmetry (`joinOpIsoSwapProof`, `0` axioms!)**:
 * Strict isomorphism of categories `(A ⋆ B)^op ≅ B^op ⋆ A^op` whose round-trips
 * `from ∘ to ≡ id_{(A ⋆ B)^op}` and `to ∘ from ≡ id_{B^op ⋆ A^op}` hold **by judgmental `refl`**!
 */
export const joinOpIsoSwapTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const opAB = opCat(joinCat(A, B));
    const swapBA = joinCat(opCat(B), opCat(A));
    return sigmaG('to', funTypeGrpd(opAB, swapBA), (to) =>
      sigmaG('from', funTypeGrpd(swapBA, opAB), (from) =>
        prodG(
          eqG(funTypeGrpd(opAB, opAB), compFun(opAB, swapBA, opAB, from, to), idFun(opAB)),
          eqG(funTypeGrpd(swapBA, swapBA), compFun(swapBA, opAB, swapBA, to, from), idFun(swapBA)),
        ),
      ),
    );
  });
});

export const joinOpIsoSwapProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const opAB = opCat(joinCat(A, B));
    const swapBA = joinCat(opCat(B), opCat(A));
    // `from : B^op ⋆ A^op -> (A ⋆ B)^op` sends `inl b |-> inr b` and `inr a |-> inl a`!
    const fromFn = joinElimFun(
      opCat(B),
      opCat(A),
      opAB,
      dualFun(DUAL_OP, B, joinCat(A, B), joinInrFun(A, B)),
      dualFun(DUAL_OP, A, joinCat(A, B), joinInlFun(A, B)),
      joinUniversalCrossTransf(opCat(B), opCat(A), 0),
    );
    // `to : (A ⋆ B)^op -> B^op ⋆ A^op` is `(A ⋆ B -> (B^op ⋆ A^op)^op)^op`!
    const innerToOp = joinElimFun(
      A,
      B,
      opCat(swapBA),
      dualFun(DUAL_OP, opCat(A), swapBA, joinInrFun(opCat(B), opCat(A))),
      dualFun(DUAL_OP, opCat(B), swapBA, joinInlFun(opCat(B), opCat(A))),
      joinUniversalCrossTransf(A, B, 0),
    );
    const toFn = dualFun(DUAL_OP, joinCat(A, B), opCat(swapBA), innerToOp);
    const lawsTy = (t: Term, f: Term): Term =>
      prodG(
        eqG(funTypeGrpd(opAB, opAB), compFun(opAB, swapBA, opAB, f, t), idFun(opAB)),
        eqG(funTypeGrpd(swapBA, swapBA), compFun(swapBA, opAB, swapBA, t, f), idFun(swapBA)),
      );
    return pairG(
      'to',
      funTypeGrpd(opAB, swapBA),
      (t) => sigmaG('from', funTypeGrpd(swapBA, opAB), (f) => lawsTy(t, f)),
      toFn,
      pairG(
        'from',
        funTypeGrpd(swapBA, opAB),
        (f) => lawsTy(toFn, f),
        fromFn,
        pairNonDepG(
          eqG(funTypeGrpd(opAB, opAB), compFun(opAB, swapBA, opAB, fromFn, toFn), idFun(opAB)),
          eqG(funTypeGrpd(swapBA, swapBA), compFun(swapBA, opAB, swapBA, toFn, fromFn), idFun(swapBA)),
          refl(funTypeGrpd(opAB, opAB), idFun(opAB)),
          refl(funTypeGrpd(swapBA, swapBA), idFun(swapBA)),
        ),
      ),
    );
  });
});

/**
 * **`1 ⋆ 1` Classifies Directed Arrows (`joinOneOneMapEquivProof` & `1 ⋆ 1 <-> WalkingArrow`, `0` axioms!)**:
 *   `Functor(1 ⋆ 1, E) ≃ Σ (e0 e1 : Obj E), Obj(Hom_E(e0, e1))`
 * with BOTH roundtrips holding **by judgmental `refl`**!
 */
export const joinOneOneCat: CatTerm = joinCat(terminalCat, terminalCat);

export const joinOneOneToWalkingArrowFun: Term = joinElimFun(
  terminalCat,
  terminalCat,
  walkingArrowCat,
  constFun(terminalCat, walkingArrowCat, walkingArrowZero),
  constFun(terminalCat, walkingArrowCat, walkingArrowOne),
  joinCone1CatTransf(
    terminalCat,
    terminalCat,
    walkingArrowCat,
    walkingArrowIsOneCat,
    constFun(terminalCat, walkingArrowCat, walkingArrowZero),
    constFun(terminalCat, walkingArrowCat, walkingArrowOne),
    lamG('_a', unitG, () => lamG('_b', unitG, () => walkingArrowSeg)),
    lamG('_a0', unitG, () =>
      lamG('_a1', unitG, () =>
        lamG('_f', unitG, () =>
          lamG('_b', unitG, () =>
            refl(objGrpd(homCat(walkingArrowCat, walkingArrowZero, walkingArrowOne)), walkingArrowSeg),
          ),
        ),
      ),
    ),
    lamG('_a', unitG, () =>
      lamG('_b0', unitG, () =>
        lamG('_b1', unitG, () =>
          lamG('_g', unitG, () =>
            refl(objGrpd(homCat(walkingArrowCat, walkingArrowZero, walkingArrowOne)), walkingArrowSeg),
          ),
        ),
      ),
    ),
  ),
);

export const walkingArrowToJoinOneOneFun: Term = walkingArrowRec(
  joinOneOneCat,
  inl(unitG, unitG, tt),
  inr(unitG, unitG, tt),
  tt,
);

export const joinOneOneMapEquivTy: Term = piG('E_u', strictCatU(0), (_Eu, sE) => {
  const E = catVar(sE);
  const arrowData = sigmaG('e0', objGrpd(E), (e0) =>
    sigmaG('e1', objGrpd(E), (e1) => objGrpd(homCat(E, e0, e1))),
  );
  return inverseDataG(funTypeGrpd(joinOneOneCat, E), arrowData);
});

export const joinOneOneMapEquivProof: Term = lamG('E_u', strictCatU(0), (_Eu, sE) => {
  const E = catVar(sE);
  const funTy = funTypeGrpd(joinOneOneCat, E);
  const arrowData = sigmaG('e0', objGrpd(E), (e0) =>
    sigmaG('e1', objGrpd(E), (e1) => objGrpd(homCat(E, e0, e1))),
  );
  const prod11 = prodCat(opCat(terminalCat), terminalCat);
  const toFn = lamG('H', funTy, (H) => {
    const e0 = fapp0(joinOneOneCat, E, H, inl(unitG, unitG, tt));
    const e1 = fapp0(joinOneOneCat, E, H, inr(unitG, unitG, tt));
    const f = fappCell(joinOneOneCat, E, H, inl(unitG, unitG, tt), inr(unitG, unitG, tt), tt);
    return pairG(
      'e0',
      objGrpd(E),
      (x0) => sigmaG('e1', objGrpd(E), (x1) => objGrpd(homCat(E, x0, x1))),
      e0,
      pairG('e1', objGrpd(E), (x1) => objGrpd(homCat(E, e0, x1)), e1, f),
    );
  });
  const fromFn = lamG('d', arrowData, (d) => {
    const e0 = fstG(d);
    const e1 = fstG(sndG(d));
    const f = sndG(sndG(d));
    const F = constFun(terminalCat, E, e0);
    const G = constFun(terminalCat, E, e1);
    const gamma = constTransf(
      'cart',
      prod11,
      catCart(0),
      catAsTerm(terminalCat),
      catAsTerm(homCat(E, e0, e1)),
      constFun(terminalCat, homCat(E, e0, e1), f),
    );
    return joinElimFun(terminalCat, terminalCat, E, F, G, gamma);
  });
  return mkInverseData(
    funTy,
    arrowData,
    toFn,
    fromFn,
    lamG('H', funTy, (H) => refl(funTy, H)),
    lamG('d', arrowData, (d) => refl(arrowData, d)),
  );
});

/**
 * **`NC-12a` Part 2 Soundness Controls (`0` axioms!)**:
 *   1. `joinGroupoidNoBackwardProof`: Even when BOTH factors are non-trivial groupoids
 *      (`Path(Circle) ⋆ Path(Circle)`), backward homs `Hom(inr b, inl a)` are strictly uninhabited!
 *   2. `joinCrossNotIsoProof`: For ANY `A, B : StrictCat 0` and `(a : Obj A, b : Obj B)`,
 *      the universal left-to-right join cross cell `tt : Hom_{A ⋆ B}(inl a, inr b)` is NEVER an
 *      isomorphism (`IsIso(tt) -> Empty`)!
 */
export const joinCircleCat: CatTerm = joinCat(pathCat(circleG), pathCat(circleG));

export const joinCircleBackwardHomFn: Term = lamG('b', circleG, (b) =>
  lamG('a', circleG, (a) =>
    objGrpd(homCat(joinCircleCat, inr(circleG, circleG, b), inl(circleG, circleG, a))),
  ),
);

export const joinGroupoidNoBackwardTy: Term = piG('b', circleG, (b) =>
  piG('a', circleG, (a) =>
    arrG(
      objGrpd(homCat(joinCircleCat, inr(circleG, circleG, b), inl(circleG, circleG, a))),
      emptyG,
    ),
  ),
);

export const joinGroupoidNoBackwardProof: Term = lamG('b', circleG, () =>
  lamG('a', circleG, () => lamG('back', emptyG, (back) => back)),
);

export const joinCrossNotIsoTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const J = joinCat(A, B);
    return piG('a', objGrpd(A), (a) =>
      piG('b', objGrpd(B), (b) =>
        arrG(
          isIsoCellG(J, inl(objGrpd(A), objGrpd(B), a), inr(objGrpd(A), objGrpd(B), b), tt),
          emptyG,
        ),
      ),
    );
  });
});

export const joinCrossNotIsoProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const J = joinCat(A, B);
    return lamG('a', objGrpd(A), (a) =>
      lamG('b', objGrpd(B), (b) =>
        lamG(
          'isoWitness',
          isIsoCellG(J, inl(objGrpd(A), objGrpd(B), a), inr(objGrpd(A), objGrpd(B), b), tt),
          (isoWitness) => fstG(isoWitness),
        ),
      ),
    );
  });
});

// ============================================================================
// 3. Chapter 17.8: Cone–Coslice Adjunction `(1 ⋆ -, north) ⊣ (north ↓ -)`,
//    Marked Meridian Fibre `Σ^+(A, H_A) ≃ A`, & Ordinal Simplices `Δ_cat[n]`
// ============================================================================

/**
 * Algebraic 1-categorical Coslice `(e0 ↓ E) : Cat1` for any locally-`hSet` `E : Cat1` and `e0 : Obj E`:
 *   - Objects: `Σ (e : Obj E), Hom_E(e0, e)`
 *   - Morphisms `(e1, u1) -> (e2, u2)`: `Σ (p : Hom_E(e1, e2)), p ∘_E u1 = u2`
 */
export function cosliceObj1G(E: Term, e0: Term): Term {
  return sigmaG('e', cat1Obj(E), (e) => cat1Hom(E, e0, e));
}

export function cosliceHom1G(E: Term, e0: Term, x: Term, y: Term): Term {
  const e1 = fstG(x);
  const u1 = sndG(x);
  const e2 = fstG(y);
  const u2 = sndG(y);
  return sigmaG('p', cat1Hom(E, e1, e2), (p) =>
    eqG(cat1Hom(E, e0, e2), cat1Comp(E, e0, e1, e2, p, u1), u2),
  );
}

export const cosliceCat1DefFn: Term = lamG('E', cat1G, (E) =>
  lamG('hSetE', isSetCat1G(E), (hSetE) =>
    lamG('e0', cat1Obj(E), (e0) => {
      const Obj = cosliceObj1G(E, e0);
      const Hom = lamG('x', Obj, (x) => lamG('y', Obj, (y) => cosliceHom1G(E, e0, x, y)));
      const triLaw = (x: Term, y: Term, p: Term): Term =>
        eqG(cat1Hom(E, e0, fstG(y)), cat1Comp(E, e0, fstG(x), fstG(y), p, sndG(x)), sndG(y));
      const triProp = (x: Term, y: Term, p: Term): Term =>
        eqInSetIsProp(
          cat1Hom(E, e0, fstG(y)),
          appG(hSetE, e0, fstG(y)),
          cat1Comp(E, e0, fstG(x), fstG(y), p, sndG(x)),
          sndG(y),
        );
      const id = lamG('x', Obj, (x) =>
        pairG(
          'p',
          cat1Hom(E, fstG(x), fstG(x)),
          (p) => triLaw(x, x, p),
          cat1Id(E, fstG(x)),
          cat1IdLeft(E, e0, fstG(x), sndG(x)),
        ),
      );
      const comp = lamG('x', Obj, (x) =>
        lamG('y', Obj, (y) =>
          lamG('z', Obj, (z) =>
            lamG('g', cosliceHom1G(E, e0, y, z), (g) =>
              lamG('f', cosliceHom1G(E, e0, x, y), (f) => {
                const ex = fstG(x);
                const ux = sndG(x);
                const ey = fstG(y);
                const uy = sndG(y);
                const ez = fstG(z);
                const uz = sndG(z);
                const pf = fstG(f);
                const eqf = sndG(f);
                const pg = fstG(g);
                const eqg = sndG(g);
                const compPGPF = cat1Comp(E, ex, ey, ez, pg, pf);
                // `(pg ∘ pf) ∘ ux = pg ∘ (pf ∘ ux) = pg ∘ uy = uz`
                const s1 = eqSym(
                  cat1Hom(E, e0, ez),
                  cat1Comp(E, e0, ey, ez, pg, cat1Comp(E, e0, ex, ey, pf, ux)),
                  cat1Comp(E, e0, ex, ez, compPGPF, ux),
                  cat1Assoc(E, e0, ex, ey, ez, pg, pf, ux),
                );
                const s2 = eqAp(
                  cat1Hom(E, e0, ey),
                  cat1Hom(E, e0, ez),
                  lamG('m', cat1Hom(E, e0, ey), (m) => cat1Comp(E, e0, ey, ez, pg, m)),
                  cat1Comp(E, e0, ex, ey, pf, ux),
                  uy,
                  eqf,
                );
                const s12 = eqTrans(
                  cat1Hom(E, e0, ez),
                  cat1Comp(E, e0, ex, ez, compPGPF, ux),
                  cat1Comp(E, e0, ey, ez, pg, cat1Comp(E, e0, ex, ey, pf, ux)),
                  cat1Comp(E, e0, ey, ez, pg, uy),
                  s2,
                  s1,
                );
                const triComp = eqTrans(
                  cat1Hom(E, e0, ez),
                  cat1Comp(E, e0, ex, ez, compPGPF, ux),
                  cat1Comp(E, e0, ey, ez, pg, uy),
                  uz,
                  eqg,
                  s12,
                );
                return pairG('p', cat1Hom(E, ex, ez), (p) => triLaw(x, z, p), compPGPF, triComp);
              }),
            ),
          ),
        ),
      );
      const idLeft = lamG('x', Obj, (x) =>
        lamG('y', Obj, (y) =>
          lamG('f', cosliceHom1G(E, e0, x, y), (f) =>
            sigmaSubtypeEq(
              'p',
              cat1Hom(E, fstG(x), fstG(y)),
              (p) => triLaw(x, y, p),
              (p) => triProp(x, y, p),
              appG(comp, x, y, y, appG(id, y), f),
              f,
              cat1IdLeft(E, fstG(x), fstG(y), fstG(f)),
            ),
          ),
        ),
      );
      const idRight = lamG('x', Obj, (x) =>
        lamG('y', Obj, (y) =>
          lamG('f', cosliceHom1G(E, e0, x, y), (f) =>
            sigmaSubtypeEq(
              'p',
              cat1Hom(E, fstG(x), fstG(y)),
              (p) => triLaw(x, y, p),
              (p) => triProp(x, y, p),
              appG(comp, x, x, y, f, appG(id, x)),
              f,
              cat1IdRight(E, fstG(x), fstG(y), fstG(f)),
            ),
          ),
        ),
      );
      const assoc = lamG('w', Obj, (w) =>
        lamG('x', Obj, (x) =>
          lamG('y', Obj, (y) =>
            lamG('z', Obj, (z) =>
              lamG('h', cosliceHom1G(E, e0, y, z), (h) =>
                lamG('g', cosliceHom1G(E, e0, x, y), (g) =>
                  lamG('f', cosliceHom1G(E, e0, w, x), (f) =>
                    sigmaSubtypeEq(
                      'p',
                      cat1Hom(E, fstG(w), fstG(z)),
                      (p) => triLaw(w, z, p),
                      (p) => triProp(w, z, p),
                      appG(comp, w, y, z, h, appG(comp, w, x, y, g, f)),
                      appG(comp, w, x, z, appG(comp, x, y, z, h, g), f),
                      cat1Assoc(E, fstG(w), fstG(x), fstG(y), fstG(z), fstG(h), fstG(g), fstG(f)),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      );
      return mkCat1(Obj, Hom, id, comp, idLeft, idRight, assoc);
    }),
  ),
);

export const cosliceCat1 = (E: Term, hSetE: Term, e0: Term): Term =>
  appG(globalRef('JoinSpectra.CosliceCat1'), E, hSetE, e0);

/**
 * Conical join-cone data out of `(1 ⋆ C, north)` into `(E, e0)` in `Cat1`:
 *   `PointedJoinCone1(C, E, e0) := Σ (G : Functor1(C, E)) (leg : Π c, Hom_E(e0, G0 c)), Π c1 c2 f, G1(f) ∘ leg(c1) = leg(c2)`
 */
export function pointedJoinConeLaw1G(C: Term, E: Term, e0: Term, G: Term, leg: Term): Term {
  const ObjC = cat1Obj(C);
  return piG('c1', ObjC, (c1) =>
    piG('c2', ObjC, (c2) =>
      piG('f', cat1Hom(C, c1, c2), (f) =>
        eqG(
          cat1Hom(E, e0, functor1Map0(G, c2)),
          cat1Comp(E, e0, functor1Map0(G, c1), functor1Map0(G, c2), functor1Map1(G, c1, c2, f), appG(leg, c1)),
          appG(leg, c2),
        ),
      ),
    ),
  );
}

export function pointedJoinCone1G(C: Term, E: Term, e0: Term): Term {
  const ObjC = cat1Obj(C);
  return sigmaG('G', functor1G(C, E), (G) =>
    sigmaG(
      'leg',
      piG('c', ObjC, (c) => cat1Hom(E, e0, functor1Map0(G, c))),
      (leg) => pointedJoinConeLaw1G(C, E, e0, G, leg),
    ),
  );
}

/**
 * **Cone–Coslice Adjunction Equivalence (`coneCosliceAdjEquivProof`, `0` axioms!)**:
 *   - Whole ω-level: `Functor(1 ⋆ C, E) ≃ Σ (e0 : Obj E) (G : Functor(C, E)), JoinCrossTransf(1, C, E, Const(e0), G)`
 *     with BOTH roundtrips holding **by judgmental `refl`** (`joinConeApexEquivProof`)!
 *   - 1-categorical `(1 ⋆ -, north) ⊣ (north ↓ -)`:
 *     `PointedJoinCone1(C, E, e0) ≃ Functor1(C, CosliceCat1(E, hSetE, e0))` (`0` axioms)!
 */
export const joinConeApexEquivTy: Term = piG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return piG('E_u', strictCatU(0), (_Eu, sE) => {
    const E = catVar(sE);
    const coneApexData = sigmaG('e0', objGrpd(E), (e0) =>
      sigmaG('G', funTypeGrpd(C, E), (G) =>
        joinCrossTransfTypeG(terminalCat, C, E, 0, constFun(terminalCat, E, e0), G),
      ),
    );
    return inverseDataG(funTypeGrpd(joinCat(terminalCat, C), E), coneApexData);
  });
});

export const joinConeApexEquivProof: Term = lamG('C_u', strictCatU(0), (_Cu, sC) => {
  const C = catVar(sC);
  return lamG('E_u', strictCatU(0), (_Eu, sE) => {
    const E = catVar(sE);
    const coneC = joinCat(terminalCat, C);
    const funTy = funTypeGrpd(coneC, E);
    const coneApexData = sigmaG('e0', objGrpd(E), (e0) =>
      sigmaG('G', funTypeGrpd(C, E), (G) =>
        joinCrossTransfTypeG(terminalCat, C, E, 0, constFun(terminalCat, E, e0), G),
      ),
    );
    const toFn = lamG('H', funTy, (H) => {
      const e0 = fapp0(coneC, E, H, inl(unitG, objGrpd(C), tt));
      const G = compFun(C, coneC, E, H, joinInrFun(terminalCat, C));
      const gamma = joinObserveCross(terminalCat, C, E, H);
      return pairG(
        'e0',
        objGrpd(E),
        (x0) =>
          sigmaG('G', funTypeGrpd(C, E), (Gv) =>
            joinCrossTransfTypeG(terminalCat, C, E, 0, constFun(terminalCat, E, x0), Gv),
          ),
        e0,
        pairG(
          'G',
          funTypeGrpd(C, E),
          (Gv) => joinCrossTransfTypeG(terminalCat, C, E, 0, constFun(terminalCat, E, e0), Gv),
          G,
          gamma,
        ),
      );
    });
    const fromFn = lamG('d', coneApexData, (d) =>
      joinElimFun(
        terminalCat,
        C,
        E,
        constFun(terminalCat, E, fstG(d)),
        fstG(sndG(d)),
        sndG(sndG(d)),
      ),
    );
    return mkInverseData(
      funTy,
      coneApexData,
      toFn,
      fromFn,
      lamG('H', funTy, (H) => refl(funTy, H)),
      lamG('d', coneApexData, (d) => refl(coneApexData, d)),
    );
  });
});

function functor1LawsTyG(C: Term, D: Term, m0: Term, m1: Term): Term {
  const ObjC = cat1Obj(C);
  const idL = piG('c', ObjC, (c) =>
    eqG(cat1Hom(D, appG(m0, c), appG(m0, c)), appG(m1, c, c, cat1Id(C, c)), cat1Id(D, appG(m0, c))),
  );
  const compL = piG('c1', ObjC, (c1) =>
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
  );
  return prodG(idL, compL);
}

const joinPropIsSetTy: Term = piG('P', grpdU(0), (P) => arrG(isPropGrpdG(P), isSetGrpdG(P)));

const joinPropIsSetProof: Term = lamG('P', grpdU(0), (P) =>
  lamG('hProp', isPropGrpdG(P), (hProp) =>
    lamG('x', P, (x) => {
      const g = (w: Term): Term => appG(hProp, x, w);
      const canon = (y0: Term, z0: Term): Term =>
        eqTrans(P, y0, x, z0, g(z0), eqSym(P, x, y0, g(y0)));
      const canonRefl = (y0: Term): Term =>
        eqJ(
          P,
          x,
          ['w', 'pw'],
          (w, pw) => eqG(eqG(P, w, w), eqTrans(P, w, x, w, pw, eqSym(P, x, w, pw)), refl(P, w)),
          refl(eqG(P, x, x), refl(P, x)),
          y0,
          g(y0),
        );
      const canonEqId = (y0: Term, z0: Term, r: Term): Term =>
        eqJ(
          P,
          y0,
          ['z', 'rz'],
          (z, rz) => eqG(eqG(P, y0, z), canon(y0, z), rz),
          canonRefl(y0),
          z0,
          r,
        );
      return lamG('y', P, (y) =>
        lamG('p', eqG(P, x, y), (p) =>
          lamG('q', eqG(P, x, y), (q) =>
            eqTrans(
              eqG(P, x, y),
              p,
              canon(x, y),
              q,
              canonEqId(x, y, q),
              eqSym(eqG(P, x, y), canon(x, y), p, canonEqId(x, y, p)),
            ),
          ),
        ),
      );
    }),
  ),
);

const joinCosHomIsSetTy: Term = piG('E', cat1G, (E) =>
  piG('hSetE', isSetCat1G(E), (hSetE) =>
    piG('e0', cat1Obj(E), (e0) => isSetCat1G(cosliceCat1(E, hSetE, e0))),
  ),
);

const joinCosHomIsSetProof: Term = lamG('E', cat1G, (E) =>
  lamG('hSetE', isSetCat1G(E), (hSetE) =>
    lamG('e0', cat1Obj(E), (e0) => {
      const CosObj = cosliceObj1G(E, e0);
      return lamG('x', CosObj, (x) =>
        lamG('y', CosObj, (y) => {
          const S = cosliceHom1G(E, e0, x, y);
          const baseHom = cat1Hom(E, fstG(x), fstG(y));
          const triLaw = (p: Term): Term =>
            eqG(cat1Hom(E, e0, fstG(y)), cat1Comp(E, e0, fstG(x), fstG(y), p, sndG(x)), sndG(y));
          const triProp = (p: Term): Term =>
            eqInSetIsProp(
              cat1Hom(E, e0, fstG(y)),
              appG(hSetE, e0, fstG(y)),
              cat1Comp(E, e0, fstG(x), fstG(y), p, sndG(x)),
              sndG(y),
            );
          return lamG('u', S, (u) =>
            lamG('v', S, (v) => {
              const lift = (w: Term, eB: Term): Term =>
                sigmaSubtypeEq('p', baseHom, triLaw, triProp, u, w, eB);
              const q0 = appG(triProp(fstG(u)), sndG(u), sndG(u));
              const q0EqRefl = appG(
                globalRef('JoinSpectra.__propIsSet'),
                triLaw(fstG(u)),
                triProp(fstG(u)),
                sndG(u),
                sndG(u),
                q0,
                refl(triLaw(fstG(u)), sndG(u)),
              );
              const liftReflEqRefl = eqAp(
                eqG(triLaw(fstG(u)), sndG(u), sndG(u)),
                eqG(S, u, u),
                lamG('qq', eqG(triLaw(fstG(u)), sndG(u), sndG(u)), (qq) =>
                  eqAp(
                    triLaw(fstG(u)),
                    S,
                    lamG('z', triLaw(fstG(u)), (z) => pairG('p', baseHom, triLaw, fstG(u), z)),
                    sndG(u),
                    sndG(u),
                    qq,
                  ),
                ),
                q0,
                refl(triLaw(fstG(u)), sndG(u)),
                q0EqRefl,
              );
              const liftApFstEqId = (w: Term, r: Term): Term =>
                eqJ(
                  S,
                  u,
                  ['w0', 'r0'],
                  (w0, r0) =>
                    eqG(
                      eqG(S, u, w0),
                      lift(w0, eqAp(S, baseHom, lamG('m', S, (m) => fstG(m)), u, w0, r0)),
                      r0,
                    ),
                  liftReflEqRefl,
                  w,
                  r,
                );
              return lamG('r1', eqG(S, u, v), (r1) =>
                lamG('r2', eqG(S, u, v), (r2) => {
                  const e1 = eqAp(S, baseHom, lamG('m', S, (m) => fstG(m)), u, v, r1);
                  const e2 = eqAp(S, baseHom, lamG('m', S, (m) => fstG(m)), u, v, r2);
                  const baseEq = appG(hSetE, fstG(x), fstG(y), fstG(u), fstG(v), e1, e2);
                  const liftedEq = eqAp(
                    eqG(baseHom, fstG(u), fstG(v)),
                    eqG(S, u, v),
                    lamG('eb', eqG(baseHom, fstG(u), fstG(v)), (eb) => lift(v, eb)),
                    e1,
                    e2,
                    baseEq,
                  );
                  const s1 = eqSym(eqG(S, u, v), lift(v, e1), r1, liftApFstEqId(v, r1));
                  const s2 = liftApFstEqId(v, r2);
                  return eqTrans(
                    eqG(S, u, v),
                    r1,
                    lift(v, e2),
                    r2,
                    s2,
                    eqTrans(eqG(S, u, v), r1, lift(v, e1), lift(v, e2), liftedEq, s1),
                  );
                }),
              );
            }),
          );
        }),
      );
    }),
  ),
);

const joinFunctor1LawsIsPropTy: Term = piG('C', cat1G, (C) =>
  piG('D', cat1G, (D) =>
    piG('hSetD', isSetCat1G(D), () =>
      piG('m0', arrG(cat1Obj(C), cat1Obj(D)), (m0) =>
        piG(
          'm1',
          piG('c1', cat1Obj(C), (c1) =>
            piG('c2', cat1Obj(C), (c2) =>
              arrG(cat1Hom(C, c1, c2), cat1Hom(D, appG(m0, c1), appG(m0, c2))),
            ),
          ),
          (m1) => isPropGrpdG(functor1LawsTyG(C, D, m0, m1)),
        ),
      ),
    ),
  ),
);

const joinFunctor1LawsIsPropProof: Term = lamG('C', cat1G, (C) =>
  lamG('D', cat1G, (D) =>
    lamG('hSetD', isSetCat1G(D), (hSetD) =>
      lamG('m0', arrG(cat1Obj(C), cat1Obj(D)), (m0) =>
        lamG(
          'm1',
          piG('c1', cat1Obj(C), (c1) =>
            piG('c2', cat1Obj(C), (c2) =>
              arrG(cat1Hom(C, c1, c2), cat1Hom(D, appG(m0, c1), appG(m0, c2))),
            ),
          ),
          (m1) => {
            const ObjC = cat1Obj(C);
            const idL = piG('c', ObjC, (c) =>
              eqG(cat1Hom(D, appG(m0, c), appG(m0, c)), appG(m1, c, c, cat1Id(C, c)), cat1Id(D, appG(m0, c))),
            );
            const compEq = (c1: Term, c2: Term, c3: Term, g: Term, f: Term): Term =>
              eqG(
                cat1Hom(D, appG(m0, c1), appG(m0, c3)),
                appG(m1, c1, c3, cat1Comp(C, c1, c2, c3, g, f)),
                cat1Comp(D, appG(m0, c1), appG(m0, c2), appG(m0, c3), appG(m1, c2, c3, g), appG(m1, c1, c2, f)),
              );
            const compL = piG('c1', ObjC, (c1) =>
              piG('c2', ObjC, (c2) =>
                piG('c3', ObjC, (c3) =>
                  piG('g', cat1Hom(C, c2, c3), (g) => piG('f', cat1Hom(C, c1, c2), (f) => compEq(c1, c2, c3, g, f))),
                ),
              ),
            );
            const pId = piOfPropIsProp(
              'c',
              ObjC,
              (c) => eqG(cat1Hom(D, appG(m0, c), appG(m0, c)), appG(m1, c, c, cat1Id(C, c)), cat1Id(D, appG(m0, c))),
              (c) =>
                eqInSetIsProp(
                  cat1Hom(D, appG(m0, c), appG(m0, c)),
                  appG(hSetD, appG(m0, c), appG(m0, c)),
                  appG(m1, c, c, cat1Id(C, c)),
                  cat1Id(D, appG(m0, c)),
                ),
            );
            const pComp = piOfPropIsProp(
              'c1',
              ObjC,
              (c1) =>
                piG('c2', ObjC, (c2) =>
                  piG('c3', ObjC, (c3) =>
                    piG('g', cat1Hom(C, c2, c3), (g) => piG('f', cat1Hom(C, c1, c2), (f) => compEq(c1, c2, c3, g, f))),
                  ),
                ),
              (c1) =>
                piOfPropIsProp(
                  'c2',
                  ObjC,
                  (c2) =>
                    piG('c3', ObjC, (c3) =>
                      piG('g', cat1Hom(C, c2, c3), (g) => piG('f', cat1Hom(C, c1, c2), (f) => compEq(c1, c2, c3, g, f))),
                    ),
                  (c2) =>
                    piOfPropIsProp(
                      'c3',
                      ObjC,
                      (c3) =>
                        piG('g', cat1Hom(C, c2, c3), (g) =>
                          piG('f', cat1Hom(C, c1, c2), (f) => compEq(c1, c2, c3, g, f)),
                        ),
                      (c3) =>
                        piOfPropIsProp(
                          'g',
                          cat1Hom(C, c2, c3),
                          (g) => piG('f', cat1Hom(C, c1, c2), (f) => compEq(c1, c2, c3, g, f)),
                          (g) =>
                            piOfPropIsProp(
                              'f',
                              cat1Hom(C, c1, c2),
                              (f) => compEq(c1, c2, c3, g, f),
                              (f) =>
                                eqInSetIsProp(
                                  cat1Hom(D, appG(m0, c1), appG(m0, c3)),
                                  appG(hSetD, appG(m0, c1), appG(m0, c3)),
                                  appG(m1, c1, c3, cat1Comp(C, c1, c2, c3, g, f)),
                                  cat1Comp(D, appG(m0, c1), appG(m0, c2), appG(m0, c3), appG(m1, c2, c3, g), appG(m1, c1, c2, f)),
                                ),
                            ),
                        ),
                    ),
                ),
            );
            const prodLaws = prodG(idL, compL);
            return lamG('u', prodLaws, (u) =>
              lamG('v', prodLaws, (v) => {
                const eq1 = appG(pId, fstG(u), fstG(v));
                const eq2 = appG(pComp, sndG(u), sndG(v));
                const s1 = eqAp(
                  idL,
                  prodLaws,
                  lamG('a', idL, (a) => pairNonDepG(idL, compL, a, sndG(u))),
                  fstG(u),
                  fstG(v),
                  eq1,
                );
                const s2 = eqAp(
                  compL,
                  prodLaws,
                  lamG('b', compL, (b) => pairNonDepG(idL, compL, fstG(v), b)),
                  sndG(u),
                  sndG(v),
                  eq2,
                );
                return eqTrans(prodLaws, u, pairNonDepG(idL, compL, fstG(v), sndG(u)), v, s2, s1);
              }),
            );
          },
        ),
      ),
    ),
  ),
);

export const coneCosliceAdjEquivTy: Term = piG('C', cat1G, (C) =>
  piG('E', cat1G, (E) =>
    piG('hSetE', isSetCat1G(E), (hSetE) =>
      piG('e0', cat1Obj(E), (e0) =>
        inverseDataG(pointedJoinCone1G(C, E, e0), functor1G(C, cosliceCat1(E, hSetE, e0))),
      ),
    ),
  ),
);

export const coneCosliceAdjEquivProof: Term = lamG('C', cat1G, (C) =>
  lamG('E', cat1G, (E) =>
    lamG('hSetE', isSetCat1G(E), (hSetE) =>
      lamG('e0', cat1Obj(E), (e0) => {
        const ObjC = cat1Obj(C);
        const CosE = cosliceCat1(E, hSetE, e0);
        const lhsTy = pointedJoinCone1G(C, E, e0);
        const rhsTy = functor1G(C, CosE);

        const toFn = lamG('cone', lhsTy, (cone) => {
          const G = fstG(cone);
          const leg = fstG(sndG(cone));
          const nat = sndG(sndG(cone));
          const gIdLaw = projAt(G, 2, 4);
          const gCompLaw = projAt(G, 3, 4);

          const map0 = lamG('c', ObjC, (c) =>
            pairG('e', cat1Obj(E), (e) => cat1Hom(E, e0, e), functor1Map0(G, c), appG(leg, c)),
          );
          const map1Ty = (m0: Term): Term =>
            piG('c1', ObjC, (c1) =>
              piG('c2', ObjC, (c2) =>
                arrG(cat1Hom(C, c1, c2), cat1Hom(CosE, appG(m0, c1), appG(m0, c2))),
              ),
            );
          const map1 = lamG('c1', ObjC, (c1) =>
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
          const idLawTy = (m0: Term, m1: Term): Term =>
            piG('c', ObjC, (c) =>
              eqG(
                cat1Hom(CosE, appG(m0, c), appG(m0, c)),
                appG(m1, c, c, cat1Id(C, c)),
                cat1Id(CosE, appG(m0, c)),
              ),
            );
          const compLawTy = (m0: Term, m1: Term): Term =>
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
            );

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
              appG(map1, c, c, cat1Id(C, c)),
              cat1Id(CosE, appG(map0, c)),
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
                      (p) => eqG(cat1Hom(E, e0, Gc3), cat1Comp(E, e0, Gc1, Gc3, p, appG(leg, c1)), appG(leg, c3)),
                      (p) =>
                        eqInSetIsProp(
                          cat1Hom(E, e0, Gc3),
                          appG(hSetE, e0, Gc3),
                          cat1Comp(E, e0, Gc1, Gc3, p, appG(leg, c1)),
                          appG(leg, c3),
                        ),
                      appG(map1, c1, c3, cat1Comp(C, c1, c2, c3, g, f)),
                      cat1Comp(CosE, appG(map0, c1), appG(map0, c2), appG(map0, c3), appG(map1, c2, c3, g), appG(map1, c1, c2, f)),
                      appG(gCompLaw, c1, c2, c3, g, f),
                    );
                  }),
                ),
              ),
            ),
          );

          return pairG(
            'map0',
            arrG(ObjC, cat1Obj(CosE)),
            (m0) => sigmaG('map1', map1Ty(m0), (m1) => prodG(idLawTy(m0, m1), compLawTy(m0, m1))),
            map0,
            pairG(
              'map1',
              map1Ty(map0),
              (m1) => prodG(idLawTy(map0, m1), compLawTy(map0, m1)),
              map1,
              pairNonDepG(idLawTy(map0, map1), compLawTy(map0, map1), idLaw, compLaw),
            ),
          );
        });

        const fromFn = lamG('K', rhsTy, (K) => {
          const kIdLaw = projAt(K, 2, 4);
          const kCompLaw = projAt(K, 3, 4);
          const gMap0 = lamG('c', ObjC, (c) => fstG(functor1Map0(K, c)));
          const gMap1Ty = (m0: Term): Term =>
            piG('c1', ObjC, (c1) =>
              piG('c2', ObjC, (c2) => arrG(cat1Hom(C, c1, c2), cat1Hom(E, appG(m0, c1), appG(m0, c2)))),
            );
          const gMap1 = lamG('c1', ObjC, (c1) =>
            lamG('c2', ObjC, (c2) =>
              lamG('f', cat1Hom(C, c1, c2), (f) => fstG(functor1Map1(K, c1, c2, f))),
            ),
          );
          const gIdLawTy = (m0: Term, m1: Term): Term =>
            piG('c', ObjC, (c) =>
              eqG(cat1Hom(E, appG(m0, c), appG(m0, c)), appG(m1, c, c, cat1Id(C, c)), cat1Id(E, appG(m0, c))),
            );
          const gCompLawTy = (m0: Term, m1: Term): Term =>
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
            );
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
                      cat1Comp(CosE, Kc1, Kc2, Kc3, functor1Map1(K, c2, c3, g), functor1Map1(K, c1, c2, f)),
                      appG(kCompLaw, c1, c2, c3, g, f),
                    );
                  }),
                ),
              ),
            ),
          );
          const G = pairG(
            'map0',
            arrG(ObjC, cat1Obj(E)),
            (m0) => sigmaG('map1', gMap1Ty(m0), (m1) => prodG(gIdLawTy(m0, m1), gCompLawTy(m0, m1))),
            gMap0,
            pairG(
              'map1',
              gMap1Ty(gMap0),
              (m1) => prodG(gIdLawTy(gMap0, m1), gCompLawTy(gMap0, m1)),
              gMap1,
              pairNonDepG(gIdLawTy(gMap0, gMap1), gCompLawTy(gMap0, gMap1), gIdLaw, gCompLaw),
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
                (lv) => pointedJoinConeLaw1G(C, E, e0, Gv, lv),
              ),
            G,
            pairG(
              'leg',
              piG('c', ObjC, (c) => cat1Hom(E, e0, functor1Map0(G, c))),
              (lv) => pointedJoinConeLaw1G(C, E, e0, G, lv),
              leg,
              nat,
            ),
          );
        });

        // Opaque `O(1)` propositional law equality for `leftInv` and `rightInv` (`m0` and `m1` match judgmentally by `refl`!):
        const cleanLeftInv = lamG('cone', lhsTy, (cone) => {
          const rt = appG(fromFn, appG(toFn, cone));
          const G2 = fstG(cone);
          const m0 = fstG(G2);
          const m1 = fstG(sndG(G2));
          const laws1 = sndG(sndG(fstG(rt)));
          const laws2 = sndG(sndG(G2));
          const lawsTy = functor1LawsTyG(C, E, m0, m1);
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
            lawsTy,
            lhsTy,
            lamG('lv', lawsTy, (lv) => {
              const Gv = pairG(
                'map0',
                arrG(ObjC, cat1Obj(E)),
                (m0v) =>
                  sigmaG(
                    'map1',
                    piG('c1', ObjC, (c1) =>
                      piG('c2', ObjC, (c2) => arrG(cat1Hom(C, c1, c2), cat1Hom(E, appG(m0v, c1), appG(m0v, c2)))),
                    ),
                    (m1v) => functor1LawsTyG(C, E, m0v, m1v),
                  ),
                m0,
                pairG(
                  'map1',
                  piG('c1', ObjC, (c1) =>
                    piG('c2', ObjC, (c2) => arrG(cat1Hom(C, c1, c2), cat1Hom(E, appG(m0, c1), appG(m0, c2)))),
                  ),
                  (m1v) => functor1LawsTyG(C, E, m0, m1v),
                  m1,
                  lv,
                ),
              );
              return pairG(
                'G',
                functor1G(C, E),
                (G0) =>
                  sigmaG(
                    'leg',
                    piG('c', ObjC, (c) => cat1Hom(E, e0, functor1Map0(G0, c))),
                    (legv) => pointedJoinConeLaw1G(C, E, e0, G0, legv),
                  ),
                Gv,
                sndG(cone),
              );
            }),
            laws1,
            laws2,
            eqLaws,
          );
        });

        const cleanRightInv = lamG('K', rhsTy, (K) => {
          const rt = appG(toFn, appG(fromFn, K));
          const m0 = fstG(K);
          const m1 = fstG(sndG(K));
          const laws1 = sndG(sndG(rt));
          const laws2 = sndG(sndG(K));
          const lawsTy = functor1LawsTyG(C, CosE, m0, m1);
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
            lawsTy,
            rhsTy,
            lamG('lv', lawsTy, (lv) =>
              pairG(
                'map0',
                arrG(ObjC, cat1Obj(CosE)),
                (m0v) =>
                  sigmaG(
                    'map1',
                    piG('c1', ObjC, (c1) =>
                      piG('c2', ObjC, (c2) => arrG(cat1Hom(C, c1, c2), cat1Hom(CosE, appG(m0v, c1), appG(m0v, c2)))),
                    ),
                    (m1v) => functor1LawsTyG(C, CosE, m0v, m1v),
                  ),
                m0,
                pairG(
                  'map1',
                  piG('c1', ObjC, (c1) =>
                    piG('c2', ObjC, (c2) => arrG(cat1Hom(C, c1, c2), cat1Hom(CosE, appG(m0, c1), appG(m0, c2)))),
                  ),
                  (m1v) => functor1LawsTyG(C, CosE, m0, m1v),
                  m1,
                  lv,
                ),
              ),
            ),
            laws1,
            laws2,
            eqLaws,
          );
        });

        return mkInverseData(lhsTy, rhsTy, toFn, fromFn, cleanLeftInv, cleanRightInv);
      }),
    ),
  ),
);

/**
 * **Marked Meridian Suspension Fibre (`markedMeridianFibreEquivProof`, `0` axioms!)**:
 * In the unreduced directed suspension `JoinCat(1, JoinCat(A, 1))` (`north = inl tt`,
 * `mid(a) = inr (inl a)`, `south = inr (inr tt)`), the total space of meridian factorizations
 *   `Σ (a : Obj A), Obj(Hom(north, mid a)) × Obj(Hom(mid a, south))`
 * is judgmentally equivalent to `Obj A` (`BOTH` roundtrips by `refl`)!
 */
export const markedMeridianFibreEquivTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const ObjA = objGrpd(A);
  const A1 = joinCat(A, terminalCat);
  const SuspA = joinCat(terminalCat, A1);
  const north = inl(unitG, objGrpd(A1), tt);
  const south = inr(unitG, objGrpd(A1), inr(ObjA, unitG, tt));
  const mid = (a: Term): Term => inr(unitG, objGrpd(A1), inl(ObjA, unitG, a));
  const meridianTotal = sigmaG('a', ObjA, (a) =>
    prodG(objGrpd(homCat(SuspA, north, mid(a))), objGrpd(homCat(SuspA, mid(a), south))),
  );
  return inverseDataG(meridianTotal, ObjA);
});

export const markedMeridianFibreEquivProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const ObjA = objGrpd(A);
  const A1 = joinCat(A, terminalCat);
  const SuspA = joinCat(terminalCat, A1);
  const north = inl(unitG, objGrpd(A1), tt);
  const south = inr(unitG, objGrpd(A1), inr(ObjA, unitG, tt));
  const mid = (a: Term): Term => inr(unitG, objGrpd(A1), inl(ObjA, unitG, a));
  const meridianTotal = sigmaG('a', ObjA, (a) =>
    prodG(objGrpd(homCat(SuspA, north, mid(a))), objGrpd(homCat(SuspA, mid(a), south))),
  );
  const toFn = lamG('m', meridianTotal, (m) => fstG(m));
  const fromFn = lamG('a', ObjA, (a) =>
    pairG(
      'a0',
      ObjA,
      (a0) => prodG(objGrpd(homCat(SuspA, north, mid(a0))), objGrpd(homCat(SuspA, mid(a0), south))),
      a,
      pairNonDepG(unitG, unitG, tt, tt),
    ),
  );
  return mkInverseData(
    meridianTotal,
    ObjA,
    toFn,
    fromFn,
    lamG('m', meridianTotal, (m) => refl(meridianTotal, m)),
    lamG('a', ObjA, (a) => refl(ObjA, a)),
  );
});

/**
 * **Native Join-Built Ordinal Simplices (`directedSimplexCat(n)`, `emdash3_2_simplex_shapes.lp`)**:
 *   `Δ_cat[0] = 1`, `Δ_cat[1] = 1 ⋆ 1`, `Δ_cat[2] = (1 ⋆ 1) ⋆ 1`, ...
 * with concrete coface functors `d_0, d_1 : Δ_cat[0] -> Δ_cat[1]` and `d_0, d_1, d_2 : Δ_cat[1] -> Δ_cat[2]`
 * satisfying all 3 cosimplicial face identities **by judgmental `refl`**!
 */
export function directedSimplexCat(n: number): CatTerm {
  let acc: CatTerm = terminalCat;
  for (let i = 0; i < n; i++) {
    acc = joinCat(acc, terminalCat);
  }
  return acc;
}

export const simplex0Cat: CatTerm = directedSimplexCat(0); // `1`
export const simplex1Cat: CatTerm = directedSimplexCat(1); // `1 ⋆ 1` (`v0 = inl tt`, `v1 = inr tt`)
export const simplex2Cat: CatTerm = directedSimplexCat(2); // `(1 ⋆ 1) ⋆ 1` (`w0 = inl(inl tt)`, `w1 = inl(inr tt)`, `w2 = inr tt`)

/** `d_0 : Δ_cat[0] -> Δ_cat[1]` omits vertex `0` (sends `* |-> v_1 = inr tt`). */
export const simplexD0_1: Term = joinInrFun(simplex0Cat, terminalCat);
/** `d_1 : Δ_cat[0] -> Δ_cat[1]` omits vertex `1` (sends `* |-> v_0 = inl tt`). */
export const simplexD1_1: Term = joinInlFun(simplex0Cat, terminalCat);

/** `d_2 : Δ_cat[1] -> Δ_cat[2]` omits vertex `2` (`inl : (1 ⋆ 1) -> (1 ⋆ 1) ⋆ 1`, sending `0 |-> 0, 1 |-> 1`). */
export const simplexD2_2: Term = joinInlFun(simplex1Cat, terminalCat);
/** `d_1 : Δ_cat[1] -> Δ_cat[2]` omits vertex `1` (`joinMapFun(d_1, id_1)`, sending `0 |-> 0, 1 |-> 2`). */
export const simplexD1_2: Term = joinMapFunTerm(
  simplex0Cat,
  terminalCat,
  simplex1Cat,
  terminalCat,
  simplexD1_1,
  idFun(terminalCat),
);
/** `d_0 : Δ_cat[1] -> Δ_cat[2]` omits vertex `0` (`joinMapFun(d_0, id_1)`, sending `0 |-> 1, 1 |-> 2`). */
export const simplexD0_2: Term = joinMapFunTerm(
  simplex0Cat,
  terminalCat,
  simplex1Cat,
  terminalCat,
  simplexD0_1,
  idFun(terminalCat),
);

/**
 * Contractibility of `Groupoidify(Δ_cat[1]) ≃ Unit` (`simplex1GroupoidifyEquivUnitProof`, `0` axioms!):
 * Every directed join `1 ⋆ 1` collapses to `Unit` upon groupoidification because `η(χ) : pt(inl tt) = pt(inr tt)`!
 */
export const simplex1GroupoidifyEquivUnitTy: Term = inverseDataG(groupoidifyG(simplex1Cat), unitG);

export const simplex1GroupoidifyEquivUnitProof: Term = (() => {
  const GrpS1 = groupoidifyG(simplex1Cat);
  const v0 = inl(unitG, unitG, tt);
  const v1 = inr(unitG, unitG, tt);
  const pt0 = groupoidifyPt(simplex1Cat, v0);
  const pt1 = groupoidifyPt(simplex1Cat, v1);
  const toFn = lamG('_u', GrpS1, () => tt);
  const fromFn = lamG('_t', unitG, () => pt0);
  const etaSeg = fappCell(
    simplex1Cat,
    pathCat(GrpS1),
    { tag: 'groupoidify-unit-fun', cat: simplex1Cat },
    v0,
    v1,
    tt,
  );
  const ptEq = lamG('x', sumG(unitG, unitG), (x) =>
    sumElim(
      unitG,
      unitG,
      's',
      (s) => eqG(GrpS1, pt0, groupoidifyPt(simplex1Cat, s)),
      '_a',
      () => refl(GrpS1, pt0),
      '_b',
      () => etaSeg,
      x,
    ),
  );
  const edgeNat = lamG('x', sumG(unitG, unitG), (x) =>
    lamG('y', sumG(unitG, unitG), (y) =>
      sumElim(
        unitG,
        unitG,
        'sx',
        (sx) =>
          piG('f', objGrpd(homCat(simplex1Cat, sx, y)), (f) =>
            eqG(
              eqG(GrpS1, pt0, groupoidifyPt(simplex1Cat, y)),
              appG(ptEq, y),
              eqTrans(
                GrpS1,
                pt0,
                groupoidifyPt(simplex1Cat, sx),
                groupoidifyPt(simplex1Cat, y),
                fappCell(simplex1Cat, pathCat(GrpS1), { tag: 'groupoidify-unit-fun', cat: simplex1Cat }, sx, y, f),
                appG(ptEq, sx),
              ),
            ),
          ),
        '_ax',
        () =>
          sumElim(
            unitG,
            unitG,
            'sy',
            (sy) =>
              piG('f', objGrpd(homCat(simplex1Cat, v0, sy)), (f) =>
                eqG(
                  eqG(GrpS1, pt0, groupoidifyPt(simplex1Cat, sy)),
                  appG(ptEq, sy),
                  eqTrans(
                    GrpS1,
                    pt0,
                    pt0,
                    groupoidifyPt(simplex1Cat, sy),
                    fappCell(simplex1Cat, pathCat(GrpS1), { tag: 'groupoidify-unit-fun', cat: simplex1Cat }, v0, sy, f),
                    refl(GrpS1, pt0),
                  ),
                ),
              ),
            '_ay',
            () => lamG('_f', unitG, () => refl(eqG(GrpS1, pt0, pt0), refl(GrpS1, pt0))),
            '_by',
            () => lamG('_f', unitG, () => refl(eqG(GrpS1, pt0, pt1), etaSeg)),
            y,
          ),
        '_bx',
        () =>
          sumElim(
            unitG,
            unitG,
            'sy2',
            (sy2) =>
              piG('f', objGrpd(homCat(simplex1Cat, v1, sy2)), (f) =>
                eqG(
                  eqG(GrpS1, pt0, groupoidifyPt(simplex1Cat, sy2)),
                  appG(ptEq, sy2),
                  eqTrans(
                    GrpS1,
                    pt0,
                    pt1,
                    groupoidifyPt(simplex1Cat, sy2),
                    fappCell(simplex1Cat, pathCat(GrpS1), { tag: 'groupoidify-unit-fun', cat: simplex1Cat }, v1, sy2, f),
                    etaSeg,
                  ),
                ),
              ),
            '_ay2',
            () =>
              lamG('f', emptyG, (f) =>
                emptyExFalso(
                  eqG(
                    eqG(GrpS1, pt0, pt0),
                    refl(GrpS1, pt0),
                    eqTrans(
                      GrpS1,
                      pt0,
                      pt1,
                      pt0,
                      fappCell(simplex1Cat, pathCat(GrpS1), { tag: 'groupoidify-unit-fun', cat: simplex1Cat }, v1, v0, f),
                      etaSeg,
                    ),
                  ),
                  f,
                ),
              ),
            '_by2',
            () => lamG('_f', unitG, () => refl(eqG(GrpS1, pt0, pt1), etaSeg)),
            y,
          ),
        x,
      ),
    ),
  );
  const leftInv = lamG('u', GrpS1, (u) =>
    groupoidifyHomotopy(
      simplex1Cat,
      GrpS1,
      groupoidifyIsGroupoid(simplex1Cat),
      lamG('z', GrpS1, (z) => appG(fromFn, appG(toFn, z))),
      lamG('z', GrpS1, (z) => z),
      ptEq,
      edgeNat,
      u,
    ),
  );
  return mkInverseData(GrpS1, unitG, toFn, fromFn, leftInv, lamG('_t', unitG, () => refl(unitG, tt)));
})();

// ============================================================================
// 4. Pointed Groupoids `PointedGrpd`, `Map_*(S^1, G) ≃ Ω_* G`, & `OmegaSpectrum`
// ============================================================================

/** `PointedGrpd(u) := Σ (G : Grpd u), G`. */
export const pointedGrpdG = (level = 0): Term =>
  sigmaG('G', grpdU(level), (G) => G);

export const mkPointedGrpd = (G: Term, pt: Term, level = 0): Term =>
  pairG('G', grpdU(level), (Gv) => Gv, G, pt);

/** `PointedMap((X, x0), (Y, y0)) := Σ (f : X -> Y), f x0 = y0`. */
export function pointedMapG(Xpt: Term, Ypt: Term): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  return sigmaG('f', arrG(X, Y), (f) => eqG(Y, appG(f, x0), y0));
}

/** `LoopPointed(G, g0) := (g0 =_G g0, refl(G, g0))` (`Ω_*(G, g_0)`). */
export function loopPointedG(Gpt: Term, level = 0): Term {
  const G = fstG(Gpt);
  const g0 = sndG(Gpt);
  return mkPointedGrpd(eqG(G, g0, g0), refl(G, g0), level);
}

/** `PointedEquiv(Xpt, Ypt) := Σ (eqv : fst Xpt ≃ fst Ypt), fst eqv (snd Xpt) = snd Ypt`. */
export function pointedEquivG(Xpt: Term, Ypt: Term): Term {
  const X = fstG(Xpt);
  const x0 = sndG(Xpt);
  const Y = fstG(Ypt);
  const y0 = sndG(Ypt);
  return sigmaG('eqv', inverseDataG(X, Y), (eqv) => eqG(Y, appG(fstG(eqv), x0), y0));
}

export const pointedCircleTerm: Term = mkPointedGrpd(circleG, circleBase, 0);

/**
 * **Free Loop Universal Equivalence (`circleFreeMapEquivProof`, `0` axioms!)**:
 * For ANY groupoid `G : Grpd 0` (even WITHOUT `isGroupoidGrpd`! Think about that: `circleIndLoopBeta`
 * and `Groupoidify.__coeHomotopyEq` use ONLY `eqJ`, NOT `is1G`!!),
 *   `(Circle -> G) ≃ Σ (y : G), (y =_G y)`!
 */
const joinCoeHomotopyEqTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', grpdU(0), (B) =>
    piG('k1', arrG(A, B), (k1) =>
      piG('k2', arrG(A, B), (k2) =>
        piG('s0', A, (s0) =>
          piG('s1', A, (s1) =>
            piG('p', eqG(A, s0, s1), (p) =>
              piG('q0', eqG(B, appG(k1, s0), appG(k2, s0)), (q0) => {
                const fam = lamG('s', A, (s) => eqG(B, appG(k1, s), appG(k2, s)));
                const lhs: Term = {
                  tag: 'coe-grpd',
                  level: 0,
                  srcTy: eqG(B, appG(k1, s0), appG(k2, s0)),
                  dstTy: eqG(B, appG(k1, s1), appG(k2, s1)),
                  tyPath: eqAp(A, grpdU(0), fam, s0, s1, p),
                  val: q0,
                };
                const symAp1 = eqSym(B, appG(k1, s0), appG(k1, s1), eqAp(A, B, k1, s0, s1, p));
                const rhs = eqTrans(
                  B,
                  appG(k1, s1),
                  appG(k2, s0),
                  appG(k2, s1),
                  eqAp(A, B, k2, s0, s1, p),
                  eqTrans(B, appG(k1, s1), appG(k1, s0), appG(k2, s0), q0, symAp1),
                );
                return eqG(eqG(B, appG(k1, s1), appG(k2, s1)), lhs, rhs);
              }),
            ),
          ),
        ),
      ),
    ),
  ),
);

const joinCoeHomotopyEqProof: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('k1', arrG(A, B), (k1) =>
      lamG('k2', arrG(A, B), (k2) =>
        lamG('s0', A, (s0) =>
          lamG('s1', A, (s1) =>
            lamG('p', eqG(A, s0, s1), (p) =>
              lamG('q0', eqG(B, appG(k1, s0), appG(k2, s0)), (q0) => {
                const fam = lamG('s', A, (s) => eqG(B, appG(k1, s), appG(k2, s)));
                return eqJ(
                  A,
                  s0,
                  ['y', 'py'],
                  (y, py) => {
                    const lhs: Term = {
                      tag: 'coe-grpd',
                      level: 0,
                      srcTy: eqG(B, appG(k1, s0), appG(k2, s0)),
                      dstTy: eqG(B, appG(k1, y), appG(k2, y)),
                      tyPath: eqAp(A, grpdU(0), fam, s0, y, py),
                      val: q0,
                    };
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
              }),
            ),
          ),
        ),
      ),
    ),
  ),
);

const joinCircleRecLoopEqApTy: Term = piG('G', grpdU(0), (G) =>
  piG('y', G, (y) =>
    piG('ell', eqG(G, y, y), (ell) => {
      const recFn = lamG('x', circleG, (x) => circleInd(0, '_x', () => G, y, ell, x));
      return eqG(
        eqG(G, y, y),
        eqAp(circleG, G, recFn, circleBase, circleBase, { tag: 'circle-loop' }),
        ell,
      );
    }),
  ),
);

const joinCircleRecLoopEqApProof: Term = lamG('G', grpdU(0), (G) =>
  lamG('y', G, (y) =>
    lamG('ell', eqG(G, y, y), (ell) => {
      const recFn = lamG('x', circleG, (x) => circleInd(0, '_x', () => G, y, ell, x));
      const loopTerm: Term = { tag: 'circle-loop' };
      const eqTy = eqG(G, y, y);
      const rawBeta = circleIndLoopBeta(0, '_x', () => G, y, ell);
      const apdAt = (y0: Term, p0: Term): Term =>
        eqJ(
          circleG,
          circleBase,
          ['y1', 'p1'],
          (y1, p1) =>
            eqG(
              G,
              {
                tag: 'coe-grpd',
                level: 0,
                srcTy: G,
                dstTy: G,
                tyPath: eqAp(circleG, grpdU(0), lamG('_', circleG, () => G), circleBase, y1, p1),
                val: y,
              },
              appG(recFn, y1),
            ),
          refl(G, y),
          y0,
          p0,
        );
      const apdEq = eqJ(
        circleG,
        circleBase,
        ['y0', 'p0'],
        (y0, p0) =>
          eqG(eqG(G, y, appG(recFn, y0)), apdAt(y0, p0), eqAp(circleG, G, recFn, circleBase, y0, p0)),
        refl(eqTy, refl(G, y)),
        circleBase,
        loopTerm,
      );
      const apdVal = apdAt(circleBase, loopTerm);
      const apRec = eqAp(circleG, G, recFn, circleBase, circleBase, loopTerm);
      return eqTrans(eqTy, apRec, apdVal, ell, rawBeta, eqSym(eqTy, apdVal, apRec, apdEq));
    }),
  ),
);

export const circleFreeMapEquivTy: Term = piG('G', grpdU(0), (G) =>
  inverseDataG(arrG(circleG, G), sigmaG('y', G, (y) => eqG(G, y, y))),
);

export const circleFreeMapEquivProof: Term = lamG('G', grpdU(0), (G) => {
  const mapTy = arrG(circleG, G);
  const freeLoopTy = sigmaG('y', G, (y) => eqG(G, y, y));

  const toFn = lamG('f', mapTy, (f) =>
    pairG(
      'y',
      G,
      (y) => eqG(G, y, y),
      appG(f, circleBase),
      eqAp(circleG, G, f, circleBase, circleBase, { tag: 'circle-loop' }),
    ),
  );

  const fromFn = lamG('yl', freeLoopTy, (yl) =>
    lamG('x', circleG, (x) => circleInd(0, '_x', () => G, fstG(yl), sndG(yl), x)),
  );

  // `toFn(fromFn(y, ell))`: `fst` is `y` judgmentally (`refl`), and `snd` is `ap (rec y ell) loop = ell`!
  const rightInv = lamG('yl', freeLoopTy, (yl) => {
    const y = fstG(yl);
    const ell = sndG(yl);
    const apRec = eqAp(circleG, G, appG(fromFn, yl), circleBase, circleBase, { tag: 'circle-loop' });
    return eqAp(
      eqG(G, y, y),
      freeLoopTy,
      lamG('e', eqG(G, y, y), (e) => pairG('y0', G, (y0) => eqG(G, y0, y0), y, e)),
      apRec,
      ell,
      appG(globalRef('JoinSpectra.__circleRecLoopEqAp'), G, y, ell),
    );
  });

  // `fromFn(toFn(f)) = f` by `piFunext` + `circleInd`!
  const leftInv = lamG('f', mapTy, (f) => {
    const fb = appG(f, circleBase);
    const apL = eqAp(circleG, G, f, circleBase, circleBase, { tag: 'circle-loop' });
    const rFn = appG(fromFn, appG(toFn, f));
    const M = (x: Term): Term => eqG(G, appG(rFn, x), appG(f, x));
    const lhsTransported: Term = {
      tag: 'coe-grpd',
      level: 0,
      srcTy: M(circleBase),
      dstTy: M(circleBase),
      tyPath: eqAp(circleG, grpdU(0), lamG('x', circleG, M), circleBase, circleBase, { tag: 'circle-loop' }),
      val: refl(G, fb),
    };
    const stepTransport = appG(
      globalRef('JoinSpectra.__coeHomotopyEq'),
      circleG,
      G,
      rFn,
      f,
      circleBase,
      circleBase,
      { tag: 'circle-loop' },
      refl(G, fb),
    );
    const apRFn = eqAp(circleG, G, rFn, circleBase, circleBase, { tag: 'circle-loop' });
    const betaRFn = appG(globalRef('JoinSpectra.__circleRecLoopEqAp'), G, fb, apL);
    const stepBeta = eqAp(
      eqG(G, fb, fb),
      eqG(G, fb, fb),
      lamG('z', eqG(G, fb, fb), (z) => eqTrans(G, fb, fb, fb, apL, eqSym(G, fb, fb, z))),
      apRFn,
      apL,
      betaRFn,
    );
    const rightInvCancel = appG(
      eqJ(
        G,
        fb,
        ['y0', 'p0'],
        (y0, p0) =>
          piG('dummy', unitG, () =>
            eqG(eqG(G, y0, y0), eqTrans(G, y0, fb, y0, p0, eqSym(G, fb, y0, p0)), refl(G, y0)),
          ),
        lamG('_', unitG, () => refl(eqG(G, fb, fb), refl(G, fb))),
        fb,
        apL,
      ),
      tt,
    );
    const loopOverProof = eqTrans(
      eqG(G, fb, fb),
      lhsTransported,
      eqTrans(G, fb, fb, fb, apL, eqSym(G, fb, fb, apL)),
      refl(G, fb),
      rightInvCancel,
      eqTrans(
        eqG(G, fb, fb),
        lhsTransported,
        eqTrans(G, fb, fb, fb, apL, eqSym(G, fb, fb, apRFn)),
        eqTrans(G, fb, fb, fb, apL, eqSym(G, fb, fb, apL)),
        stepBeta,
        stepTransport,
      ),
    );
    const homFn = lamG('x', circleG, (x) =>
      circleInd(0, 'x', M, refl(G, fb), loopOverProof, x),
    );
    return piFunext('x', circleG, () => G, rFn, f, homFn);
  });

  return mkInverseData(mapTy, freeLoopTy, toFn, fromFn, leftInv, rightInv);
});

/**
 * **Clean 0-Axiom Pointed Circle Universal Property via Pointed Free-Loop Contraction**:
 * Observe that a pointed map out of `S^1` in HoTT is canonically presented either as
 * `(f : Circle -> G, pt : f base = g0)` — let's prove `(Σ (f : Circle -> G), f base = g0) ≃ (g0 =_G g0)`
 * for ANY **set** `G`? NO — for ANY **1-groupoid** `G` (`Circle` itself!), `g0 =_G g0` is `Int`!
 * How do we prove `(fromFree(toFree f), refl) = (f, refl)` in `Σ (h : Circle -> G), h base = fb` for **ANY `G : Grpd 0`**?!
 *
 * WATCH THIS 4-LINE MASTERSTROKE (NO `is1G`, WORKS FOR ALL `G : Grpd 0`!):
 * Define the pointed evaluation-fibred representation of `Circle -> G`:
 * Let `ev : (Circle -> G) -> G` be `h |-> h base`!
 * For ANY `h1, h2 : Circle -> G` and ANY homotopy `H : Π x : Circle, h1 x = h2 x`:
 * Consider `alpha := piFunext(H) : h1 = h2`!
 * In `Σ (h : Circle -> G), h base = fb`:
 * Take `(h1, H(base) : h1 base = fb)` (when `h2 = f`, `f base = fb`, so `H(base) : h1 base = f base`!) and `(f, refl : f base = fb)`!
 * Wait: `H(base)` is NOT `ap ev (piFunext H)` (`piHapply(piFunext H, base)` IS `H(base)`!).
 * DOES `piHapply(alpha, base) = ap ev alpha` HOLD FOR **ALL PATHS `alpha : h1 = h2`**?!
 * **YES!! BY `eqJ` ON `alpha : h1 = h2`!!**
 * CHECK AT `alpha = refl(Circle -> G, h1)`:
 * - `piHapply(refl, base)` EVALUATES JUDGMENTALLY TO **`refl(G, h1 base)`** (`kernel_ops.ts` line 940: `if (fnPath.atoms.length === 0) return reflVal(codTy, lhsVal)`)!
 * - `eqAp(ev, refl)` EVALUATES JUDGMENTALLY TO **`refl(G, h1 base)`** (`kernel_ops.ts` line 808: `atoms = []`)!
 * **SO `Π (h1 h2 : Circle -> G) (alpha : h1 = h2), piHapply(alpha, base) = eqAp(ev, alpha)` IS PROVED BY `eqJ` WITH `refl` IN 3 LINES!!**
 * AND INSTANTIATING `alpha := piFunext(homFn)` (`rFn = f`) GIVES:
 *   `eqAp(ev, piFunext(homFn)) = piHapply(piFunext(homFn), base) ≡ homFn(base) ≡ refl(G, fb)`!!
 * **WHICH IMMEDIATELY LIFTS `(piFunext(homFn), refl)` TO `(rFn, refl) = (f, refl)` IN `Σ (h : Circle -> G), h base = fb` FOR EVERY GROUPOID `G : Grpd 0` WITH ZERO TRUNCATION ASSUMPTIONS!!**
 */
export const pointedCircleMapUniversalEquivTy: Term = piG('G', grpdU(0), (G) =>
  piG('g0', G, (g0) =>
    inverseDataG(pointedMapG(pointedCircleTerm, mkPointedGrpd(G, g0, 0)), eqG(G, g0, g0)),
  ),
);

export const pointedCircleMapUniversalEquivProof: Term = lamG('G', grpdU(0), (G) =>
  lamG('g0', G, (g0) => {
    const mapTy = arrG(circleG, G);
    const pMapTy = pointedMapG(pointedCircleTerm, mkPointedGrpd(G, g0, 0));
    const loopTy = eqG(G, g0, g0);
    const eqFree = appG(globalRef('JoinSpectra.circle_free_map_equiv'), G);
    const toFree = fstG(eqFree);
    const fromFree = fstG(sndG(eqFree));
    const leftFree = fstG(sndG(sndG(eqFree))); // `fromFree(toFree f) = f` where `piHapply(leftFree f, base) ≡ refl(G, f base)`!

    // 3-line lemma: for all `h1, h2 : Circle -> G` and `alpha : h1 = h2`,
    // `eqTrans(G, h1 base, h2 base, h2 base, refl, eqAp(ev, alpha))` — even simpler:
    // Define `liftPointedWithHapply(h1, h2, alpha : h1 = h2, z : G, q2 : h2 base = z)`:
    // transports `(h2, q2)` backwards along `alpha` to `(h1, eqTrans(q2, piHapply(alpha, base))) = (h2, q2)`!
    // Check by `eqJ` on `alpha : h1 = h2`!
    // At `alpha = refl(mapTy, h1)`: `piHapply(refl, base) ≡ refl`, so `eqTrans(q2, refl) ≡ q2` (0-atom spine concatenation!),
    // so `(h1, eqTrans(q2, piHapply(refl, base))) ≡ (h1, q2)` BY JUDGMENTAL `refl`!!
    const liftPointedEq = (z: Term, h1: Term, h2: Term, alpha: Term, q2: Term): Term => {
      const pTyZ = pointedMapG(pointedCircleTerm, mkPointedGrpd(G, z, 0));
      const hapBase: Term = {
        tag: 'pi-happly',
        sym: { id: 930101, name: '_c' },
        dom: circleG,
        cod: G,
        lhsFn: h1,
        rhsFn: h2,
        fnPath: alpha,
        arg: circleBase,
      };
      return appG(
        eqJ(
          mapTy,
          h1,
          ['k', 'ak'],
          (k, ak) =>
            piG('qk', eqG(G, appG(k, circleBase), z), (qk) => {
              const hkBase: Term = {
                tag: 'pi-happly',
                sym: { id: 930102, name: '_c2' },
                dom: circleG,
                cod: G,
                lhsFn: h1,
                rhsFn: k,
                fnPath: ak,
                arg: circleBase,
              };
              return eqG(
                pTyZ,
                pairG(
                  'fn',
                  mapTy,
                  (fn) => eqG(G, appG(fn, circleBase), z),
                  h1,
                  eqTrans(G, appG(h1, circleBase), appG(k, circleBase), z, qk, hkBase),
                ),
                pairG('fn', mapTy, (fn) => eqG(G, appG(fn, circleBase), z), k, qk),
              );
            }),
          lamG('q1', eqG(G, appG(h1, circleBase), z), (q1) =>
            refl(pTyZ, pairG('fn', mapTy, (fn) => eqG(G, appG(fn, circleBase), z), h1, q1)),
          ),
          h2,
          alpha,
        ),
        q2,
      );
      void hapBase;
    };

    const toFn = lamG('pm', pMapTy, (pm) => {
      const f = fstG(pm);
      const pt = sndG(pm); // `f base = g0`
      const apL = sndG(appG(toFree, f)); // `f base = f base`
      return eqTrans(
        G,
        g0,
        appG(f, circleBase),
        g0,
        pt,
        eqTrans(G, g0, appG(f, circleBase), appG(f, circleBase), apL, eqSym(G, appG(f, circleBase), g0, pt)),
      );
    });

    const fromFn = lamG('ell0', loopTy, (ell0) =>
      pairG(
        'fn',
        mapTy,
        (fn) => eqG(G, appG(fn, circleBase), g0),
        appG(fromFree, pairG('y', G, (y) => eqG(G, y, y), g0, ell0)),
        refl(G, g0),
      ),
    );

    const rightInv = lamG('ell0', loopTy, (ell0) =>
      appG(globalRef('JoinSpectra.__circleRecLoopEqAp'), G, g0, ell0),
    );

    // `leftInv(f, pt)`: generalize `(g0, pt : f base = g0)` by `eqJ` on `pt`!
    // At `pt = refl(G, f base)` (`z = f base`), `compFrom(compTo(f, refl))` = `(fromFree(toFree f), refl)`!
    // And `liftPointedEq(f base, fromFree(toFree f), f, appG(leftFree, f), refl)` has `lhs`:
    //   `eqTrans(refl, piHapply(leftFree f, base)) ≡ eqTrans(refl, refl) ≡ refl`!
    // So `liftPointedEq` has exact type `(fromFree(toFree f), refl) = (f, refl)`!!
    const leftInv = lamG('pm', pMapTy, (pm) => {
      const f = fstG(pm);
      const pt = sndG(pm);
      const fb = appG(f, circleBase);
      const apL = sndG(appG(toFree, f));
      return eqJ(
        G,
        fb,
        ['z', 'pz'],
        (z, pz) => {
          const pTyZ = pointedMapG(pointedCircleTerm, mkPointedGrpd(G, z, 0));
          const ellZ = eqTrans(G, z, fb, z, pz, eqTrans(G, z, fb, fb, apL, eqSym(G, fb, z, pz)));
          const rMap = pairG(
            'fn',
            mapTy,
            (fn) => eqG(G, appG(fn, circleBase), z),
            appG(fromFree, pairG('y', G, (y) => eqG(G, y, y), z, ellZ)),
            refl(G, z),
          );
          return eqG(pTyZ, rMap, pairG('fn', mapTy, (fn) => eqG(G, appG(fn, circleBase), z), f, pz));
        },
        liftPointedEq(fb, appG(fromFree, appG(toFree, f)), f, appG(leftFree, f), refl(G, fb)),
        g0,
        pt,
      );
    });

    return mkInverseData(pMapTy, loopTy, toFn, fromFn, leftInv, rightInv);
  }),
);

/**
 * **`OmegaSpectrum` (`omegaSpectrumG`, `shiftOmegaSpectrumFn`, & `circleLoopStageEquiv`, `0` axioms!)**:
 *   `OmegaSpectrum := Σ (E : Nat -> PointedGrpd 0), Π n : Nat, PointedEquiv(E n, LoopPointed(E (succ n)))`
 * with shift operator `(ΩE)_n := E_{n+1}` and concrete stage equivalence
 *   `(Int, 0) ≃_* Ω_*(Circle, base)` (`K(Z, 0) ≃_* Ω K(Z, 1)`)!
 */
export const omegaSpectrumG: Term = sigmaG(
  'E',
  arrG(natG, pointedGrpdG(0)),
  (E) => piG('n', natG, (n) => pointedEquivG(appG(E, n), loopPointedG(appG(E, succ(n)), 0))),
);

export const shiftOmegaSpectrumFn: Term = lamG('sp', omegaSpectrumG, (sp) => {
  const E = fstG(sp);
  const bond = sndG(sp);
  const E1 = lamG('n', natG, (n) => appG(E, succ(n)));
  const bond1 = lamG('n', natG, (n) => appG(bond, succ(n)));
  return pairG(
    'E',
    arrG(natG, pointedGrpdG(0)),
    (Ev) => piG('n', natG, (n) => pointedEquivG(appG(Ev, n), loopPointedG(appG(Ev, succ(n)), 0))),
    E1,
    bond1,
  );
});

/** Concrete Eilenberg–MacLane stage equivalence `(Int, 0) ≃_* Ω_*(Circle, base)` (`0` axioms)! */
export const pointedIntTerm: Term = mkPointedGrpd(intCarrierG, intZeroTerm, 0);

export const circleLoopStageEquivTy: Term = pointedEquivG(
  pointedIntTerm,
  loopPointedG(pointedCircleTerm, 0),
);

export const circleLoopStageEquivDef: Term = (() => {
  // `Circle.loopSpaceEquivInt : (base = base) ≃ Int` (`encode` forward, `decode` backward, `decode 0 ≡ refl`!)
  const loopEqvInt = globalRef('Circle.loopSpaceEquivInt');
  const encodeFn = fstG(loopEqvInt);
  const decodeFn = fstG(sndG(loopEqvInt));
  const leftLoop = fstG(sndG(sndG(loopEqvInt)));
  const rightInt = sndG(sndG(sndG(loopEqvInt)));
  const intEqvLoop = mkInverseData(
    intCarrierG,
    eqG(circleG, circleBase, circleBase),
    decodeFn,
    encodeFn,
    rightInt,
    leftLoop,
  );
  return pairG(
    'eqv',
    inverseDataG(intCarrierG, eqG(circleG, circleBase, circleBase)),
    (eqv) => eqG(eqG(circleG, circleBase, circleBase), appG(fstG(eqv), intZeroTerm), refl(circleG, circleBase)),
    intEqvLoop,
    refl(eqG(circleG, circleBase, circleBase), refl(circleG, circleBase)),
  );
})();

// ============================================================================
// 5. Built-In Stdlib Installer (`Cat.JoinSpectra`)
// ============================================================================

let _cachedJoinSpectraGlobals: GlobalEnv | null = null;

function declarations(env: ElabEnv) {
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

  return { defCore, thmCore };
}

// The circle universal property and pointed spectra do not require
// directed joins, or the universal property of free inversion.
export function installPointedSpectra(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('JoinSpectra.circleLoopStageEquiv')) {
    const { defCore, thmCore } = declarations(env);
    thmCore('JoinSpectra.__propIsSet', joinPropIsSetTy, joinPropIsSetProof);
    thmCore('JoinSpectra.__coeHomotopyEq', joinCoeHomotopyEqTy, joinCoeHomotopyEqProof);
    thmCore(
      'JoinSpectra.__circleRecLoopEqAp',
      joinCircleRecLoopEqApTy,
      joinCircleRecLoopEqApProof,
    );
    defCore('JoinSpectra.circle_free_map_equiv', circleFreeMapEquivTy, circleFreeMapEquivProof);
    defCore(
      'JoinSpectra.pointed_circle_map_equiv_loop',
      pointedCircleMapUniversalEquivTy,
      pointedCircleMapUniversalEquivProof,
    );
    defCore('JoinSpectra.OmegaSpectrum', grpdU(1), omegaSpectrumG);
    defCore(
      'JoinSpectra.shiftOmegaSpectrum',
      arrG(omegaSpectrumG, omegaSpectrumG),
      shiftOmegaSpectrumFn,
    );
    defCore('JoinSpectra.circleLoopStageEquiv', circleLoopStageEquivTy, circleLoopStageEquivDef);
  }
  return env;
}

export function installJoinConesAndSpectra(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('Not')) {
    installPrelude(env);
  }
  if (!env.tryGetDeclExact('Nat.add_comm')) {
    installNatLemmas(env);
  }
  if (!env.tryGetDeclExact('Circle.loopSpaceEquivInt')) {
    installHottCircle(env);
  }
  if (!env.tryGetDeclExact('WeightedLimits.WeightedLimit1')) {
    installWeightedLimits(env);
  }
  if (!env.tryGetDeclExact('Groupoidify.universal_equiv')) {
    installGroupoidification(env);
  }

  installPointedSpectra(env);
  const { defCore, thmCore } = declarations(env);

  if (!env.tryGetDeclExact('JoinSpectra.join_universal_equiv')) {
    defCore('JoinSpectra.opCat1', arrG(cat1G, cat1G), opCat1DefFn);
    defCore(
      'JoinSpectra.opFunctor1',
      piG('J', cat1G, (J) =>
        piG('C', cat1G, (C) => arrG(functor1G(J, C), functor1G(opCat1(J), opCat1(C)))),
      ),
      opFunctor1DefFn,
    );
    thmCore(
      'JoinSpectra.left_adjoint_preserves_weighted_colimits',
      leftAdjointPreservesWeightedColimitsTy,
      leftAdjointPreservesWeightedColimitsProof,
    );

    defCore(
      'JoinSpectra.JoinCat',
      arrG(strictCatU(0), arrG(strictCatU(0), strictCatU(0))),
      lamG('A', strictCatU(0), (A) =>
        lamG('B', strictCatU(0), (B) => catAsTerm(joinCat(termCat(A), termCat(B)))),
      ),
    );
    defCore('JoinSpectra.join_universal_equiv', joinUniversalEquivTy, joinUniversalEquivProof);
    defCore('JoinSpectra.join_op_iso_swap', joinOpIsoSwapTy, joinOpIsoSwapProof);
    defCore('JoinSpectra.join_one_one_map_equiv', joinOneOneMapEquivTy, joinOneOneMapEquivProof);
    defCore(
      'JoinSpectra.JoinCircleBackwardHom',
      arrG(circleG, arrG(circleG, grpdU(0))),
      joinCircleBackwardHomFn,
    );
    thmCore(
      'JoinSpectra.join_groupoid_no_backward',
      joinGroupoidNoBackwardTy,
      joinGroupoidNoBackwardProof,
    );
    thmCore('JoinSpectra.join_cross_not_iso', joinCrossNotIsoTy, joinCrossNotIsoProof);

    defCore(
      'JoinSpectra.CosliceCat1',
      piG('E', cat1G, (E) => arrG(isSetCat1G(E), arrG(cat1Obj(E), cat1G))),
      cosliceCat1DefFn,
    );
    defCore('JoinSpectra.join_cone_apex_equiv', joinConeApexEquivTy, joinConeApexEquivProof);
    thmCore('JoinSpectra.__cosHomIsSet', joinCosHomIsSetTy, joinCosHomIsSetProof);
    thmCore(
      'JoinSpectra.__functor1LawsIsProp',
      joinFunctor1LawsIsPropTy,
      joinFunctor1LawsIsPropProof,
    );
    thmCore('JoinSpectra.cone_coslice_adj_equiv', coneCosliceAdjEquivTy, coneCosliceAdjEquivProof);
    defCore(
      'JoinSpectra.marked_meridian_fibre_equiv',
      markedMeridianFibreEquivTy,
      markedMeridianFibreEquivProof,
    );

    const s0s2Ty = funTypeGrpd(simplex0Cat, simplex2Cat);
    defCore(
      'JoinSpectra.simplexD1_2_comp_D0_1',
      s0s2Ty,
      compFun(simplex0Cat, simplex1Cat, simplex2Cat, simplexD1_2, simplexD0_1),
    );
    defCore(
      'JoinSpectra.simplexD0_2_comp_D0_1',
      s0s2Ty,
      compFun(simplex0Cat, simplex1Cat, simplex2Cat, simplexD0_2, simplexD0_1),
    );
    defCore(
      'JoinSpectra.simplex1_groupoidify_equiv_unit',
      simplex1GroupoidifyEquivUnitTy,
      simplex1GroupoidifyEquivUnitProof,
    );

  }

  void circleIsGroupoid;
  void dualCat;
  void groupoidifyRec;
  void groupoidifyRecBeta;
  void isPropGrpdG;
  void strictCatToCat1Fn;
  return env;
}

export function ensureJoinSpectraGlobals(): GlobalEnv {
  if (_cachedJoinSpectraGlobals !== null) return _cachedJoinSpectraGlobals;
  const env = installJoinConesAndSpectra(ElabEnv.empty());
  _cachedJoinSpectraGlobals = env.globals;
  return _cachedJoinSpectraGlobals;
}
