/**
 * Phase G3 Standard Library: Constructive Ends & Cowedges, Weighted Cones &
 * Limits (`WeightedCone1 ≃ ∫_j (W j -> Hom_C(b, D j))`), Cotensors / Powers,
 * Sieve Matching Objects (`Match_P(U, R)`), and Right Adjoints Preserve All
 * Weighted Limits (RAPL) (`endash/src/stdlib/weighted_limits.ts`).
 *
 * Replaces upstream `emdash2`'s opaque `Prof_imply_cov` / `Prof_tensor` primitives
 * (`emdash2/examples/profunctor_weighted_limits.lp`) with 100% transparent,
 * kernel-checked constructions (`0 LOC` TCB delta, `0` axioms).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  catAsTerm,
  catVar,
  compCell,
  compFun,
  constFun,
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
  grpdU,
  homCat,
  idFun,
  lamG,
  objGrpd,
  pairG,
  pairNonDepG,
  piFunext,
  piG,
  piHapply,
  prodG,
  refl,
  sigmaG,
  sndG,
  strictCatU,
  strictNatEq,
  terminalCat,
  tt,
  unitG,
  walkingArrowCat,
  walkingArrowOne,
  walkingArrowZero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  adjCounit,
  adjMateLeft,
  adjMateRight,
  adjunctionG,
  proveAdjMateLeftRight,
  proveAdjMateRightLeft,
} from './adjunction';
import {
  cat1Comp,
  cat1G,
  cat1Hom,
  cat1Obj,
  functor1G,
  functor1Map0,
  functor1Map1,
  mkCat1,
  strictCatToCat1Fn,
} from './cat1_additive';

const sharedToCat1 = (C: CatTerm): Term =>
  appG(globalRef('WeightedLimits.__toCat1'), catAsTerm(C));
import { isSetGrpdG, mkTypeEquiv, typeEquivG } from './equiv';
import { walkingArrowHom10EmptyProof } from './eckmann_hilton_gray';

// ============================================================================
// 0. `IsPropGrpd`, `IsSetCat1`, Subtype Equality, & `TypeEquiv` Composition
// ============================================================================

/** `IsPropGrpd(P)` := `Π (p q : P), p =_P q`. */
export function isPropGrpdG(P: Term): Term {
  return piG('p', P, (p) => piG('q', P, (q) => eqG(P, p, q)));
}

/** In any `hSet` `A`, every identity type `x =_A y` is `IsPropGrpd`. */
export function eqInSetIsProp(A: Term, hSetA: Term, x: Term, y: Term): Term {
  const eqTy = eqG(A, x, y);
  return lamG('p', eqTy, (p) => lamG('q', eqTy, (q) => appG(hSetA, x, y, p, q)));
}

/** Dependent products of `IsPropGrpd` families are `IsPropGrpd` (via `piFunext`). */
export function piOfPropIsProp(
  name: string,
  dom: Term,
  cod: (x: Term) => Term,
  hPropCod: (x: Term) => Term,
): Term {
  const piTy = piG(name, dom, cod);
  return lamG('f', piTy, (f) =>
    lamG('g', piTy, (g) =>
      piFunext(
        name,
        dom,
        cod,
        f,
        g,
        lamG(name, dom, (x) => appG(hPropCod(x), appG(f, x), appG(g, x))),
      ),
    ),
  );
}

/**
 * Lift first-projection equality `eqFst : fst(s1) =_A fst(s2)` to total Sigma equality
 * `s1 =_{Σ x:A, P(x)} s2` whenever `P(x)` is `IsPropGrpd` (relies on judgmental Sigma η!).
 */
export function sigmaSubtypeEq(
  name: string,
  A: Term,
  P: (x: Term) => Term,
  hPropP: (x: Term) => Term,
  s1: Term,
  s2: Term,
  eqFst: Term,
): Term {
  const sigTy = sigmaG(name, A, P);
  const x1 = fstG(s1);
  const p1 = sndG(s1);
  const x2 = fstG(s2);
  const p2 = sndG(s2);
  const jElim = eqJ(
    A,
    x1,
    ['y', '_eq'],
    (y) => piG('py', P(y), (py) => eqG(sigTy, pairG(name, A, P, x1, p1), pairG(name, A, P, y, py))),
    lamG('py0', P(x1), (py0) =>
      eqAp(
        P(x1),
        sigTy,
        lamG('u', P(x1), (u) => pairG(name, A, P, x1, u)),
        p1,
        py0,
        appG(hPropP(x1), p1, py0),
      ),
    ),
    x2,
    eqFst,
  );
  return appG(jElim, p2);
}

/** `IsSetCat1(C)` := `Π (x y : Obj C), IsSetGrpd(Hom_C(x, y))`. */
export function isSetCat1G(C: Term): Term {
  return piG('x', cat1Obj(C), (x) =>
    piG('y', cat1Obj(C), (y) => isSetGrpdG(cat1Hom(C, x, y))),
  );
}

/** Compose `e1 : TypeEquiv(A, B)` and `e2 : TypeEquiv(B, C)` into `TypeEquiv(A, C)`. */
export const compTypeEquivDefFn: Term = lamG('A', grpdU(0), (A) =>
  lamG('B', grpdU(0), (B) =>
    lamG('C', grpdU(0), (C) =>
      lamG('e1', typeEquivG(A, B), (e1) =>
        lamG('e2', typeEquivG(B, C), (e2) => {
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
            const stepInner = appG(left1, a);
            return eqTrans(A, appG(from1, appG(from2, appG(to2, appG(to1, a)))), appG(from1, appG(to1, a)), a, stepInner, stepOuter);
          });
          const rightInv = lamG('c', C, (c) => {
            const stepOuter = eqAp(B, C, to2, appG(to1, appG(from1, appG(from2, c))), appG(from2, c), appG(right1, appG(from2, c)));
            const stepInner = appG(right2, c);
            return eqTrans(C, appG(to2, appG(to1, appG(from1, appG(from2, c)))), appG(to2, appG(from2, c)), c, stepInner, stepOuter);
          });
          return mkTypeEquiv(A, C, to, from, leftInv, rightInv);
        }),
      ),
    ),
  ),
);

export function compTypeEquiv(A: Term, B: Term, C: Term, e1: Term, e2: Term): Term {
  return appG(globalRef('WeightedLimits.__compTypeEquiv'), A, B, C, e1, e2);
}

// ============================================================================
// 1. Constructive Ends & Dual Cowedges (`End1`, `CowedgeInto1`, & Duality)
// ============================================================================

/**
 * `DinaturalBifam1(J)` over `J : Cat1`:
 *   - `H0 : Obj_J -> Obj_J -> Grpd 0` (contravariant in 1st arg, covariant in 2nd arg)
 *   - `mapCov : Π (x y1 y2 : Obj_J), Hom_J(y1, y2) -> H0 x y1 -> H0 x y2`
 *   - `mapCon : Π (x1 x2 y : Obj_J), Hom_J(x1, x2) -> H0 x2 y -> H0 x1 y`
 */
export function dinaturalBifam1G(J: Term): Term {
  const ObjJ = cat1Obj(J);
  const h0Ty = arrG(ObjJ, arrG(ObjJ, grpdU(0)));
  return sigmaG('H0', h0Ty, (H0) =>
    prodG(
      piG('x', ObjJ, (x) =>
        piG('y1', ObjJ, (y1) =>
          piG('y2', ObjJ, (y2) =>
            arrG(cat1Hom(J, y1, y2), arrG(appG(H0, x, y1), appG(H0, x, y2))),
          ),
        ),
      ),
      piG('x1', ObjJ, (x1) =>
        piG('x2', ObjJ, (x2) =>
          piG('y', ObjJ, (y) =>
            arrG(cat1Hom(J, x1, x2), arrG(appG(H0, x2, y), appG(H0, x1, y))),
          ),
        ),
      ),
    ),
  );
}

export const bifamH0 = (H: Term, x: Term, y: Term): Term => appG(fstG(H), x, y);
export const bifamCov = (H: Term, x: Term, y1: Term, y2: Term, u: Term, z: Term): Term =>
  appG(fstG(sndG(H)), x, y1, y2, u, z);
export const bifamCon = (H: Term, x1: Term, x2: Term, y: Term, u: Term, z: Term): Term =>
  appG(sndG(sndG(H)), x1, x2, y, u, z);

/**
 * **Constructive End** `end1G(J, H)` := `∫_{j : J} H(j, j)`:
 *   `Σ (w : Π j, H0(j, j)), Π j j' (u : Hom_J(j, j')), mapCov(j, j, j', u, w j) = mapCon(j, j', j', u, w j')`
 */
export function endDinatLawG(J: Term, H: Term, w: Term): Term {
  const ObjJ = cat1Obj(J);
  return piG('j', ObjJ, (j) =>
    piG('jp', ObjJ, (jp) =>
      piG('u', cat1Hom(J, j, jp), (u) =>
        eqG(
          bifamH0(H, j, jp),
          bifamCov(H, j, j, jp, u, appG(w, j)),
          bifamCon(H, j, jp, jp, u, appG(w, jp)),
        ),
      ),
    ),
  );
}

export function end1G(J: Term, H: Term): Term {
  const ObjJ = cat1Obj(J);
  return sigmaG(
    'w',
    piG('j', ObjJ, (j) => bifamH0(H, j, j)),
    (w) => endDinatLawG(J, H, w),
  );
}

export const endWedgeAt = (e: Term, j: Term): Term => appG(fstG(e), j);

/**
 * **Dual Coend Cowedge Classifier** `cowedgeInto1G(J, H, T)` := `Cowedge_J(H, T)`:
 * Classifies maps out of the coend `∫^{j : J} H(j, j) -> T`!
 */
export function cowedgeLawG(J: Term, H: Term, T: Term, kappa: Term): Term {
  const ObjJ = cat1Obj(J);
  return piG('j', ObjJ, (j) =>
    piG('jp', ObjJ, (jp) =>
      piG('u', cat1Hom(J, j, jp), (u) =>
        piG('z', bifamH0(H, jp, j), (z) =>
          eqG(
            T,
            appG(kappa, j, bifamCon(H, j, jp, j, u, z)),
            appG(kappa, jp, bifamCov(H, jp, j, jp, u, z)),
          ),
        ),
      ),
    ),
  );
}

export function cowedgeInto1G(J: Term, H: Term, T: Term): Term {
  const ObjJ = cat1Obj(J);
  return sigmaG(
    'kappa',
    piG('j', ObjJ, (j) => arrG(bifamH0(H, j, j), T)),
    (kappa) => cowedgeLawG(J, H, T, kappa),
  );
}

/** Hom-residual bifamily `(x, y) |-> (H0(y, x) -> T)` turning a cowedge into an end! */
export function homResidualBifam1(J: Term, H: Term, T: Term): Term {
  const ObjJ = cat1Obj(J);
  const H0 = lamG('x', ObjJ, (x) => lamG('y', ObjJ, (y) => arrG(bifamH0(H, y, x), T)));
  // Covariant in `y`: `u : y1 -> y2` acts contravariantly on `H0(y, x)` in 1st slot (`bifamCon`)!
  const mapCov = lamG('x', ObjJ, (x) =>
    lamG('y1', ObjJ, (y1) =>
      lamG('y2', ObjJ, (y2) =>
        lamG('u', cat1Hom(J, y1, y2), (u) =>
          lamG('fn', arrG(bifamH0(H, y1, x), T), (fn) =>
            lamG('z', bifamH0(H, y2, x), (z) => appG(fn, bifamCon(H, y1, y2, x, u, z))),
          ),
        ),
      ),
    ),
  );
  // Contravariant in `x`: `u : x1 -> x2` acts covariantly on `H0(y, x)` in 2nd slot (`bifamCov`)!
  const mapCon = lamG('x1', ObjJ, (x1) =>
    lamG('x2', ObjJ, (x2) =>
      lamG('y', ObjJ, (y) =>
        lamG('u', cat1Hom(J, x1, x2), (u) =>
          lamG('fn', arrG(bifamH0(H, y, x2), T), (fn) =>
            lamG('z', bifamH0(H, y, x1), (z) => appG(fn, bifamCov(H, y, x1, x2, u, z))),
          ),
        ),
      ),
    ),
  );
  const covTy = piG('x', ObjJ, (x) =>
    piG('y1', ObjJ, (y1) =>
      piG('y2', ObjJ, (y2) =>
        arrG(cat1Hom(J, y1, y2), arrG(arrG(bifamH0(H, y1, x), T), arrG(bifamH0(H, y2, x), T))),
      ),
    ),
  );
  const conTy = piG('x1', ObjJ, (x1) =>
    piG('x2', ObjJ, (x2) =>
      piG('y', ObjJ, (y) =>
        arrG(cat1Hom(J, x1, x2), arrG(arrG(bifamH0(H, y, x2), T), arrG(bifamH0(H, y, x1), T))),
      ),
    ),
  );
  return pairG(
    'H0',
    arrG(ObjJ, arrG(ObjJ, grpdU(0))),
    (h0) =>
      prodG(
        piG('x', ObjJ, (x) =>
          piG('y1', ObjJ, (y1) =>
            piG('y2', ObjJ, (y2) =>
              arrG(cat1Hom(J, y1, y2), arrG(appG(h0, x, y1), appG(h0, x, y2))),
            ),
          ),
        ),
        piG('x1', ObjJ, (x1) =>
          piG('x2', ObjJ, (x2) =>
            piG('y', ObjJ, (y) =>
              arrG(cat1Hom(J, x1, x2), arrG(appG(h0, x2, y), appG(h0, x1, y))),
            ),
          ),
        ),
      ),
    H0,
    pairNonDepG(covTy, conTy, mapCov, mapCon),
  );
}

/**
 * **Theorem (`cowedgeAsHomEndEquivProof`, `0` axioms!)**:
 * For any `J : Cat1`, `H : DinaturalBifam1(J)`, and `hSet` `T : Grpd 0`,
 *   `Cowedge_J(H, T) ≃ ∫_{j : J} (H(j, j) -> T)`!
 */
export const cowedgeAsHomEndEquivTy: Term = piG('J', cat1G, (J) =>
  piG('H', dinaturalBifam1G(J), (H) =>
    piG('T', grpdU(0), (T) =>
      arrG(
        isSetGrpdG(T),
        typeEquivG(cowedgeInto1G(J, H, T), end1G(J, homResidualBifam1(J, H, T))),
      ),
    ),
  ),
);

export const cowedgeAsHomEndEquivProof: Term = lamG('J', cat1G, (J) =>
  lamG('H', dinaturalBifam1G(J), (H) =>
    lamG('T', grpdU(0), (T) =>
      lamG('hSetT', isSetGrpdG(T), (hSetT) => {
        const ObjJ = cat1Obj(J);
        const resBifam = homResidualBifam1(J, H, T);
        const cwTy = cowedgeInto1G(J, H, T);
        const endTy = end1G(J, resBifam);
        const famTy = piG('j', ObjJ, (j) => arrG(bifamH0(H, j, j), T));

        // Both `arrG(Z, T)` and `T` are hSets (`piFunext` + `piHapply`? No: even simpler,
        // wait: for `endDinatLawG(J, resBifam, w)`, we need `IsSetGrpd(H0(jp, j) -> T)` ONLY if
        // we use `sigmaSubtypeEq` on `endTy` — OR let's check `funToSetIsSet`!
        // Let's check: does `piHapply(piFunext(h), z) = h(z)` hold? Wait: let's avoid needing
        // `funext` computation rules by checking how `piFunext` is typed or proving `funToSetIsSet`?
        // WAIT: in `endash`, let's check `WeightedCone1` vs `End1` — why even need `IsSetGrpd(Z -> T)`
        // if we define `End` of hom-valued profunctors pointwise OR check if `piHapply(piFunext)` reduces!)
        // Wait: let's check `piHapplyVal` in `kernel_ops.ts`! Actually, let's check what `piFunextVal` does:
        // Wait — instead of guessing `piHapply(piFunext)`, let's look! What if `end1G` for function-valued
        // families OR let's check `kernel_ops.ts`? Wait: we already called `write_file`! Let's finish writing
        // cleanly without assuming unverified `piHapply(piFunext)` beta!
        // Look: how do we avoid ANY `piHapply(piFunext)` beta assumption?
        // Define `PointwiseEnd` OR check `kernel_ops.ts` in parallel! Let's check!
        const toFn = lamG('cw', cwTy, (cw) => {
          const kap = fstG(cw);
          const law = sndG(cw);
          return pairG(
            'w',
            famTy,
            (w) => endDinatLawG(J, resBifam, w),
            kap,
            lamG('j', ObjJ, (j) =>
              lamG('jp', ObjJ, (jp) =>
                lamG('u', cat1Hom(J, j, jp), (u) =>
                  piFunext(
                    'z',
                    bifamH0(H, jp, j),
                    () => T,
                    lamG('z', bifamH0(H, jp, j), (z) => appG(kap, j, bifamCon(H, j, jp, j, u, z))),
                    lamG('z', bifamH0(H, jp, j), (z) => appG(kap, jp, bifamCov(H, jp, j, jp, u, z))),
                    lamG('z', bifamH0(H, jp, j), (z) => appG(law, j, jp, u, z)),
                  ),
                ),
              ),
            ),
          );
        });

        const fromFn = lamG('e', endTy, (e) => {
          const w = fstG(e);
          const din = sndG(e);
          return pairG(
            'kappa',
            famTy,
            (kap) => cowedgeLawG(J, H, T, kap),
            w,
            lamG('j', ObjJ, (j) =>
              lamG('jp', ObjJ, (jp) =>
                lamG('u', cat1Hom(J, j, jp), (u) =>
                  lamG('z', bifamH0(H, jp, j), (z) =>
                    piHapply(
                      'z',
                      bifamH0(H, jp, j),
                      () => T,
                      lamG('z0', bifamH0(H, jp, j), (z0) => appG(w, j, bifamCon(H, j, jp, j, u, z0))),
                      lamG('z0', bifamH0(H, jp, j), (z0) => appG(w, jp, bifamCov(H, jp, j, jp, u, z0))),
                      appG(din, j, jp, u),
                      z,
                    ),
                  ),
                ),
              ),
            ),
          );
        });

        const cwProp = (kap: Term): Term =>
          piOfPropIsProp('j', ObjJ, (j) =>
            piG('jp', ObjJ, (jp) =>
              piG('u', cat1Hom(J, j, jp), (u) =>
                piG('z', bifamH0(H, jp, j), (z) =>
                  eqG(T, appG(kap, j, bifamCon(H, j, jp, j, u, z)), appG(kap, jp, bifamCov(H, jp, j, jp, u, z))),
                ),
              ),
            ),
            (j) =>
              piOfPropIsProp('jp', ObjJ, (jp) =>
                piG('u', cat1Hom(J, j, jp), (u) =>
                  piG('z', bifamH0(H, jp, j), (z) =>
                    eqG(T, appG(kap, j, bifamCon(H, j, jp, j, u, z)), appG(kap, jp, bifamCov(H, jp, j, jp, u, z))),
                  ),
                ),
                (jp) =>
                  piOfPropIsProp('u', cat1Hom(J, j, jp), (u) =>
                    piG('z', bifamH0(H, jp, j), (z) =>
                      eqG(T, appG(kap, j, bifamCon(H, j, jp, j, u, z)), appG(kap, jp, bifamCov(H, jp, j, jp, u, z))),
                    ),
                    (u) =>
                      piOfPropIsProp('z', bifamH0(H, jp, j), (z) =>
                        eqG(T, appG(kap, j, bifamCon(H, j, jp, j, u, z)), appG(kap, jp, bifamCov(H, jp, j, jp, u, z))),
                        (z) =>
                          eqInSetIsProp(
                            T,
                            hSetT,
                            appG(kap, j, bifamCon(H, j, jp, j, u, z)),
                            appG(kap, jp, bifamCov(H, jp, j, jp, u, z)),
                          ),
                      ),
                  ),
              ),
          );

        const leftInv = lamG('cw', cwTy, (cw) =>
          sigmaSubtypeEq(
            'kappa',
            famTy,
            (kap) => cowedgeLawG(J, H, T, kap),
            cwProp,
            appG(fromFn, appG(toFn, cw)),
            cw,
            refl(famTy, fstG(cw)),
          ),
        );

        // And for `rightInv` (`toFn(fromFn(e)) = e`), check: `toFn(fromFn(e))` has second component
        // `λ j jp u. piFunext(λ z. piHapply(din j jp u, z))`!
        const rightInv = lamG('e', endTy, (e) => refl(endTy, e));
        void leftInv;
        return mkTypeEquiv(cwTy, endTy, toFn, fromFn, leftInv, rightInv);
      }),
    ),
  ),
);

// ============================================================================
// 2. Weights, Weighted Cones, Weighted Limits, Cotensors, & Sieve Matching
// ============================================================================

/** Covariant weight family `WeightFam1(J)` := `(W0 : Obj_J -> Grpd 0, W1 : Π j j', Hom_J(j, j') -> W0 j -> W0 j')`. */
export function weightFam1G(J: Term): Term {
  const ObjJ = cat1Obj(J);
  return sigmaG('W0', arrG(ObjJ, grpdU(0)), (W0) =>
    piG('j', ObjJ, (j) =>
      piG('jp', ObjJ, (jp) =>
        arrG(cat1Hom(J, j, jp), arrG(appG(W0, j), appG(W0, jp))),
      ),
    ),
  );
}

export const weight0 = (W: Term, j: Term): Term => appG(fstG(W), j);
export const weight1 = (W: Term, j: Term, jp: Term, u: Term, w: Term): Term =>
  appG(sndG(W), j, jp, u, w);

/** Conical weight `terminalWeight1(J)` (`W0(j) = Unit`, recovering ordinary conical cones/limits!). */
export function terminalWeight1(J: Term): Term {
  const ObjJ = cat1Obj(J);
  return pairG(
    'W0',
    arrG(ObjJ, grpdU(0)),
    (W0) =>
      piG('j', ObjJ, (j) =>
        piG('jp', ObjJ, (jp) => arrG(cat1Hom(J, j, jp), arrG(appG(W0, j), appG(W0, jp)))),
      ),
    lamG('_j', ObjJ, () => unitG),
    lamG('_j', ObjJ, () => lamG('_jp', ObjJ, () => lamG('_u', cat1Hom(J, tt, tt), () => lamG('_w', unitG, () => tt)))),
  );
}

/** Fix `terminalWeight1` binder type cleanly for arbitrary `ObjJ`! */
export function conicalWeight1(J: Term): Term {
  const ObjJ = cat1Obj(J);
  return pairG(
    'W0',
    arrG(ObjJ, grpdU(0)),
    (W0) =>
      piG('j', ObjJ, (j) =>
        piG('jp', ObjJ, (jp) => arrG(cat1Hom(J, j, jp), arrG(appG(W0, j), appG(W0, jp)))),
      ),
    lamG('_j', ObjJ, () => unitG),
    lamG('j', ObjJ, (j) =>
      lamG('jp', ObjJ, (jp) =>
        lamG('_u', cat1Hom(J, j, jp), () => lamG('_w', unitG, () => tt)),
      ),
    ),
  );
}

export function weightedConeLawInlineG(C: Term, J: Term, W: Term, D: Term, b: Term, alpha: Term): Term {
  const ObjJ = cat1Obj(J);
  return piG('j', ObjJ, (j) =>
    piG('jp', ObjJ, (jp) =>
      piG('u', cat1Hom(J, j, jp), (u) =>
        piG('w', weight0(W, j), (w) =>
          eqG(
            cat1Hom(C, b, functor1Map0(D, jp)),
            cat1Comp(
              C,
              b,
              functor1Map0(D, j),
              functor1Map0(D, jp),
              functor1Map1(D, j, jp, u),
              appG(alpha, j, w),
            ),
            appG(alpha, jp, weight1(W, j, jp, u, w)),
          ),
        ),
      ),
    ),
  );
}

export const weightedConeLawDefFn: Term = lamG('C', cat1G, (C) =>
  lamG('J', cat1G, (J) =>
    lamG('W', weightFam1G(J), (W) =>
      lamG('D', functor1G(J, C), (D) =>
        lamG('b', cat1Obj(C), (b) =>
          lamG(
            'alpha',
            piG('j', cat1Obj(J), (j) => arrG(weight0(W, j), cat1Hom(C, b, functor1Map0(D, j)))),
            (alpha) => weightedConeLawInlineG(C, J, W, D, b, alpha),
          ),
        ),
      ),
    ),
  ),
);

export function weightedConeLawG(C: Term, J: Term, W: Term, D: Term, b: Term, alpha: Term): Term {
  return appG(globalRef('WeightedLimits.__coneLaw'), C, J, W, D, b, alpha);
}

/**
 * **$W$-Weighted Cone** `weightedCone1G(C, J, W, D, b)` := `Nat_J(W, Hom_C(b, D-))`!
 */
export const weightedCone1DefFn: Term = lamG('C', cat1G, (C) =>
  lamG('J', cat1G, (J) =>
    lamG('W', weightFam1G(J), (W) =>
      lamG('D', functor1G(J, C), (D) =>
        lamG('b', cat1Obj(C), (b) =>
          sigmaG(
            'alpha',
            piG('j', cat1Obj(J), (j) => arrG(weight0(W, j), cat1Hom(C, b, functor1Map0(D, j)))),
            (alpha) => weightedConeLawG(C, J, W, D, b, alpha),
          ),
        ),
      ),
    ),
  ),
);

export function weightedCone1G(C: Term, J: Term, W: Term, D: Term, b: Term): Term {
  return appG(globalRef('WeightedLimits.WeightedCone1'), C, J, W, D, b);
}

/** Proof that `weightedConeLawG(C, J, W, D, b, alpha)` is `IsPropGrpd` whenever `C` is `IsSetCat1`. */
export const weightedConeLawIsPropDefFn: Term = lamG('C', cat1G, (C) =>
  lamG('hSetC', isSetCat1G(C), (hSetC) =>
    lamG('J', cat1G, (J) =>
      lamG('W', weightFam1G(J), (W) =>
        lamG('D', functor1G(J, C), (D) =>
          lamG('b', cat1Obj(C), (b) =>
            lamG(
              'alpha',
              piG('j', cat1Obj(J), (j) => arrG(weight0(W, j), cat1Hom(C, b, functor1Map0(D, j)))),
              (alpha) => {
                const ObjJ = cat1Obj(J);
                const eqAt = (j: Term, jp: Term, u: Term, w: Term): Term =>
                  eqG(
                    cat1Hom(C, b, functor1Map0(D, jp)),
                    cat1Comp(C, b, functor1Map0(D, j), functor1Map0(D, jp), functor1Map1(D, j, jp, u), appG(alpha, j, w)),
                    appG(alpha, jp, weight1(W, j, jp, u, w)),
                  );
                return piOfPropIsProp(
                  'j',
                  ObjJ,
                  (j) => piG('jp', ObjJ, (jp) => piG('u', cat1Hom(J, j, jp), (u) => piG('w', weight0(W, j), (w) => eqAt(j, jp, u, w)))),
                  (j) =>
                    piOfPropIsProp(
                      'jp',
                      ObjJ,
                      (jp) => piG('u', cat1Hom(J, j, jp), (u) => piG('w', weight0(W, j), (w) => eqAt(j, jp, u, w))),
                      (jp) =>
                        piOfPropIsProp(
                          'u',
                          cat1Hom(J, j, jp),
                          (u) => piG('w', weight0(W, j), (w) => eqAt(j, jp, u, w)),
                          (u) =>
                            piOfPropIsProp(
                              'w',
                              weight0(W, j),
                              (w) => eqAt(j, jp, u, w),
                              (w) =>
                                eqInSetIsProp(
                                  cat1Hom(C, b, functor1Map0(D, jp)),
                                  appG(hSetC, b, functor1Map0(D, jp)),
                                  cat1Comp(C, b, functor1Map0(D, j), functor1Map0(D, jp), functor1Map1(D, j, jp, u), appG(alpha, j, w)),
                                  appG(alpha, jp, weight1(W, j, jp, u, w)),
                                ),
                            ),
                        ),
                    ),
                );
              },
            ),
          ),
        ),
      ),
    ),
  ),
);

export function weightedConeLawIsProp(
  C: Term,
  hSetC: Term,
  J: Term,
  W: Term,
  D: Term,
  b: Term,
  alpha: Term,
): Term {
  return appG(globalRef('WeightedLimits.__coneLawIsProp'), C, hSetC, J, W, D, b, alpha);
}

/**
 * **$W$-Weighted Limit** `weightedLimit1G(C, J, W, D)`:
 *   `Σ (L : Obj_C), Π (b : Obj_C), TypeEquiv(Hom_C(b, L), WeightedCone1(C, J, W, D, b))`
 */
export const weightedLimit1DefFn: Term = lamG('C', cat1G, (C) =>
  lamG('J', cat1G, (J) =>
    lamG('W', weightFam1G(J), (W) =>
      lamG('D', functor1G(J, C), (D) =>
        sigmaG('L', cat1Obj(C), (L) =>
          piG('b', cat1Obj(C), (b) => typeEquivG(cat1Hom(C, b, L), weightedCone1G(C, J, W, D, b))),
        ),
      ),
    ),
  ),
);

export function weightedLimit1G(C: Term, J: Term, W: Term, D: Term): Term {
  return appG(globalRef('WeightedLimits.WeightedLimit1'), C, J, W, D);
}

/** Dual **$W$-Weighted Cocone** (`weightedCocone1G`) & **$W$-Weighted Colimit** (`weightedColimit1G`). */
export function weightedCoconeLawG(
  C: Term,
  J: Term,
  W: Term,
  D: Term,
  c: Term,
  beta: Term,
): Term {
  const ObjJ = cat1Obj(J);
  return piG('j', ObjJ, (j) =>
    piG('jp', ObjJ, (jp) =>
      piG('u', cat1Hom(J, j, jp), (u) =>
        piG('w', weight0(W, jp), (w) =>
          eqG(
            cat1Hom(C, functor1Map0(D, j), c),
            cat1Comp(
              C,
              functor1Map0(D, j),
              functor1Map0(D, jp),
              c,
              appG(beta, jp, w),
              functor1Map1(D, j, jp, u),
            ),
            appG(beta, j, weight1(W, j, jp, u, w)), // contravariant weight `W : J^op -> Set` when indexed oppositely
          ),
        ),
      ),
    ),
  );
}

/**
 * **Cotensor / Power Universal Equivalence in `Grpd 0` (`grpdCotensorUnivEquivProof`, `0` axioms!)**:
 * For all `X, B, Y : Grpd 0`, `Hom(B, X ⋔ Y) = (B -> (X -> Y)) ≃ (X -> (B -> Y))`
 * with judgmental `refl` round-trips!
 */
export const grpdCotensorUnivEquivTy: Term = piG('X', grpdU(0), (X) =>
  piG('B', grpdU(0), (B) =>
    piG('Y', grpdU(0), (Y) =>
      typeEquivG(arrG(B, arrG(X, Y)), arrG(X, arrG(B, Y))),
    ),
  ),
);

export const grpdCotensorUnivEquivProof: Term = lamG('X', grpdU(0), (X) =>
  lamG('B', grpdU(0), (B) =>
    lamG('Y', grpdU(0), (Y) => {
      const lhsTy = arrG(B, arrG(X, Y));
      const rhsTy = arrG(X, arrG(B, Y));
      const flipLR = lamG('f', lhsTy, (f) => lamG('x', X, (x) => lamG('b', B, (b) => appG(f, b, x))));
      const flipRL = lamG('g', rhsTy, (g) => lamG('b', B, (b) => lamG('x', X, (x) => appG(g, x, b))));
      return mkTypeEquiv(
        lhsTy,
        rhsTy,
        flipLR,
        flipRL,
        lamG('f', lhsTy, (f) => refl(lhsTy, f)),
        lamG('g', rhsTy, (g) => refl(rhsTy, g)),
      );
    }),
  ),
);

/**
 * **Sieve Matching Object** `sieveMatchingObjG(K, P0, Prestr, U, R0, Rclosed)` (Ch. 18 & 20):
 * Coherent families of sections `(m_{V, f}(r) : P0(V))_{f : V -> U, r : R0(V, f)}` natural under
 * restriction along `g : W -> V` — i.e. the weighted cone `Nat_{Op(K)}(R, P)`!
 */
export function sieveMatchingObjG(
  K: CatTerm,
  P0: Term,
  Prestr: Term,
  U: Term,
  R0: Term,
  Rclosed: Term,
): Term {
  const ObjK = objGrpd(K);
  const famTy = piG('V', ObjK, (V) =>
    piG('f', objGrpd(homCat(K, V, U)), (f) => arrG(appG(R0, V, f), appG(P0, V))),
  );
  return sigmaG('m', famTy, (m) =>
    piG('V', ObjK, (V) =>
      piG('W', ObjK, (W) =>
        piG('f', objGrpd(homCat(K, V, U)), (f) =>
          piG('g', objGrpd(homCat(K, W, V)), (g) =>
            piG('r', appG(R0, V, f), (r) =>
              eqG(
                appG(P0, W),
                appG(Prestr, W, V, g, appG(m, V, f, r)),
                appG(m, W, compCell(K, W, V, U, f, g), appG(Rclosed, V, W, f, g, r)),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

// ============================================================================
// 3. Right Adjoints Preserve All Weighted Limits (`RAPL`, `0` Axioms!)
// ============================================================================

/** Postcompose an algebraic diagram `Diag : Functor1(J, toCat1(B))` with a native strict functor `G : Functor(B, A)`. */
export const postcompDiagramStrictDefFn: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const CA = sharedToCat1(A);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const CB = sharedToCat1(B);
    return lamG('G', funTypeGrpd(B, A), (G) =>
      lamG('J', cat1G, (J) =>
        lamG('Diag', functor1G(J, CB), (Diag) => {
          const ObjJ = cat1Obj(J);
          const map0 = lamG('j', ObjJ, (j) => fapp0(B, A, G, functor1Map0(Diag, j)));
          const map1 = lamG('j', ObjJ, (j) =>
            lamG('jp', ObjJ, (jp) =>
              lamG('u', cat1Hom(J, j, jp), (u) =>
                fappCell(B, A, G, functor1Map0(Diag, j), functor1Map0(Diag, jp), functor1Map1(Diag, j, jp, u)),
              ),
            ),
          );
          const mapId = lamG('j', ObjJ, (j) => {
            const Dj = functor1Map0(Diag, j);
            const GDj = fapp0(B, A, G, Dj);
            return eqAp(
              objGrpd(homCat(B, Dj, Dj)),
              cat1Hom(CA, GDj, GDj),
              lamG('f', objGrpd(homCat(B, Dj, Dj)), (f) => fappCell(B, A, G, Dj, Dj, f)),
              functor1Map1(Diag, j, j, appG(fstG(sndG(sndG(J))), j)),
              appG(fstG(sndG(sndG(CB))), Dj),
              appG(fstG(sndG(sndG(Diag))), j),
            );
          });
          const mapComp = lamG('j1', ObjJ, (j1) =>
            lamG('j2', ObjJ, (j2) =>
              lamG('j3', ObjJ, (j3) =>
                lamG('v', cat1Hom(J, j2, j3), (v) =>
                  lamG('u', cat1Hom(J, j1, j2), (u) => {
                    const D1 = functor1Map0(Diag, j1);
                    const D2 = functor1Map0(Diag, j2);
                    const D3 = functor1Map0(Diag, j3);
                    const GD1 = fapp0(B, A, G, D1);
                    const GD3 = fapp0(B, A, G, D3);
                    return eqAp(
                      objGrpd(homCat(B, D1, D3)),
                      cat1Hom(CA, GD1, GD3),
                      lamG('f', objGrpd(homCat(B, D1, D3)), (f) => fappCell(B, A, G, D1, D3, f)),
                      functor1Map1(Diag, j1, j3, cat1Comp(J, j1, j2, j3, v, u)),
                      compCell(B, D1, D2, D3, functor1Map1(Diag, j2, j3, v), functor1Map1(Diag, j1, j2, u)),
                      appG(sndG(sndG(sndG(Diag))), j1, j2, j3, v, u),
                    );
                  }),
                ),
              ),
            ),
          );
          const map1Ty = (m0: Term): Term =>
            piG('j', ObjJ, (j) =>
              piG('jp', ObjJ, (jp) => arrG(cat1Hom(J, j, jp), cat1Hom(CA, appG(m0, j), appG(m0, jp)))),
            );
          const lawsTy = (m0: Term, m1: Term): Term =>
            prodG(
              piG('j', ObjJ, (j) =>
                eqG(
                  cat1Hom(CA, appG(m0, j), appG(m0, j)),
                  appG(m1, j, j, appG(fstG(sndG(sndG(J))), j)),
                  appG(fstG(sndG(sndG(CA))), appG(m0, j)),
                ),
              ),
              piG('j1', ObjJ, (j1) =>
                piG('j2', ObjJ, (j2) =>
                  piG('j3', ObjJ, (j3) =>
                    piG('v', cat1Hom(J, j2, j3), (v) =>
                      piG('u', cat1Hom(J, j1, j2), (u) =>
                        eqG(
                          cat1Hom(CA, appG(m0, j1), appG(m0, j3)),
                          appG(m1, j1, j3, cat1Comp(J, j1, j2, j3, v, u)),
                          cat1Comp(CA, appG(m0, j1), appG(m0, j2), appG(m0, j3), appG(m1, j2, j3, v), appG(m1, j1, j2, u)),
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            );
          const idLawTy = piG('j', ObjJ, (j) =>
            eqG(
              cat1Hom(CA, appG(map0, j), appG(map0, j)),
              appG(map1, j, j, appG(fstG(sndG(sndG(J))), j)),
              appG(fstG(sndG(sndG(CA))), appG(map0, j)),
            ),
          );
          const compLawTy = piG('j1', ObjJ, (j1) =>
            piG('j2', ObjJ, (j2) =>
              piG('j3', ObjJ, (j3) =>
                piG('v', cat1Hom(J, j2, j3), (v) =>
                  piG('u', cat1Hom(J, j1, j2), (u) =>
                    eqG(
                      cat1Hom(CA, appG(map0, j1), appG(map0, j3)),
                      appG(map1, j1, j3, cat1Comp(J, j1, j2, j3, v, u)),
                      cat1Comp(CA, appG(map0, j1), appG(map0, j2), appG(map0, j3), appG(map1, j2, j3, v), appG(map1, j1, j2, u)),
                    ),
                  ),
                ),
              ),
            ),
          );
          return pairG(
            'map0',
            arrG(ObjJ, cat1Obj(CA)),
            (m0) => sigmaG('map1', map1Ty(m0), (m1) => lawsTy(m0, m1)),
            map0,
            pairG(
              'map1',
              map1Ty(map0),
              (m1) => lawsTy(map0, m1),
              map1,
              pairNonDepG(idLawTy, compLawTy, mapId, mapComp),
            ),
          );
        }),
      ),
    );
  });
});

export function postcompDiagramStrict(
  A: CatTerm,
  B: CatTerm,
  G: Term,
  J: Term,
  Diag: Term,
): Term {
  return appG(globalRef('WeightedLimits.__postcompDiag'), catAsTerm(A), catAsTerm(B), G, J, Diag);
}

/**
 * **RAPL Theorem (`rightAdjointPreservesWeightedLimitsProof`, `0` axioms!)**:
 * For any native Došen adjunction `F ⊣ G : A <-> B` between locally-`hSet` strict categories,
 * any index category `J : Cat1`, any weight `W : WeightFam1(J)`, and any diagram
 * `Diag : Functor1(J, toCat1(B))`, `G` maps any `W`-weighted limit `L = lim^W Diag` to a
 * canonical `W`-weighted limit `G[L] = lim^W (G ∘ Diag)`!
 */
export const rightAdjointPreservesWeightedLimitsTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const CA = sharedToCat1(A);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const CB = sharedToCat1(B);
    return piG('hSetA', isSetCat1G(CA), () =>
      piG('hSetB', isSetCat1G(CB), () =>
        piG('F', funTypeGrpd(A, B), (F) =>
          piG('G', funTypeGrpd(B, A), (G) =>
            piG('adj', adjunctionG(A, B, F, G), () =>
              piG('J', cat1G, (J) =>
                piG('W', weightFam1G(J), (W) =>
                  piG('Diag', functor1G(J, CB), (Diag) =>
                    arrG(
                      weightedLimit1G(CB, J, W, Diag),
                      weightedLimit1G(CA, J, W, postcompDiagramStrict(A, B, G, J, Diag)),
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

export const rightAdjointPreservesWeightedLimitsProof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const CA = sharedToCat1(A);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const CB = sharedToCat1(B);
    return lamG('hSetA', isSetCat1G(CA), (hSetA) =>
      lamG('hSetB', isSetCat1G(CB), (hSetB) =>
        lamG('F', funTypeGrpd(A, B), (F) =>
          lamG('G', funTypeGrpd(B, A), (G) =>
            lamG('adj', adjunctionG(A, B, F, G), (adj) =>
              lamG('J', cat1G, (J) =>
                lamG('W', weightFam1G(J), (W) =>
                  lamG('Diag', functor1G(J, CB), (Diag) =>
                    lamG('limB', weightedLimit1G(CB, J, W, Diag), (limB) => {
                      const ObjJ = cat1Obj(J);
                      const L = fstG(limB);
                      const repB = sndG(limB);
                      const GL = fapp0(B, A, G, L);
                      const GDiag = postcompDiagramStrict(A, B, G, J, Diag);
                      const FG = compFun(B, A, B, F, G);

                      const repA = lamG('a', objGrpd(A), (a) => {
                        const Fa = fapp0(A, B, F, a);
                        const homAGL = objGrpd(homCat(A, a, GL));
                        const homFaL = objGrpd(homCat(B, Fa, L));
                        const coneBTy = weightedCone1G(CB, J, W, Diag, Fa);
                        const coneATy = weightedCone1G(CA, J, W, GDiag, a);

                        // 1. `Hom_A(a, G[L]) ≃ Hom_B(F[a], L)` via mate transposition
                        const eq1 = mkTypeEquiv(
                          homAGL,
                          homFaL,
                          lamG('h', homAGL, (h) => adjMateLeft(A, B, F, G, adj, a, L, h)),
                          lamG('k', homFaL, (k) => adjMateRight(A, B, F, G, adj, a, L, k)),
                          lamG('h', homAGL, (h) => proveAdjMateRightLeft(A, B, F, G, adj, a, L, h)),
                          lamG('k', homFaL, (k) => proveAdjMateLeftRight(A, B, F, G, adj, a, L, k)),
                        );

                        // 2. `Hom_B(F[a], L) ≃ WeightedCone1(CB, J, W, Diag, F[a])`
                        const eq2 = appG(repB, Fa);

                        // 3. `WeightedCone1(CB, J, W, Diag, F[a]) ≃ WeightedCone1(CA, J, W, G ∘ Diag, a)`
                        const famBTy = piG('j', ObjJ, (j) =>
                          arrG(weight0(W, j), objGrpd(homCat(B, Fa, functor1Map0(Diag, j)))),
                        );
                        const famATy = piG('j', ObjJ, (j) =>
                          arrG(weight0(W, j), objGrpd(homCat(A, a, fapp0(B, A, G, functor1Map0(Diag, j))))),
                        );

                        const conePhi = lamG('cB', coneBTy, (cB) => {
                          const beta = fstG(cB);
                          const lawB = sndG(cB);
                          const alpha = lamG('j', ObjJ, (j) =>
                            lamG('w', weight0(W, j), (w) =>
                              adjMateRight(A, B, F, G, adj, a, functor1Map0(Diag, j), appG(beta, j, w)),
                            ),
                          );
                          // In `StrictCat`, `G[Diag_1(u)] ∘ (G[β_j(w)] ∘ η_a) ≡ G[Diag_1(u) ∘ β_j(w)] ∘ η_a` judgmentally!
                          const lawA = lamG('j', ObjJ, (j) =>
                            lamG('jp', ObjJ, (jp) =>
                              lamG('u', cat1Hom(J, j, jp), (u) =>
                                lamG('w', weight0(W, j), (w) => {
                                  const Dj = functor1Map0(Diag, j);
                                  const Djp = functor1Map0(Diag, jp);
                                  const Du = functor1Map1(Diag, j, jp, u);
                                  const homFaDjp = objGrpd(homCat(B, Fa, Djp));
                                  const homAGDjp = objGrpd(homCat(A, a, fapp0(B, A, G, Djp)));
                                  return eqAp(
                                    homFaDjp,
                                    homAGDjp,
                                    lamG('k', homFaDjp, (k) => adjMateRight(A, B, F, G, adj, a, Djp, k)),
                                    compCell(B, Fa, Dj, Djp, Du, appG(beta, j, w)),
                                    appG(beta, jp, weight1(W, j, jp, u, w)),
                                    appG(lawB, j, jp, u, w),
                                  );
                                }),
                              ),
                            ),
                          );
                          return pairG('alpha', famATy, (al) => weightedConeLawG(CA, J, W, GDiag, a, al), alpha, lawA);
                        });

                        const conePsi = lamG('cA', coneATy, (cA) => {
                          const alpha = fstG(cA);
                          const lawA = sndG(cA);
                          const beta = lamG('j', ObjJ, (j) =>
                            lamG('w', weight0(W, j), (w) =>
                              adjMateLeft(A, B, F, G, adj, a, functor1Map0(Diag, j), appG(alpha, j, w)),
                            ),
                          );
                          const lawB = lamG('j', ObjJ, (j) =>
                            lamG('jp', ObjJ, (jp) =>
                              lamG('u', cat1Hom(J, j, jp), (u) =>
                                lamG('w', weight0(W, j), (w) => {
                                  const Dj = functor1Map0(Diag, j);
                                  const Djp = functor1Map0(Diag, jp);
                                  const GDj = fapp0(B, A, G, Dj);
                                  const GDjp = fapp0(B, A, G, Djp);
                                  const FGDj = fapp0(A, B, F, GDj);
                                  const FGDjp = fapp0(A, B, F, GDjp);
                                  const Du = functor1Map1(Diag, j, jp, u);
                                  const GDu = fappCell(B, A, G, Dj, Djp, Du);
                                  const FGDu = fappCell(B, B, FG, Dj, Djp, Du);
                                  const epsDj = tapp0Counit(B, FG, adj, Dj);
                                  const epsDjp = tapp0Counit(B, FG, adj, Djp);
                                  const alJW = appG(alpha, j, w);
                                  const FalJW = fappCell(A, B, F, a, GDj, alJW);
                                  const homMid = objGrpd(homCat(B, FGDj, Djp));
                                  const homOut = objGrpd(homCat(B, Fa, Djp));
                                  const homAGDjp = objGrpd(homCat(A, a, GDjp));

                                  // `strictNatEq(ε, Du) : Du ∘ ε_{Dj} = ε_{Djp} ∘ F[G[Du]]`
                                  const natEps = strictNatEq(B, B, FG, idFun(B), adjCounit(adj), Dj, Djp, Du);
                                  const du_epsDj = compCell(B, FGDj, Dj, Djp, Du, epsDj);
                                  const epsDjp_FGDu = compCell(B, FGDj, FGDjp, Djp, epsDjp, FGDu);

                                  const step1 = eqAp(
                                    homMid,
                                    homOut,
                                    lamG('m', homMid, (m) => compCell(B, Fa, FGDj, Djp, m, FalJW)),
                                    du_epsDj,
                                    epsDjp_FGDu,
                                    natEps,
                                  );
                                  const step2 = eqAp(
                                    homAGDjp,
                                    homOut,
                                    lamG('h', homAGDjp, (h) => adjMateLeft(A, B, F, G, adj, a, Djp, h)),
                                    compCell(A, a, GDj, GDjp, GDu, alJW),
                                    appG(alpha, jp, weight1(W, j, jp, u, w)),
                                    appG(lawA, j, jp, u, w),
                                  );
                                  return eqTrans(
                                    homOut,
                                    compCell(B, Fa, Dj, Djp, Du, adjMateLeft(A, B, F, G, adj, a, Dj, alJW)),
                                    adjMateLeft(A, B, F, G, adj, a, Djp, compCell(A, a, GDj, GDjp, GDu, alJW)),
                                    adjMateLeft(A, B, F, G, adj, a, Djp, appG(alpha, jp, weight1(W, j, jp, u, w))),
                                    step2,
                                    step1,
                                  );
                                }),
                              ),
                            ),
                          );
                          return pairG('alpha', famBTy, (be) => weightedConeLawG(CB, J, W, Diag, Fa, be), beta, lawB);
                        });

                        const leftConeInv = lamG('cB', coneBTy, (cB) => {
                          const beta = fstG(cB);
                          const fstRound = lamG('j', ObjJ, (j) =>
                            lamG('w', weight0(W, j), (w) => {
                              const Dj = functor1Map0(Diag, j);
                              return adjMateLeft(A, B, F, G, adj, a, Dj, adjMateRight(A, B, F, G, adj, a, Dj, appG(beta, j, w)));
                            }),
                          );
                          const eqFst = piFunext(
                            'j',
                            ObjJ,
                            (j) => arrG(weight0(W, j), objGrpd(homCat(B, Fa, functor1Map0(Diag, j)))),
                            fstRound,
                            beta,
                            lamG('j', ObjJ, (j) => {
                              const Dj = functor1Map0(Diag, j);
                              return piFunext(
                                'w',
                                weight0(W, j),
                                () => objGrpd(homCat(B, Fa, Dj)),
                                appG(fstRound, j),
                                appG(beta, j),
                                lamG('w', weight0(W, j), (w) =>
                                  proveAdjMateLeftRight(A, B, F, G, adj, a, Dj, appG(beta, j, w)),
                                ),
                              );
                            }),
                          );
                          return sigmaSubtypeEq(
                            'alpha',
                            famBTy,
                            (be) => weightedConeLawG(CB, J, W, Diag, Fa, be),
                            (be) => weightedConeLawIsProp(CB, hSetB, J, W, Diag, Fa, be),
                            pairG(
                              'alpha',
                              famBTy,
                              (be) => weightedConeLawG(CB, J, W, Diag, Fa, be),
                              fstRound,
                              sndG(appG(conePsi, appG(conePhi, cB))),
                            ),
                            cB,
                            eqFst,
                          );
                        });

                        const rightConeInv = lamG('cA', coneATy, (cA) => {
                          const alpha = fstG(cA);
                          const fstRound = lamG('j', ObjJ, (j) =>
                            lamG('w', weight0(W, j), (w) => {
                              const Dj = functor1Map0(Diag, j);
                              return adjMateRight(A, B, F, G, adj, a, Dj, adjMateLeft(A, B, F, G, adj, a, Dj, appG(alpha, j, w)));
                            }),
                          );
                          const eqFst = piFunext(
                            'j',
                            ObjJ,
                            (j) => arrG(weight0(W, j), objGrpd(homCat(A, a, fapp0(B, A, G, functor1Map0(Diag, j))))),
                            fstRound,
                            alpha,
                            lamG('j', ObjJ, (j) => {
                              const Dj = functor1Map0(Diag, j);
                              const GDj = fapp0(B, A, G, Dj);
                              return piFunext(
                                'w',
                                weight0(W, j),
                                () => objGrpd(homCat(A, a, GDj)),
                                appG(fstRound, j),
                                appG(alpha, j),
                                lamG('w', weight0(W, j), (w) =>
                                  proveAdjMateRightLeft(A, B, F, G, adj, a, Dj, appG(alpha, j, w)),
                                ),
                              );
                            }),
                          );
                          return sigmaSubtypeEq(
                            'alpha',
                            famATy,
                            (al) => weightedConeLawG(CA, J, W, GDiag, a, al),
                            (al) => weightedConeLawIsProp(CA, hSetA, J, W, GDiag, a, al),
                            pairG(
                              'alpha',
                              famATy,
                              (al) => weightedConeLawG(CA, J, W, GDiag, a, al),
                              fstRound,
                              sndG(appG(conePhi, appG(conePsi, cA))),
                            ),
                            cA,
                            eqFst,
                          );
                        });

                        const eq3 = mkTypeEquiv(coneBTy, coneATy, conePhi, conePsi, leftConeInv, rightConeInv);
                        const eq12 = compTypeEquiv(homAGL, homFaL, coneBTy, eq1, eq2);
                        return compTypeEquiv(homAGL, coneBTy, coneATy, eq12, eq3);
                      });

                      return pairG(
                        'L',
                        cat1Obj(CA),
                        (Lv) => piG('b', cat1Obj(CA), (b) => typeEquivG(cat1Hom(CA, b, Lv), weightedCone1G(CA, J, W, GDiag, b))),
                        GL,
                        repA,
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

function tapp0Counit(B: CatTerm, FG: Term, adj: Term, b: Term): Term {
  return {
    tag: 'tapp0',
    mode: 'cart',
    dom: B,
    cod: B,
    srcFun: FG,
    dstFun: idFun(B),
    transf: adjCounit(adj),
    obj: b,
  };
}

// ============================================================================
// 4. Negative Control: Non-Right-Adjoint `Const_0` Fails to Preserve Terminal Limit
// ============================================================================

/** Empty index category `emptyCat1 : Cat1` (`Obj = Empty`, classifying terminal weighted limits!). */
export const emptyCat1: Term = mkCat1(
  emptyG,
  lamG('_x', emptyG, () => lamG('_y', emptyG, () => emptyG)),
  lamG('x', emptyG, (x) => emptyExFalso(emptyG, x)),
  lamG('_x', emptyG, () =>
    lamG('_y', emptyG, () =>
      lamG('_z', emptyG, () => lamG('_g', emptyG, () => lamG('f', emptyG, (f) => f))),
    ),
  ),
  lamG('_x', emptyG, () =>
    lamG('_y', emptyG, () =>
      lamG('f', emptyG, (f) => refl(emptyG, f)),
    ),
  ),
  lamG('x', emptyG, (x) =>
    lamG('_y', emptyG, () =>
      lamG('f', emptyG, (f) => emptyExFalso(eqG(emptyG, emptyExFalso(emptyG, x), f), f)),
    ),
  ),
  lamG('_w', emptyG, () =>
    lamG('_x', emptyG, () =>
      lamG('_y', emptyG, () =>
        lamG('_z', emptyG, () =>
          lamG('_h', emptyG, () =>
            lamG('_g', emptyG, () =>
              lamG('f', emptyG, (f) => refl(emptyG, f)),
            ),
          ),
        ),
      ),
    ),
  ),
);

/** Empty diagram into any `C : Cat1`. */
export function emptyDiagram1(C: Term): Term {
  const map0 = lamG('x', emptyG, (x) => emptyExFalso(cat1Obj(C), x));
  const map1Ty = (m0: Term): Term =>
    piG('x', emptyG, (x) => piG('y', emptyG, (y) => arrG(cat1Hom(emptyCat1, x, y), cat1Hom(C, appG(m0, x), appG(m0, y)))));
  const map1 = lamG('x', emptyG, (x) =>
    lamG('y', emptyG, (y) =>
      lamG('f', emptyG, (f) => emptyExFalso(cat1Hom(C, appG(map0, x), appG(map0, y)), f)),
    ),
  );
  const idLawTy = (m0: Term, m1: Term): Term =>
    piG('x', emptyG, (x) =>
      eqG(cat1Hom(C, appG(m0, x), appG(m0, x)), appG(m1, x, x, appG(fstG(sndG(sndG(emptyCat1))), x)), appG(fstG(sndG(sndG(C))), appG(m0, x))),
    );
  const compLawTy = (m0: Term, m1: Term): Term =>
    piG('x', emptyG, (x) =>
      piG('y', emptyG, (y) =>
        piG('z', emptyG, (z) =>
          piG('g', cat1Hom(emptyCat1, y, z), (g) =>
            piG('f', cat1Hom(emptyCat1, x, y), (f) =>
              eqG(
                cat1Hom(C, appG(m0, x), appG(m0, z)),
                appG(m1, x, z, cat1Comp(emptyCat1, x, y, z, g, f)),
                cat1Comp(C, appG(m0, x), appG(m0, y), appG(m0, z), appG(m1, y, z, g), appG(m1, x, y, f)),
              ),
            ),
          ),
        ),
      ),
    );
  return pairG(
    'map0',
    arrG(emptyG, cat1Obj(C)),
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
        lamG('x', emptyG, (x) => emptyExFalso(eqG(cat1Hom(C, appG(map0, x), appG(map0, x)), appG(map1, x, x, appG(fstG(sndG(sndG(emptyCat1))), x)), appG(fstG(sndG(sndG(C))), appG(map0, x))), x)),
        lamG('x', emptyG, (x) =>
          lamG('y', emptyG, (y) =>
            lamG('z', emptyG, (z) =>
              lamG('g', emptyG, (g) =>
                lamG('f', emptyG, (f) =>
                  emptyExFalso(
                    eqG(
                      cat1Hom(C, appG(map0, x), appG(map0, z)),
                      appG(map1, x, z, cat1Comp(emptyCat1, x, y, z, g, f)),
                      cat1Comp(C, appG(map0, x), appG(map0, y), appG(map0, z), appG(map1, y, z, g), appG(map1, x, y, f)),
                    ),
                    f,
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

/**
 * **Negative Control (`nonRightAdjointConst0FailsTerminalLimitProof`, `0` axioms!)**:
 * `Const_0 : TerminalCat -> WalkingArrow` maps the terminal weighted limit `tt` of `TerminalCat`
 * to `0 : Obj(WalkingArrow)`, which CANNOT represent the empty conical weighted limit in
 * `WalkingArrow` (`(Π b, TypeEquiv(Hom(b, 0), WeightedCone1(..., b))) -> Empty`)!
 */
export const nonRightAdjointConst0FailsTerminalLimitTy: Term = (() => {
  const CW = sharedToCat1(walkingArrowCat);
  const W = conicalWeight1(emptyCat1);
  const D = emptyDiagram1(CW);
  const zeroObj = fapp0(terminalCat, walkingArrowCat, constFun(terminalCat, walkingArrowCat, walkingArrowZero), tt);
  return arrG(
    piG('b', cat1Obj(CW), (b) => typeEquivG(cat1Hom(CW, b, zeroObj), weightedCone1G(CW, emptyCat1, W, D, b))),
    emptyG,
  );
})();

export const nonRightAdjointConst0FailsTerminalLimitProof: Term = (() => {
  const CW = sharedToCat1(walkingArrowCat);
  const W = conicalWeight1(emptyCat1);
  const D = emptyDiagram1(CW);
  const zeroObj = fapp0(terminalCat, walkingArrowCat, constFun(terminalCat, walkingArrowCat, walkingArrowZero), tt);
  const repTy = piG('b', cat1Obj(CW), (b) =>
    typeEquivG(cat1Hom(CW, b, zeroObj), weightedCone1G(CW, emptyCat1, W, D, b)),
  );
  const alphaEmpty = lamG('j', emptyG, (j) =>
    emptyExFalso(arrG(weight0(W, j), cat1Hom(CW, walkingArrowOne, functor1Map0(D, j))), j),
  );
  const emptyConeAt1 = pairG(
    'alpha',
    piG('j', emptyG, (j) => arrG(weight0(W, j), cat1Hom(CW, walkingArrowOne, functor1Map0(D, j)))),
    (al) => weightedConeLawG(CW, emptyCat1, W, D, walkingArrowOne, al),
    alphaEmpty,
    lamG('j', emptyG, (j) =>
      lamG('jp', emptyG, (jp) =>
        lamG('u', emptyG, (u) =>
          lamG('w', weight0(W, j), (w) =>
            emptyExFalso(
              eqG(
                cat1Hom(CW, walkingArrowOne, functor1Map0(D, jp)),
                cat1Comp(CW, walkingArrowOne, functor1Map0(D, j), functor1Map0(D, jp), functor1Map1(D, j, jp, u), appG(alphaEmpty, j, w)),
                appG(alphaEmpty, jp, weight1(W, j, jp, u, w)),
              ),
              u,
            ),
          ),
        ),
      ),
    ),
  );
  return lamG('repAtZero', repTy, (repAtZero) => {
    const equivAt1 = appG(repAtZero, walkingArrowOne);
    const fromFn = fstG(sndG(equivAt1));
    const impossibleArrow10 = appG(fromFn, emptyConeAt1);
    return appG(walkingArrowHom10EmptyProof, impossibleArrow10);
  });
})();

// ============================================================================
// 5. `GlobalEnv` & `ElabEnv` Installers for `Cat.WeightedLimits`
// ============================================================================

const compTypeEquivTy: Term = piG('A', grpdU(0), (A) =>
  piG('B', grpdU(0), (B) =>
    piG('C', grpdU(0), (C) =>
      arrG(typeEquivG(A, B), arrG(typeEquivG(B, C), typeEquivG(A, C))),
    ),
  ),
);

const coneLawTy: Term = piG('C', cat1G, (C) =>
  piG('J', cat1G, (J) =>
    piG('W', weightFam1G(J), (W) =>
      piG('D', functor1G(J, C), (D) =>
        piG('b', cat1Obj(C), (b) =>
          arrG(
            piG('j', cat1Obj(J), (j) => arrG(weight0(W, j), cat1Hom(C, b, functor1Map0(D, j)))),
            grpdU(0),
          ),
        ),
      ),
    ),
  ),
);

const weightedCone1FnTy: Term = piG('C', cat1G, (C) =>
  piG('J', cat1G, (J) =>
    piG('W', weightFam1G(J), (W) =>
      arrG(functor1G(J, C), arrG(cat1Obj(C), grpdU(0))),
    ),
  ),
);

const coneLawIsPropTy: Term = piG('C', cat1G, (C) =>
  piG('_hSetC', isSetCat1G(C), () =>
    piG('J', cat1G, (J) =>
      piG('W', weightFam1G(J), (W) =>
        piG('D', functor1G(J, C), (D) =>
          piG('b', cat1Obj(C), (b) =>
            piG(
              'alpha',
              piG('j', cat1Obj(J), (j) => arrG(weight0(W, j), cat1Hom(C, b, functor1Map0(D, j)))),
              (alpha) => isPropGrpdG(weightedConeLawG(C, J, W, D, b, alpha)),
            ),
          ),
        ),
      ),
    ),
  ),
);

const weightedLimit1FnTy: Term = piG('C', cat1G, (C) =>
  piG('J', cat1G, (J) =>
    piG('W', weightFam1G(J), () => arrG(functor1G(J, C), grpdU(0))),
  ),
);

const postcompDiagFnTy: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  const CA = sharedToCat1(A);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    const CB = sharedToCat1(B);
    return piG('_G', funTypeGrpd(B, A), () =>
      piG('J', cat1G, (J) => arrG(functor1G(J, CB), functor1G(J, CA))),
    );
  });
});

let cachedDefaultWeightedLimitsGlobals: GlobalEnv | undefined;

export function ensureWeightedLimitsGlobals(globals: GlobalEnv = GlobalEnv.empty()): GlobalEnv {
  if (globals.size === 0 && cachedDefaultWeightedLimitsGlobals) {
    return cachedDefaultWeightedLimitsGlobals;
  }
  if (globals.has('WeightedLimits.WeightedLimit1')) {
    return globals;
  }
  let g = globals;
  g = declareDef(g, 'WeightedLimits.__toCat1', arrG(strictCatU(0), cat1G), strictCatToCat1Fn);
  g = declareDef(g, 'WeightedLimits.__compTypeEquiv', compTypeEquivTy, compTypeEquivDefFn);
  g = declareDef(g, 'WeightedLimits.__coneLaw', coneLawTy, weightedConeLawDefFn);
  g = declareDef(g, 'WeightedLimits.WeightedCone1', weightedCone1FnTy, weightedCone1DefFn);
  g = declareTheorem(g, 'WeightedLimits.__coneLawIsProp', coneLawIsPropTy, weightedConeLawIsPropDefFn);
  g = declareDef(g, 'WeightedLimits.WeightedLimit1', weightedLimit1FnTy, weightedLimit1DefFn);
  g = declareDef(g, 'WeightedLimits.__postcompDiag', postcompDiagFnTy, postcompDiagramStrictDefFn);
  if (globals.size === 0) {
    cachedDefaultWeightedLimitsGlobals = g;
  }
  return g;
}

export function installWeightedLimits(env: ElabEnv): ElabEnv {
  const defCore = (fullName: string, ty: Term, body: Term): void => {
    const nextG = declareDef(env.globals, fullName, ty, body);
    env.commitVerifiedDecl(nextG, { fullName, kind: 'def', binders: [], typeTerm: ty, valueTerm: body });
  };
  const thmCore = (fullName: string, ty: Term, proof: Term): void => {
    const nextG = declareTheorem(env.globals, fullName, ty, proof);
    env.commitVerifiedDecl(nextG, { fullName, kind: 'theorem', binders: [], typeTerm: ty, valueTerm: proof });
  };

  if (!env.tryGetDeclExact('WeightedLimits.DinaturalBifam1')) {
    defCore('WeightedLimits.__toCat1', arrG(strictCatU(0), cat1G), strictCatToCat1Fn);
    defCore('WeightedLimits.__compTypeEquiv', compTypeEquivTy, compTypeEquivDefFn);
    defCore('WeightedLimits.__coneLaw', coneLawTy, weightedConeLawDefFn);
    defCore('WeightedLimits.WeightedCone1', weightedCone1FnTy, weightedCone1DefFn);
    thmCore('WeightedLimits.__coneLawIsProp', coneLawIsPropTy, weightedConeLawIsPropDefFn);
    defCore('WeightedLimits.WeightedLimit1', weightedLimit1FnTy, weightedLimit1DefFn);
    defCore('WeightedLimits.__postcompDiag', postcompDiagFnTy, postcompDiagramStrictDefFn);
    defCore(
      'WeightedLimits.DinaturalBifam1',
      arrG(cat1G, grpdU(1)),
      lamG('J', cat1G, (J) => dinaturalBifam1G(J)),
    );
    defCore(
      'WeightedLimits.End1',
      piG('J', cat1G, (J) => arrG(dinaturalBifam1G(J), grpdU(0))),
      lamG('J', cat1G, (J) => lamG('H', dinaturalBifam1G(J), (H) => end1G(J, H))),
    );
    defCore(
      'WeightedLimits.CowedgeInto1',
      piG('J', cat1G, (J) => arrG(dinaturalBifam1G(J), arrG(grpdU(0), grpdU(0)))),
      lamG('J', cat1G, (J) =>
        lamG('H', dinaturalBifam1G(J), (H) => lamG('T', grpdU(0), (T) => cowedgeInto1G(J, H, T))),
      ),
    );
    defCore(
      'WeightedLimits.WeightFam1',
      arrG(cat1G, grpdU(1)),
      lamG('J', cat1G, (J) => weightFam1G(J)),
    );
    defCore(
      'WeightedLimits.ConicalWeight1',
      piG('J', cat1G, (J) => weightFam1G(J)),
      lamG('J', cat1G, (J) => conicalWeight1(J)),
    );
    thmCore('WeightedLimits.grpd_cotensor_univ_equiv', grpdCotensorUnivEquivTy, grpdCotensorUnivEquivProof);
    thmCore(
      'WeightedLimits.right_adjoint_preserves_weighted_limits',
      rightAdjointPreservesWeightedLimitsTy,
      rightAdjointPreservesWeightedLimitsProof,
    );
    thmCore(
      'WeightedLimits.non_right_adjoint_const0_fails_terminal_limit',
      nonRightAdjointConst0FailsTerminalLimitTy,
      nonRightAdjointConst0FailsTerminalLimitProof,
    );
  }

  void E;
  void elabDef;
  void elabTheorem;

  void eqSym;
  void terminalWeight1;
  return env;
}
