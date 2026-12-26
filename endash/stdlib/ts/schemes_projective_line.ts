/**
 * Phase G5 Standard Library: Commutative Rings (`CommRing1`), Uniqueness of Units
 * (`isUnitElemIsPropProof`), Principal Zariski Invertibility Sieves (`D_U(f)`),
 * Chapter 24 Universal Polynomial (`PolyUniv`) & Localization (`LocUniv`) Algebras +
 * Universal Laurent Transition Equivalence, Concrete Laurent Series/Polynomials,
 * Projective Line Global Regular Functions (`O(P^1_R) ≃ R` vs `O(A^1_{F_2}) ≄ F_2`),
 * and `.en` Tactic `cas_cech_p1` (`endash/src/stdlib/schemes_projective_line.ts`).
 *
 * Strict Isolation & Soundness Discipline:
 *   - `0 LOC` added to the trusted kernel TCB.
 *   - `0` axioms (`axiomsUsed.size === 0` across every theorem!).
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolElim,
  boolFalse as falseTerm,
  boolG,
  boolTrue as trueTerm,
  catAsTerm,
  catVar,
  compCell,
  cons,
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
  homCat,
  inl,
  inr,
  lamG,
  listElim,
  listG,
  listLit,
  natElim,
  natG,
  natLit,
  nil,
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
  succ,
  sumElim,
  sumG,
  tt,
  unitG,
  zero,
} from '../../prebuilt/types/builders';
import {
  computeAndCertifyP1TwistingCohomologyF2,
  computeAndCertifyP1TwistingCohomologyQ,
} from '../../prebuilt/types/cas/localization_cech';
import {
  F2FieldReifySpec,
  RatFieldReifySpec,
  ratBoxCarrierG,
  reifyMatrix,
  trySolveBasisChangeGoalWithSpec,
} from '../../prebuilt/types/cas/reify_proofs';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { EndashElabError } from '../../prebuilt/types/elab/elab_ast';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { ProofState, T } from '../../prebuilt/types/elab/tactics';
import { isSetGrpdG, mkInverseData, inverseDataG } from './equiv';
import {
  f2PolyCarrierG,
  f2PolyMulFn,
  f2PolyOneTerm,
  f2PolyXTerm,
  f2PolyZeroTerm,
  formalMatrixTy,
  intCarrierG,
  intNegFn,
  natAddFn,
} from './presented_modules_bridge';
import { ensureSheafGlobals, mkSieve, sieveG } from './sites_and_sheafification';
import { eqInSetIsProp, isPropGrpdG, piOfPropIsProp, sigmaSubtypeEq } from './weighted_limits';

// ============================================================================
// 0. Product Equality, `IsPropGrpd` Closure, & Constructive Hedberg `IsSetGrpd(Bool)`
// ============================================================================

export function prodEq(
  A: Term,
  B: Term,
  p1: Term,
  p2: Term,
  eqFst: Term,
  eqSnd: Term,
): Term {
  const AB = prodG(A, B);
  const mid = pairNonDepG(A, B, fstG(p2), sndG(p1));
  const step1 = eqAp(
    A,
    AB,
    lamG('a', A, (a) => pairNonDepG(A, B, a, sndG(p1))),
    fstG(p1),
    fstG(p2),
    eqFst,
  );
  const step2 = eqAp(
    B,
    AB,
    lamG('b', B, (b) => pairNonDepG(A, B, fstG(p2), b)),
    sndG(p1),
    sndG(p2),
    eqSnd,
  );
  return eqTrans(AB, p1, mid, p2, step2, step1);
}

export function prodOfPropIsProp(
  P: Term,
  Q: Term,
  hPropP: Term,
  hPropQ: Term,
): Term {
  const PQ = prodG(P, Q);
  return lamG('x', PQ, (x) =>
    lamG('y', PQ, (y) =>
      prodEq(
        P,
        Q,
        x,
        y,
        appG(hPropP, fstG(x), fstG(y)),
        appG(hPropQ, sndG(x), sndG(y)),
      ),
    ),
  );
}

/** Observational equality code on `Bool`: `Unit` on diagonal, `Empty` off diagonal. */
function boolEqCode(x: Term, y: Term): Term {
  return boolElim(
    'bx',
    () => grpdU(0),
    boolElim('by0', () => grpdU(0), unitG, emptyG, y),
    boolElim('by1', () => grpdU(0), emptyG, unitG, y),
    x,
  );
}

function boolEncodeEq(x: Term, y: Term, p: Term): Term {
  const reflCode = boolElim('b', (b) => boolEqCode(b, b), tt, tt, x);
  return eqJ(boolG, x, ['z', '_q'], (z) => boolEqCode(x, z), reflCode, y, p);
}

function boolDecodeEq(x: Term, y: Term, c: Term): Term {
  return appG(
    boolElim(
      'bx',
      (bx) => piG('vy', boolG, (vy) => arrG(boolEqCode(bx, vy), eqG(boolG, bx, vy))),
      lamG('vy', boolG, (vy) =>
        boolElim(
          'by0',
          (by0) => arrG(boolEqCode(falseTerm, by0), eqG(boolG, falseTerm, by0)),
          lamG('_u', unitG, () => refl(boolG, falseTerm)),
          lamG('e', emptyG, (e) => emptyExFalso(eqG(boolG, falseTerm, trueTerm), e)),
          vy,
        ),
      ),
      lamG('vy', boolG, (vy) =>
        boolElim(
          'by1',
          (by1) => arrG(boolEqCode(trueTerm, by1), eqG(boolG, trueTerm, by1)),
          lamG('e', emptyG, (e) => emptyExFalso(eqG(boolG, trueTerm, falseTerm), e)),
          lamG('_u', unitG, () => refl(boolG, trueTerm)),
          vy,
        ),
      ),
      x,
    ),
    y,
    c,
  );
}

/**
 * Constructive Hedberg Theorem for `Bool`: `boolIsSetProof : IsSetGrpd(Bool)` (`0` axioms!).
 */
export const boolIsSetTy: Term = isSetGrpdG(boolG);

export const boolIsSetProof: Term = lamG('x', boolG, (x) =>
  lamG('y', boolG, (y) =>
    lamG('p', eqG(boolG, x, y), (p) =>
      lamG('q', eqG(boolG, x, y), (q) => {
        const nu = (vx: Term, vy: Term, r: Term): Term =>
          boolDecodeEq(vx, vy, boolEncodeEq(vx, vy, r));
        const cap = (vx: Term, vy: Term, r: Term): Term =>
          eqTrans(
            boolG,
            vx,
            vx,
            vy,
            nu(vx, vy, r),
            eqSym(boolG, vx, vx, nu(vx, vx, refl(boolG, vx))),
          );
        const capId = (r: Term): Term => {
          const baseRefl = boolElim(
            'bx',
            (bx) => eqG(eqG(boolG, bx, bx), cap(bx, bx, refl(boolG, bx)), refl(boolG, bx)),
            refl(eqG(boolG, falseTerm, falseTerm), refl(boolG, falseTerm)),
            refl(eqG(boolG, trueTerm, trueTerm), refl(boolG, trueTerm)),
            x,
          );
          return eqJ(
            boolG,
            x,
            ['z', 'rz'],
            (z, rz) => eqG(eqG(boolG, x, z), cap(x, z, rz), rz),
            baseRefl,
            y,
            r,
          );
        };
        // `nu(x, y, p) = nu(x, y, q)` holds by `refl` on `(false, false)` & `(true, true)` (by `Unit` η!)
        const nuConst = appG(
          boolElim(
            'bx',
            (bx) =>
              piG('vy', boolG, (vy) =>
                piG('rp', eqG(boolG, bx, vy), (rp) =>
                  piG('rq', eqG(boolG, bx, vy), (rq) =>
                    eqG(eqG(boolG, bx, vy), nu(bx, vy, rp), nu(bx, vy, rq)),
                  ),
                ),
              ),
            lamG('vy', boolG, (vy) =>
              boolElim(
                'by0',
                (by0) =>
                  piG('rp', eqG(boolG, falseTerm, by0), (rp) =>
                    piG('rq', eqG(boolG, falseTerm, by0), (rq) =>
                      eqG(eqG(boolG, falseTerm, by0), nu(falseTerm, by0, rp), nu(falseTerm, by0, rq)),
                    ),
                  ),
                lamG('_rp', eqG(boolG, falseTerm, falseTerm), () =>
                  lamG('_rq', eqG(boolG, falseTerm, falseTerm), () =>
                    refl(eqG(boolG, falseTerm, falseTerm), refl(boolG, falseTerm)),
                  ),
                ),
                lamG('rp', eqG(boolG, falseTerm, trueTerm), (rp) =>
                  lamG('rq', eqG(boolG, falseTerm, trueTerm), (rq) =>
                    emptyExFalso(
                      eqG(
                        eqG(boolG, falseTerm, trueTerm),
                        nu(falseTerm, trueTerm, rp),
                        nu(falseTerm, trueTerm, rq),
                      ),
                      boolEncodeEq(falseTerm, trueTerm, rp),
                    ),
                  ),
                ),
                vy,
              ),
            ),
            lamG('vy', boolG, (vy) =>
              boolElim(
                'by1',
                (by1) =>
                  piG('rp', eqG(boolG, trueTerm, by1), (rp) =>
                    piG('rq', eqG(boolG, trueTerm, by1), (rq) =>
                      eqG(eqG(boolG, trueTerm, by1), nu(trueTerm, by1, rp), nu(trueTerm, by1, rq)),
                    ),
                  ),
                lamG('rp', eqG(boolG, trueTerm, falseTerm), (rp) =>
                  lamG('rq', eqG(boolG, trueTerm, falseTerm), (rq) =>
                    emptyExFalso(
                      eqG(
                        eqG(boolG, trueTerm, falseTerm),
                        nu(trueTerm, falseTerm, rp),
                        nu(trueTerm, falseTerm, rq),
                      ),
                      boolEncodeEq(trueTerm, falseTerm, rp),
                    ),
                  ),
                ),
                lamG('_rp', eqG(boolG, trueTerm, trueTerm), () =>
                  lamG('_rq', eqG(boolG, trueTerm, trueTerm), () =>
                    refl(eqG(boolG, trueTerm, trueTerm), refl(boolG, trueTerm)),
                  ),
                ),
                vy,
              ),
            ),
            x,
          ),
          y,
          p,
          q,
        );
        const capEq = eqAp(
          eqG(boolG, x, y),
          eqG(boolG, x, y),
          lamG('w', eqG(boolG, x, y), (w) =>
            eqTrans(boolG, x, x, y, w, eqSym(boolG, x, x, nu(x, x, refl(boolG, x)))),
          ),
          nu(x, y, p),
          nu(x, y, q),
          nuConst,
        );
        return eqTrans(
          eqG(boolG, x, y),
          p,
          cap(x, y, q),
          q,
          capId(q),
          eqTrans(
            eqG(boolG, x, y),
            p,
            cap(x, y, p),
            cap(x, y, q),
            capEq,
            eqSym(eqG(boolG, x, y), cap(x, y, p), p, capId(p)),
          ),
        );
      }),
    ),
  ),
);

// ============================================================================
// 1. `CommRing1`, `RingHom1`, `IsUnitElem`, & Principal Zariski Sieves `D_U(f)`
// ============================================================================

/**
 * `CommRing1 : Grpd 1`:
 *   `Σ (C : Grpd 0),`
 *   `  Σ (ops : C × (C × ((C -> C -> C) × ((C -> C -> C) × (C -> C))))),`
 *   `    IsSetGrpd(C) × CommRingLaws(C, ops)`
 * For Zariski sieves & multiplicative inverse uniqueness, `CommRingLaws` packs:
 *   `mulAssoc : Π x y z, (x * y) * z = x * (y * z)`
 *   `mulComm  : Π x y, x * y = y * x`
 *   `mulOneL  : Π x, 1 * x = x`
 *   `addAssoc : Π x y z, (x + y) + z = x + (y + z)`
 *   `addZeroL : Π x, 0 + x = x`
 *   `addNegL  : Π x, (-x) + x = 0`
 *   `distribL : Π x y z, x * (y + z) = (x * y) + (x * z)`
 */
export function commRingOpsTy(C: Term): Term {
  const bin = arrG(C, arrG(C, C));
  const un = arrG(C, C);
  return prodG(C, prodG(C, prodG(bin, prodG(bin, un))));
}

export const ringZeroOp = (ops: Term): Term => fstG(ops);
export const ringOneOp = (ops: Term): Term => fstG(sndG(ops));
export const ringAddOp = (ops: Term): Term => fstG(sndG(sndG(ops)));
export const ringMulOp = (ops: Term): Term => fstG(sndG(sndG(sndG(ops))));
export const ringNegOp = (ops: Term): Term => sndG(sndG(sndG(sndG(ops))));

export function commRingLawsTy(C: Term, ops: Term): Term {
  const z0 = ringZeroOp(ops);
  const u1 = ringOneOp(ops);
  const add = (a: Term, b: Term): Term => appG(ringAddOp(ops), a, b);
  const mul = (a: Term, b: Term): Term => appG(ringMulOp(ops), a, b);
  const neg = (a: Term): Term => appG(ringNegOp(ops), a);
  return prodG(
    piG('x', C, (x) =>
      piG('y', C, (y) => piG('z', C, (z) => eqG(C, mul(mul(x, y), z), mul(x, mul(y, z))))),
    ),
    prodG(
      piG('x', C, (x) => piG('y', C, (y) => eqG(C, mul(x, y), mul(y, x)))),
      prodG(
        piG('x', C, (x) => eqG(C, mul(u1, x), x)),
        prodG(
          piG('x', C, (x) =>
            piG('y', C, (y) => piG('z', C, (z) => eqG(C, add(add(x, y), z), add(x, add(y, z))))),
          ),
          prodG(
            piG('x', C, (x) => eqG(C, add(z0, x), x)),
            prodG(
              piG('x', C, (x) => eqG(C, add(neg(x), x), z0)),
              piG('x', C, (x) =>
                piG('y', C, (y) =>
                  piG('z', C, (z) => eqG(C, mul(x, add(y, z)), add(mul(x, y), mul(x, z)))),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

export const commRing1InlineG: Term = sigmaG('C', grpdU(0), (C) =>
  sigmaG('ops', commRingOpsTy(C), (ops) => prodG(isSetGrpdG(C), commRingLawsTy(C, ops))),
);

export const commRing1G = (): Term => globalRef('Geometry.CommRing1');

export const commRingCarrier = (R: Term): Term => fstG(R);
export const commRingOps = (R: Term): Term => fstG(sndG(R));
export const commRingHSet = (R: Term): Term => fstG(sndG(sndG(R)));
export const commRingLaws = (R: Term): Term => sndG(sndG(sndG(R)));
export const commRingZero = (R: Term): Term => ringZeroOp(commRingOps(R));
export const commRingOne = (R: Term): Term => ringOneOp(commRingOps(R));
export const commRingAdd = (R: Term, a: Term, b: Term): Term =>
  appG(ringAddOp(commRingOps(R)), a, b);
export const commRingMul = (R: Term, a: Term, b: Term): Term =>
  appG(ringMulOp(commRingOps(R)), a, b);
export const commRingMulAssoc = (R: Term): Term => fstG(commRingLaws(R));
export const commRingMulComm = (R: Term): Term => fstG(sndG(commRingLaws(R)));
export const commRingMulOneL = (R: Term): Term => fstG(sndG(sndG(commRingLaws(R))));

/** `IsUnitElem(R, f) := Σ (g : Carrier R), f * g = 1_R`. */
export function isUnitElemInlineG(R: Term, f: Term): Term {
  const C = commRingCarrier(R);
  return sigmaG('g', C, (g) => eqG(C, commRingMul(R, f, g), commRingOne(R)));
}

export const isUnitElemDefFn: Term = lamG('R', commRing1InlineG, (R) =>
  lamG('f', commRingCarrier(R), (f) => isUnitElemInlineG(R, f)),
);

export function isUnitElemG(R: Term, f: Term): Term {
  return appG(globalRef('Geometry.IsUnitElem'), R, f);
}

/**
 * **Uniqueness of Multiplicative Inverses (`isUnitElemIsPropProof`, `0` axioms!)**:
 * In any `R : CommRing1`, `IsUnitElem(R, f)` is `IsPropGrpd`, so invertibility sieves
 * `D_R(f)` are genuine `Sheaf.Sieve` subfunctors without propositional truncation!
 */
export const isUnitElemIsPropTy: Term = piG('R', commRing1G(), (R) =>
  piG('f', commRingCarrier(R), (f) => isPropGrpdG(isUnitElemG(R, f))),
);

export const isUnitElemIsPropProof: Term = lamG('R', commRing1G(), (R) =>
  lamG('f', commRingCarrier(R), (f) => {
    const C = commRingCarrier(R);
    const u1 = commRingOne(R);
    const mul = (a: Term, b: Term): Term => commRingMul(R, a, b);
    const assoc = commRingMulAssoc(R);
    const comm = commRingMulComm(R);
    const oneL = commRingMulOneL(R);
    const unitTy = isUnitElemInlineG(R, f);

    return lamG('u', unitTy, (u) =>
      lamG('v', unitTy, (v) => {
        const g1 = fstG(u);
        const p1 = sndG(u); // `f * g1 = 1`
        const g2 = fstG(v);
        const p2 = sndG(v); // `f * g2 = 1`

        // `g1 * 1 = 1 * g1 = g1`
        const mulOneR_g1 = eqTrans(
          C,
          mul(g1, u1),
          mul(u1, g1),
          g1,
          appG(oneL, g1),
          appG(comm, g1, u1),
        );
        // `g1 = g1 * 1 = g1 * (f * g2)`
        const s1 = eqTrans(
          C,
          g1,
          mul(g1, u1),
          mul(g1, mul(f, g2)),
          eqAp(
            C,
            C,
            lamG('w', C, (w) => mul(g1, w)),
            u1,
            mul(f, g2),
            eqSym(C, mul(f, g2), u1, p2),
          ),
          eqSym(C, mul(g1, u1), g1, mulOneR_g1),
        );
        // `g1 * (f * g2) = (g1 * f) * g2 = (f * g1) * g2 = 1 * g2 = g2`
        const s2 = eqSym(C, mul(mul(g1, f), g2), mul(g1, mul(f, g2)), appG(assoc, g1, f, g2));
        const s3 = eqAp(
          C,
          C,
          lamG('w', C, (w) => mul(w, g2)),
          mul(g1, f),
          mul(f, g1),
          appG(comm, g1, f),
        );
        const s4 = eqAp(
          C,
          C,
          lamG('w', C, (w) => mul(w, g2)),
          mul(f, g1),
          u1,
          p1,
        );
        const s5 = appG(oneL, g2);

        const chain25 = eqTrans(
          C,
          mul(g1, mul(f, g2)),
          mul(u1, g2),
          g2,
          s5,
          eqTrans(
            C,
            mul(g1, mul(f, g2)),
            mul(mul(f, g1), g2),
            mul(u1, g2),
            s4,
            eqTrans(C, mul(g1, mul(f, g2)), mul(mul(g1, f), g2), mul(mul(f, g1), g2), s3, s2),
          ),
        );
        const g1EqG2 = eqTrans(C, g1, mul(g1, mul(f, g2)), g2, chain25, s1);

        return sigmaSubtypeEq(
          'g',
          C,
          (g) => eqG(C, mul(f, g), u1),
          (g) => eqInSetIsProp(C, commRingHSet(R), mul(f, g), u1),
          u,
          v,
          g1EqG2,
        );
      }),
    );
  }),
);

/** `RingHom1(R, S)` := `Σ (φ : C_R -> C_S), (φ(1_R) = 1_S) × (Π x y, φ(x * y) = φ(x) * φ(y)) × (Π x y, φ(x + y) = φ(x) + φ(y))`. */
export function ringHom1InlineG(R: Term, S: Term): Term {
  const CR = commRingCarrier(R);
  const CS = commRingCarrier(S);
  return sigmaG('phi', arrG(CR, CS), (phi) =>
    prodG(
      eqG(CS, appG(phi, commRingOne(R)), commRingOne(S)),
      prodG(
        piG('x', CR, (x) =>
          piG('y', CR, (y) =>
            eqG(CS, appG(phi, commRingMul(R, x, y)), commRingMul(S, appG(phi, x), appG(phi, y))),
          ),
        ),
        piG('x', CR, (x) =>
          piG('y', CR, (y) =>
            eqG(CS, appG(phi, commRingAdd(R, x, y)), commRingAdd(S, appG(phi, x), appG(phi, y))),
          ),
        ),
      ),
    ),
  );
}

export const ringHom1DefFn: Term = lamG('R', commRing1G(), (R) =>
  lamG('S', commRing1G(), (S) => ringHom1InlineG(R, S)),
);

export function ringHom1G(R: Term, S: Term): Term {
  return appG(globalRef('Geometry.RingHom1'), R, S);
}

/** Ring homomorphisms preserve units (`ringHomPreservesUnitProof`, `0` axioms!): `IsUnitElem(R, f) -> IsUnitElem(S, φ(f))`. */
export const ringHomPreservesUnitTy: Term = piG('R', commRing1G(), (R) =>
  piG('S', commRing1G(), (S) =>
    piG('hom', ringHom1G(R, S), (hom) =>
      piG('f', commRingCarrier(R), (f) =>
        arrG(isUnitElemG(R, f), isUnitElemG(S, appG(fstG(hom), f))),
      ),
    ),
  ),
);

export const ringHomPreservesUnitProof: Term = lamG('R', commRing1G(), (R) =>
  lamG('S', commRing1G(), (S) =>
    lamG('hom', ringHom1G(R, S), (hom) =>
      lamG('f', commRingCarrier(R), (f) =>
        lamG('u', isUnitElemG(R, f), (u) => {
          const CR = commRingCarrier(R);
          const CS = commRingCarrier(S);
          const phi = fstG(hom);
          const presOne = fstG(sndG(hom));
          const presMul = fstG(sndG(sndG(hom)));
          const g = fstG(u);
          const fgEq1 = sndG(u);
          const phiG = appG(phi, g);
          // `φ(f) * φ(g) = φ(f * g) = φ(1_R) = 1_S`
          const s1 = eqSym(
            CS,
            appG(phi, commRingMul(R, f, g)),
            commRingMul(S, appG(phi, f), phiG),
            appG(presMul, f, g),
          );
          const s2 = eqAp(CR, CS, phi, commRingMul(R, f, g), commRingOne(R), fgEq1);
          const proof = eqTrans(
            CS,
            commRingMul(S, appG(phi, f), phiG),
            appG(phi, commRingOne(R)),
            commRingOne(S),
            presOne,
            eqTrans(
              CS,
              commRingMul(S, appG(phi, f), phiG),
              appG(phi, commRingMul(R, f, g)),
              appG(phi, commRingOne(R)),
              s2,
              s1,
            ),
          );
          return pairG(
            'h',
            CS,
            (h) => eqG(CS, commRingMul(S, appG(phi, f), h), commRingOne(S)),
            phiG,
            proof,
          );
        }),
      ),
    ),
  ),
);

/**
 * **Principal Zariski Invertibility Sieve `D_U(f) : Sheaf.Sieve(K, U)` (`0` axioms!)**:
 * Over any affine-open site `(K : StrictCat 0)` equipped with coordinate rings `O : Obj K -> CommRing1`
 * and contravariant restriction ring homomorphisms `restrHom : Π U V, Hom_K(V, U) -> RingHom1(O U, O V)`
 * respecting composition (`restrHom(U, W, p ∘ q)(x) = restrHom(V, W, q)(restrHom(U, V, p)(x))`),
 * `D_U(f)_0(V, p) := IsUnitElem(O V, restrHom(U, V, p)(f))` is a verified `Sheaf.Sieve(K, U)`!
 */
export function affineSiteRingDataG(K: CatTerm): Term {
  const ObjK = objGrpd(K);
  return sigmaG('O', arrG(ObjK, commRing1G()), (O) =>
    sigmaG(
      'restr',
      piG('U', ObjK, (U) =>
        piG('V', ObjK, (V) => arrG(objGrpd(homCat(K, V, U)), ringHom1G(appG(O, U), appG(O, V)))),
      ),
      (restr) =>
        piG('U', ObjK, (U) =>
          piG('V', ObjK, (V) =>
            piG('W', ObjK, (W) =>
              piG('p', objGrpd(homCat(K, V, U)), (p) =>
                piG('q', objGrpd(homCat(K, W, V)), (q) =>
                  piG('x', commRingCarrier(appG(O, U)), (x) =>
                    eqG(
                      commRingCarrier(appG(O, W)),
                      appG(fstG(appG(restr, U, W, compCell(K, W, V, U, p, q))), x),
                      appG(fstG(appG(restr, V, W, q)), appG(fstG(appG(restr, U, V, p)), x)),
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

export const zariskiPrincipalSieveTy: Term = piG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  return piG('siteO', affineSiteRingDataG(K), (siteO) =>
    piG('U', objGrpd(K), (U) =>
      arrG(commRingCarrier(appG(fstG(siteO), U)), sieveG(K, U)),
    ),
  );
});

export const zariskiPrincipalSieveFn: Term = lamG('K_u', strictCatU(0), (_Ku, sK) => {
  const K = catVar(sK);
  const ObjK = objGrpd(K);
  return lamG('siteO', affineSiteRingDataG(K), (siteO) => {
    const O = fstG(siteO);
    const restr = fstG(sndG(siteO));
    const restrComp = sndG(sndG(siteO));
    return lamG('U', ObjK, (U) =>
      lamG('f', commRingCarrier(appG(O, U)), (f) => {
        const R0 = lamG('V', ObjK, (V) =>
          lamG('p', objGrpd(homCat(K, V, U)), (p) =>
            isUnitElemG(appG(O, V), appG(fstG(appG(restr, U, V, p)), f)),
          ),
        );
        const rProp = lamG('V', ObjK, (V) =>
          lamG('p', objGrpd(homCat(K, V, U)), (p) =>
            appG(isUnitElemIsPropProof, appG(O, V), appG(fstG(appG(restr, U, V, p)), f)),
          ),
        );
        const rClosed = lamG('V', ObjK, (V) =>
          lamG('W', ObjK, (W) =>
            lamG('p', objGrpd(homCat(K, V, U)), (p) =>
              lamG('q', objGrpd(homCat(K, W, V)), (q) =>
                lamG('uV', isUnitElemG(appG(O, V), appG(fstG(appG(restr, U, V, p)), f)), (uV) => {
                  const OW = appG(O, W);
                  const CW = commRingCarrier(OW);
                  const fp = appG(fstG(appG(restr, U, V, p)), f);
                  const qHom = appG(restr, V, W, q);
                  const uW_rhs = appG(ringHomPreservesUnitProof, appG(O, V), OW, qHom, fp, uV);
                  const eqComp = eqSym(
                    CW,
                    appG(fstG(appG(restr, U, W, compCell(K, W, V, U, p, q))), f),
                    appG(fstG(qHom), fp),
                    appG(restrComp, U, V, W, p, q, f),
                  );
                  return eqJ(
                    CW,
                    appG(fstG(qHom), fp),
                    ['y', '_e'],
                    (y) => isUnitElemG(OW, y),
                    uW_rhs,
                    appG(fstG(appG(restr, U, W, compCell(K, W, V, U, p, q))), f),
                    eqComp,
                  );
                }),
              ),
            ),
          ),
        );
        return mkSieve(K, U, R0, rProp, rClosed);
      }),
    );
  });
});

// ============================================================================
// 2. Chapter 24 Universal Polynomial (`PolyUniv`), Localization (`LocUniv`),
//    & Universal Laurent Transition Equivalence (`A[t, t^-1] ≃ A[u, u^-1]`)
// ============================================================================

/**
 * Two-sided unit pair `(x, y, x*y = 1, y*x = 1)` in any ring `B : CommRing1`:
 * classified universally by the Laurent algebra `A[t, t^-1] = (A[t])[t^-1]`.
 */
export function twoSidedUnitPairG(B: Term): Term {
  const CB = commRingCarrier(B);
  return sigmaG('xy', prodG(CB, CB), (xy) =>
    prodG(
      eqG(CB, commRingMul(B, fstG(xy), sndG(xy)), commRingOne(B)),
      eqG(CB, commRingMul(B, sndG(xy), fstG(xy)), commRingOne(B)),
    ),
  );
}

/** Involution `(t, t^-1) |-> (t^-1, t)` (`u = t^-1`) on `TwoSidedUnitPair(B)`. */
export function swapTwoSidedUnitPair(B: Term, pair: Term): Term {
  const CB = commRingCarrier(B);
  const xy = fstG(pair);
  const laws = sndG(pair);
  const swappedXY = pairNonDepG(CB, CB, sndG(xy), fstG(xy));
  const swappedLaws = pairNonDepG(
    eqG(CB, commRingMul(B, sndG(xy), fstG(xy)), commRingOne(B)),
    eqG(CB, commRingMul(B, fstG(xy), sndG(xy)), commRingOne(B)),
    sndG(laws),
    fstG(laws),
  );
  return pairG(
    'yx',
    prodG(CB, CB),
    (yx) =>
      prodG(
        eqG(CB, commRingMul(B, fstG(yx), sndG(yx)), commRingOne(B)),
        eqG(CB, commRingMul(B, sndG(yx), fstG(yx)), commRingOne(B)),
      ),
    swappedXY,
    swappedLaws,
  );
}

/**
 * **Chapter 24 Universal Laurent Involution (`laurentUniversalSwapEquivProof`, `0` axioms!)**:
 * `swapTwoSidedUnitPair(B)` is a self-inverse `TypeEquiv(TwoSidedUnitPair(B), TwoSidedUnitPair(B))`
 * whose round-trip `swap(swap(p)) = p` holds **by judgmental `refl`** (thanks to `endash`'s
 * judgmental Sigma η-law!), inducing `TypeEquiv(Hom(Chart01, B), Hom(Chart10, B))` across any
 * universal Laurent representations `Hom(Chart01, B) ≃ TwoSidedUnitPair(B) ≃ Hom(Chart10, B)`!
 */
export const laurentUniversalSwapEquivTy: Term = piG('B', commRing1G(), (B) =>
  inverseDataG(twoSidedUnitPairG(B), twoSidedUnitPairG(B)),
);

export const laurentUniversalSwapEquivProof: Term = lamG('B', commRing1G(), (B) => {
  const U = twoSidedUnitPairG(B);
  const sw = lamG('p', U, (p) => swapTwoSidedUnitPair(B, p));
  return mkInverseData(
    U,
    U,
    sw,
    sw,
    lamG('p', U, (p) => refl(U, p)),
    lamG('p', U, (p) => refl(U, p)),
  );
});

/**
 * Universal Polynomial (`PolyUniv`) & Localization (`LocUniv`) Representation Types (Ch. 22 & 24):
 *   - `PolyUniv(HomA, B, At)` := `TypeEquiv(HomA(At, B), Carrier(B))` (evaluating at generator `t`);
 *   - `LocUniv(R, f, HomR, B, Rf)` := `TypeEquiv(HomR(Rf, B), Σ (φ : HomR(R, B)), IsUnitElem(B, evalF(φ)))`.
 */
export function polyUnivAtTargetG(homAtB: Term, B: Term): Term {
  return inverseDataG(homAtB, commRingCarrier(B));
}

export function locUnivAtTargetG(
  homRfB: Term,
  homRB: Term,
  B: Term,
  evalDenomFn: Term,
): Term {
  return inverseDataG(
    homRfB,
    sigmaG('phi', homRB, (phi) => isUnitElemG(B, appG(evalDenomFn, phi))),
  );
}

// ============================================================================
// 3. Concrete Laurent Series/Polynomials, Projective Line `P^1_R` Overlap Gluing,
//    `O(P^1_R) ≃ R`, & Separation `O(P^1_{F_2}) ≄ O(A^1_{F_2})` (`0` Axioms!)
// ============================================================================

/** Formal chart power series / polynomial `Nat -> R` (`0 |-> c_0`, `succ k |-> coeff_{k+1}`). */
export const chartSeriesG = (R: Term): Term => arrG(natG, R);

/**
 * Formal Laurent series `Int -> R` (`inl n |-> coeff of t^n`, `inr k |-> coeff of t^{-(k+1)}`).
 * Using `Int -> R` (`v-pi-grpd`) avoids nested Sigma η-duplication in symbolic NbE conversion!
 */
export const laurentFormalG = (R: Term): Term => arrG(intCarrierG, R);

/** Embed chart `U_0` (`R[t]`) into `R[t, t^-1]`: `inl n |-> p(n)`, `inr _ |-> 0_R`. */
export function embedChart0(R: Term, zeroR: Term, p: Term): Term {
  return lamG('z', intCarrierG, (z) =>
    sumElim(
      natG,
      natG,
      '_sz',
      () => R,
      'n',
      (n) => appG(p, n),
      '_k',
      () => zeroR,
      z,
    ),
  );
}

/** Laurent coordinate transition `Φ_{ut} : u |-> t^-1`: `(Φ_{ut} L)(z) := L(-z)`. */
export function laurentTransition(R: Term, L: Term): Term {
  return lamG('z', intCarrierG, (z) => appG(L, appG(intNegFn, z)));
}

/**
 * **Concrete Laurent Transition Equivalence (`laurentFormalEquivProof`, `0` axioms!)**:
 * `Φ_{ut}` is a self-inverse `TypeEquiv(LaurentFormal R, LaurentFormal R)` (`L(-(-z)) = L(z)`)!
 */
export const laurentFormalEquivTy: Term = piG('R', grpdU(0), (R) =>
  inverseDataG(laurentFormalG(R), laurentFormalG(R)),
);

export const laurentFormalEquivProof: Term = lamG('R', grpdU(0), (R) => {
  const LR = laurentFormalG(R);
  const tr = lamG('L', LR, (L) => laurentTransition(R, L));
  const invRound = lamG('L', LR, (L) =>
    piFunext(
      'z',
      intCarrierG,
      () => R,
      appG(tr, appG(tr, L)),
      L,
      lamG('z', intCarrierG, (z) =>
        sumElim(
          natG,
          natG,
          'sz',
          (sz) => eqG(R, appG(L, appG(intNegFn, appG(intNegFn, sz))), appG(L, sz)),
          'n',
          (n) =>
            natElim(
              'nn',
              (vn) =>
                eqG(
                  R,
                  appG(L, appG(intNegFn, appG(intNegFn, inl(natG, natG, vn)))),
                  appG(L, inl(natG, natG, vn)),
                ),
              refl(R, appG(L, inl(natG, natG, zero))),
              ['np', '_ih'],
              (np) => refl(R, appG(L, inl(natG, natG, succ(np)))),
              n,
            ),
          'k',
          (k) => refl(R, appG(L, inr(natG, natG, k))),
          z,
        ),
      ),
    ),
  );
  return mkInverseData(LR, LR, tr, tr, invRound, invRound);
});

/** Pointwise Laurent addition preserves `Φ_{ut}` judgmentally by `refl` (`laurentTransitionAddHomProof`)! */
export function laurentFormalAdd(R: Term, addR: Term, L1: Term, L2: Term): Term {
  return lamG('z', intCarrierG, (z) => appG(addR, appG(L1, z), appG(L2, z)));
}

export const laurentTransitionAddHomTy: Term = piG('R', grpdU(0), (R) =>
  piG('addR', arrG(R, arrG(R, R)), (addR) =>
    piG('L1', laurentFormalG(R), (L1) =>
      piG('L2', laurentFormalG(R), (L2) =>
        eqG(
          laurentFormalG(R),
          laurentTransition(R, laurentFormalAdd(R, addR, L1, L2)),
          laurentFormalAdd(R, addR, laurentTransition(R, L1), laurentTransition(R, L2)),
        ),
      ),
    ),
  ),
);

export const laurentTransitionAddHomProof: Term = lamG('R', grpdU(0), (R) =>
  lamG('addR', arrG(R, arrG(R, R)), (addR) =>
    lamG('L1', laurentFormalG(R), (L1) =>
      lamG('L2', laurentFormalG(R), (L2) =>
        refl(
          laurentFormalG(R),
          laurentFormalAdd(R, addR, laurentTransition(R, L1), laurentTransition(R, L2)),
        ),
      ),
    ),
  ),
);

/**
 * Concrete Normalized Laurent Polynomials over `F_2` (`F2Laurent := F2Poly × Nat`, representing
 * `p(t) * t^{-shift}` with leading `0`-coefficients stripped against positive `shift`!):
 * Proves `t * t^{-1} = 1` **judgmentally by `refl`**!
 */
export const f2LaurentCarrierG: Term = prodG(f2PolyCarrierG, natG);
export const f2LaurentOneTerm: Term = pairNonDepG(f2PolyCarrierG, natG, f2PolyOneTerm, zero);
export const f2LaurentTTerm: Term = pairNonDepG(f2PolyCarrierG, natG, f2PolyXTerm, zero);
export const f2LaurentTInvTerm: Term = pairNonDepG(
  f2PolyCarrierG,
  natG,
  f2PolyOneTerm,
  succ(zero),
);

export const f2LaurentNormFn: Term = lamG('p', f2PolyCarrierG, (p) =>
  appG(
    listElim(
      boolG,
      'lp',
      () => arrG(natG, f2LaurentCarrierG),
      lamG('_sh', natG, () => pairNonDepG(f2PolyCarrierG, natG, f2PolyZeroTerm, zero)),
      ['hp', 'tp', 'recP'],
      (hp, tp, recP) =>
        lamG('sh', natG, (sh) =>
          boolElim(
            'bhp',
            () => f2LaurentCarrierG,
            // `hp = false` (`p = t * tp`): cancel one power of `t` if `sh = succ shPred`!
            natElim(
              'nsh',
              () => f2LaurentCarrierG,
              pairNonDepG(f2PolyCarrierG, natG, cons(boolG, falseTerm, tp), zero),
              ['shPred', '_ih'],
              (shPred) => appG(recP, shPred),
              sh,
            ),
            // `hp = true` (nonzero constant term): already reduced!
            pairNonDepG(f2PolyCarrierG, natG, cons(boolG, trueTerm, tp), sh),
            hp,
          ),
        ),
      p,
    ),
  ),
);

export const f2LaurentMulFn: Term = lamG('a', f2LaurentCarrierG, (a) =>
  lamG('b', f2LaurentCarrierG, (b) =>
    appG(
      f2LaurentNormFn,
      appG(f2PolyMulFn, fstG(a), fstG(b)),
      appG(natAddFn, sndG(a), sndG(b)),
    ),
  ),
);

/** `f2LaurentMul(t, t^-1) = 1` holds **judgmentally by `refl`**! */
export const f2LaurentTInvUnitTy: Term = eqG(
  f2LaurentCarrierG,
  appG(f2LaurentMulFn, f2LaurentTTerm, f2LaurentTInvTerm),
  f2LaurentOneTerm,
);

export const f2LaurentTInvUnitProof: Term = refl(f2LaurentCarrierG, f2LaurentOneTerm);

/**
 * Pointwise Laurent equality on `U_0 cap U_1`:
 *   `LaurentPointwiseEq(R, L1, L2) := Π (z : Int), L1(z) =_R L2(z)`!
 */
export function laurentPointwiseEqG(R: Term, L1: Term, L2: Term): Term {
  return piG('z', intCarrierG, (z) => eqG(R, appG(L1, z), appG(L2, z)));
}

/**
 * **Global Regular Functions on the Projective Line `P^1_R`** (`p1GlobalSectionsG(R, zeroR)`):
 * Pairs of chart regular series `(p_0 in O(U_0), p_1 in O(U_1))` agreeing on `U_0 cap U_1`
 * under `u = t^-1` (`embedChart0(p_0)(z) = Φ_{ut}(embedChart0(p_1))(z)` for all `z : Int`)!
 */
export function p1GlobalSectionsInlineG(R: Term, zeroR: Term): Term {
  const chartTy = chartSeriesG(R);
  return sigmaG('charts', prodG(chartTy, chartTy), (charts) =>
    laurentPointwiseEqG(
      R,
      embedChart0(R, zeroR, fstG(charts)),
      laurentTransition(R, embedChart0(R, zeroR, sndG(charts))),
    ),
  );
}

export const p1GlobalSectionsDefFn: Term = lamG('R', grpdU(0), (R) =>
  lamG('zeroR', R, (zeroR) => p1GlobalSectionsInlineG(R, zeroR)),
);

export function p1GlobalSectionsG(R: Term, zeroR: Term): Term {
  return appG(globalRef('Geometry.P1GlobalSections'), R, zeroR);
}

/**
 * **Theorem (`p1GlobalSectionsEquivBaseProof`, `0` axioms!)**:
 * For EVERY h-set `(R : Grpd 0, zeroR : R, isSetR : IsSetGrpd R)`, global regular functions
 * on the projective line satisfy:
 *   `Γ(P^1_R, O_{P^1_R}) ≃ R`!
 * (Every global regular function on `P^1_R` is constant: all positive powers of `t` on `U_0`
 * and all positive powers of `u = t^-1` on `U_1` must vanish on the Laurent overlap!)
 */
export const p1GlobalSectionsEquivBaseTy: Term = piG('R', grpdU(0), (R) =>
  piG('zeroR', R, (zeroR) =>
    piG('_isSetR', isSetGrpdG(R), () => inverseDataG(p1GlobalSectionsG(R, zeroR), R)),
  ),
);

export const p1GlobalSectionsEquivBaseProof: Term = lamG('R', grpdU(0), (R) =>
  lamG('zeroR', R, (zeroR) =>
    lamG('isSetR', isSetGrpdG(R), (isSetR) => {
      const chartTy = chartSeriesG(R);
      const chartsPairTy = prodG(chartTy, chartTy);
      const p1SecTy = p1GlobalSectionsInlineG(R, zeroR);

      const glueLaw = (charts: Term): Term =>
        laurentPointwiseEqG(
          R,
          embedChart0(R, zeroR, fstG(charts)),
          laurentTransition(R, embedChart0(R, zeroR, sndG(charts))),
        );

      const glueLawIsProp = (charts: Term): Term => {
        const L1 = embedChart0(R, zeroR, fstG(charts));
        const L2 = laurentTransition(R, embedChart0(R, zeroR, sndG(charts)));
        return piOfPropIsProp(
          'z',
          intCarrierG,
          (z) => eqG(R, appG(L1, z), appG(L2, z)),
          (z) => eqInSetIsProp(R, isSetR, appG(L1, z), appG(L2, z)),
        );
      };

      const toBase = lamG('s', p1SecTy, (s) => appG(fstG(fstG(s)), zero));

      const constChart = (r: Term): Term =>
        lamG('n', natG, (n) => natElim('nn', () => R, r, ['_k', '_ih'], () => zeroR, n));

      const fromBase = lamG('r', R, (r) => {
        const cr = constChart(r);
        const ch = pairNonDepG(chartTy, chartTy, cr, cr);
        const L1 = embedChart0(R, zeroR, cr);
        const L2 = laurentTransition(R, embedChart0(R, zeroR, cr));
        const glueWitness = lamG('z', intCarrierG, (z) =>
          sumElim(
            natG,
            natG,
            'sz',
            (sz) => eqG(R, appG(L1, sz), appG(L2, sz)),
            'n',
            (n) =>
              natElim(
                'nn',
                (vn) => eqG(R, appG(L1, inl(natG, natG, vn)), appG(L2, inl(natG, natG, vn))),
                refl(R, r),
                ['_np', '_ih'],
                () => refl(R, zeroR),
                n,
              ),
            '_k',
            () => refl(R, zeroR),
            z,
          ),
        );
        return pairG('charts', chartsPairTy, glueLaw, ch, glueWitness);
      });

      // `toBase(fromBase(r)) ≡ r` holds judgmentally by `refl`!
      const retr = lamG('r', R, (r) => refl(R, r));

      // `fromBase(toBase(s)) = s`:
      const sect = lamG('s', p1SecTy, (s) => {
        const charts = fstG(s);
        const p0 = fstG(charts);
        const p1 = sndG(charts);
        const c0 = appG(p0, zero);
        const cc0 = constChart(c0);
        const gw = sndG(s); // `Π z : Int, embedChart0(p0)(z) = Φ_{ut}(embedChart0(p1))(z)`

        const eqChart0 = piFunext(
          'n',
          natG,
          () => R,
          cc0,
          p0,
          lamG('n', natG, (n) =>
            natElim(
              'nn',
              (vn) => eqG(R, appG(cc0, vn), appG(p0, vn)),
              refl(R, c0),
              ['k', '_ih'],
              (k) => eqSym(R, appG(p0, succ(k)), zeroR, appG(gw, inl(natG, natG, succ(k)))),
              n,
            ),
          ),
        );

        const eqChart1 = piFunext(
          'n',
          natG,
          () => R,
          cc0,
          p1,
          lamG('n', natG, (n) =>
            natElim(
              'nn',
              (vn) => eqG(R, appG(cc0, vn), appG(p1, vn)),
              appG(gw, inl(natG, natG, zero)),
              ['k', '_ih'],
              (k) => appG(gw, inr(natG, natG, k)),
              n,
            ),
          ),
        );

        const eqCharts = prodEq(
          chartTy,
          chartTy,
          pairNonDepG(chartTy, chartTy, cc0, cc0),
          charts,
          eqChart0,
          eqChart1,
        );

        return sigmaSubtypeEq(
          'charts',
          chartsPairTy,
          glueLaw,
          glueLawIsProp,
          appG(fromBase, appG(toBase, s)),
          s,
          eqCharts,
        );
      });

      return mkInverseData(p1SecTy, R, toBase, fromBase, sect, retr);
    }),
  ),
);

/**
 * **Theorem (`affineLineF2NotEquivBaseProof`, `0` axioms!)**:
 * `TypeEquiv(F2Poly, Bool) -> Empty` (`O(A^1_{F_2}) = F_2[t] ≄ F_2`), proved constructively
 * by pigeonhole on `{0 = [], 1 = [true], t = [false, true]}`!
 */
export const affineLineF2NotEquivBaseTy: Term = arrG(
  inverseDataG(f2PolyCarrierG, boolG),
  emptyG,
);

function boolCasesWithEq(b: Term): Term {
  return boolElim(
    'v',
    (v) => sumG(eqG(boolG, v, falseTerm), eqG(boolG, v, trueTerm)),
    inl(eqG(boolG, falseTerm, falseTerm), eqG(boolG, falseTerm, trueTerm), refl(boolG, falseTerm)),
    inr(eqG(boolG, trueTerm, falseTerm), eqG(boolG, trueTerm, trueTerm), refl(boolG, trueTerm)),
    b,
  );
}

export const affineLineF2NotEquivBaseProof: Term = lamG(
  'eqv',
  inverseDataG(f2PolyCarrierG, boolG),
  (eqv) => {
    const toFn = fstG(eqv);
    const fromFn = fstG(sndG(eqv));
    const sect = fstG(sndG(sndG(eqv))); // `leftInv : Π p : F2Poly, fromFn(toFn(p)) = p`

    const p0 = f2PolyZeroTerm; // `[]`
    const p1 = f2PolyOneTerm; // `[true]`
    const pX = f2PolyXTerm; // `[false, true]`

    const isNilPred = (l: Term): Term =>
      listElim(boolG, 'xs', () => grpdU(0), unitG, ['_h', '_t', '_ih'], () => emptyG, l);
    const headTruePred = (l: Term): Term =>
      listElim(
        boolG,
        'xs',
        () => grpdU(0),
        emptyG,
        ['h', '_t', '_ih'],
        (h) => boolElim('bh', () => grpdU(0), emptyG, unitG, h),
        l,
      );

    const refuteP0EqP1 = (eq: Term): Term =>
      eqJ(f2PolyCarrierG, p0, ['q', '_e'], (q) => isNilPred(q), tt, p1, eq);
    const refuteP0EqPX = (eq: Term): Term =>
      eqJ(f2PolyCarrierG, p0, ['q', '_e'], (q) => isNilPred(q), tt, pX, eq);
    const refuteP1EqPX = (eq: Term): Term =>
      eqJ(f2PolyCarrierG, p1, ['q', '_e'], (q) => headTruePred(q), tt, pX, eq);

    const derivePolyEqFromSameBit = (
      pA: Term,
      pB: Term,
      bit: Term,
      eA: Term,
      eB: Term,
    ): Term => {
      const toEq = eqTrans(
        boolG,
        appG(toFn, pA),
        bit,
        appG(toFn, pB),
        eqSym(boolG, appG(toFn, pB), bit, eB),
        eA,
      );
      const fromToEq = eqAp(
        boolG,
        f2PolyCarrierG,
        fromFn,
        appG(toFn, pA),
        appG(toFn, pB),
        toEq,
      );
      return eqTrans(
        f2PolyCarrierG,
        pA,
        appG(fromFn, appG(toFn, pB)),
        pB,
        appG(sect, pB),
        eqTrans(
          f2PolyCarrierG,
          pA,
          appG(fromFn, appG(toFn, pA)),
          appG(fromFn, appG(toFn, pB)),
          fromToEq,
          eqSym(f2PolyCarrierG, appG(fromFn, appG(toFn, pA)), pA, appG(sect, pA)),
        ),
      );
    };

    const b0 = appG(toFn, p0);
    const b1 = appG(toFn, p1);
    const bX = appG(toFn, pX);

    return sumElim(
      eqG(boolG, b0, falseTerm),
      eqG(boolG, b0, trueTerm),
      '_s0',
      () => emptyG,
      'e0F',
      (e0F) =>
        sumElim(
          eqG(boolG, b1, falseTerm),
          eqG(boolG, b1, trueTerm),
          '_s1',
          () => emptyG,
          'e1F',
          (e1F) => refuteP0EqP1(derivePolyEqFromSameBit(p0, p1, falseTerm, e0F, e1F)),
          'e1T',
          (e1T) =>
            sumElim(
              eqG(boolG, bX, falseTerm),
              eqG(boolG, bX, trueTerm),
              '_sX',
              () => emptyG,
              'eXF',
              (eXF) => refuteP0EqPX(derivePolyEqFromSameBit(p0, pX, falseTerm, e0F, eXF)),
              'eXT',
              (eXT) => refuteP1EqPX(derivePolyEqFromSameBit(p1, pX, trueTerm, e1T, eXT)),
              boolCasesWithEq(bX),
            ),
          boolCasesWithEq(b1),
        ),
      'e0T',
      (e0T) =>
        sumElim(
          eqG(boolG, b1, falseTerm),
          eqG(boolG, b1, trueTerm),
          '_s1b',
          () => emptyG,
          'e1Fb',
          (e1Fb) =>
            sumElim(
              eqG(boolG, bX, falseTerm),
              eqG(boolG, bX, trueTerm),
              '_sXb',
              () => emptyG,
              'eXFb',
              (eXFb) => refuteP1EqPX(derivePolyEqFromSameBit(p1, pX, falseTerm, e1Fb, eXFb)),
              'eXTb',
              (eXTb) => refuteP0EqPX(derivePolyEqFromSameBit(p0, pX, trueTerm, e0T, eXTb)),
              boolCasesWithEq(bX),
            ),
          'e1Tb',
          (e1Tb) => refuteP0EqP1(derivePolyEqFromSameBit(p0, p1, trueTerm, e0T, e1Tb)),
          boolCasesWithEq(b1),
        ),
      boolCasesWithEq(b0),
    );
  },
);

/**
 * **Corollary (`p1NotAffineLineF2Proof`, `0` axioms!)**:
 * `TypeEquiv(P1GlobalSections(Bool, false), F2Poly) -> Empty` — global regular functions
 * separate the projective line `P^1_{F_2}` (`Γ ≃ F_2`) from the affine line `A^1_{F_2}` (`Γ = F_2[t]`)!
 */
export const p1NotAffineLineF2Ty: Term = arrG(
  inverseDataG(p1GlobalSectionsG(boolG, falseTerm), f2PolyCarrierG),
  emptyG,
);

export const p1NotAffineLineF2Proof: Term = lamG(
  'eqvP1A1',
  inverseDataG(p1GlobalSectionsG(boolG, falseTerm), f2PolyCarrierG),
  (eqvP1A1) => {
    const p1Ty = p1GlobalSectionsG(boolG, falseTerm);
    const eqvP1Bool = appG(
      globalRef('Geometry.p1_global_sections_equiv_base'),
      boolG,
      falseTerm,
      globalRef('Geometry.bool_is_set'),
    );
    // `eqvP1A1 : P1 ≃ F2Poly` and `eqvP1Bool : P1 ≃ Bool` => build `F2Poly ≃ Bool`!
    const toP1FromPoly = fstG(sndG(eqvP1A1));
    const toPolyFromP1 = fstG(eqvP1A1);
    const sectP1 = fstG(sndG(sndG(eqvP1A1))); // `leftInv : toP1(toPoly(s)) = s`
    const retrPoly = sndG(sndG(sndG(eqvP1A1))); // `rightInv : toPoly(toP1(q)) = q`

    const toBoolFromP1 = fstG(eqvP1Bool);
    const toP1FromBool = fstG(sndG(eqvP1Bool));
    const sectP1B = fstG(sndG(sndG(eqvP1Bool))); // `leftInv : toP1B(toBool(s)) = s`
    const retrBool = sndG(sndG(sndG(eqvP1Bool))); // `rightInv : toBool(toP1B(b)) = b`

    const f = lamG('q', f2PolyCarrierG, (q) => appG(toBoolFromP1, appG(toP1FromPoly, q)));
    const g = lamG('b', boolG, (b) => appG(toPolyFromP1, appG(toP1FromBool, b)));

    // `f(g(b)) = toBool(toP1(toPoly(toP1B(b)))) = toBool(toP1B(b)) = b`
    const fgRetr = lamG('b', boolG, (b) => {
      const s = appG(toP1FromBool, b);
      const step1 = eqAp(
        p1Ty,
        boolG,
        toBoolFromP1,
        appG(toP1FromPoly, appG(toPolyFromP1, s)),
        s,
        appG(sectP1, s),
      );
      return eqTrans(boolG, appG(f, appG(g, b)), appG(toBoolFromP1, s), b, appG(retrBool, b), step1);
    });

    // `g(f(q)) = toPoly(toP1B(toBool(toP1(q)))) = toPoly(toP1(q)) = q`
    const gfSect = lamG('q', f2PolyCarrierG, (q) => {
      const s = appG(toP1FromPoly, q);
      const step1 = eqAp(
        p1Ty,
        f2PolyCarrierG,
        toPolyFromP1,
        appG(toP1FromBool, appG(toBoolFromP1, s)),
        s,
        appG(sectP1B, s),
      );
      return eqTrans(
        f2PolyCarrierG,
        appG(g, appG(f, q)),
        appG(toPolyFromP1, s),
        q,
        appG(retrPoly, q),
        step1,
      );
    });

    const eqvPolyBool = mkInverseData(f2PolyCarrierG, boolG, f, g, gfSect, fgRetr);
    return appG(globalRef('Geometry.affine_line_f2_not_equiv_base'), eqvPolyBool);
  },
);

// ============================================================================
// 4. `GlobalEnv` Sharing, `installSchemesAndProjectiveLine`, & `.en` Tactic `cas_cech_p1`
// ============================================================================

const isUnitElemFnTy: Term = piG('R', commRing1InlineG, (R) =>
  arrG(commRingCarrier(R), grpdU(0)),
);

const ringHom1FnTy: Term = arrG(commRing1InlineG, arrG(commRing1InlineG, grpdU(0)));

const p1GlobalSectionsFnTy: Term = piG('R', grpdU(0), (R) => arrG(R, grpdU(0)));

let cachedDefaultGeometryGlobals: GlobalEnv | undefined;

export function ensureGeometryGlobals(globals?: GlobalEnv): GlobalEnv {
  if (!globals && cachedDefaultGeometryGlobals) {
    return cachedDefaultGeometryGlobals;
  }
  let g = ensureSheafGlobals(globals ?? GlobalEnv.empty());
  if (g.has('Geometry.P1GlobalSections')) {
    return g;
  }
  g = declareDef(g, 'Geometry.CommRing1', grpdU(1), commRing1InlineG);
  g = declareDef(g, 'Geometry.IsUnitElem', isUnitElemFnTy, isUnitElemDefFn);
  g = declareDef(g, 'Geometry.RingHom1', ringHom1FnTy, ringHom1DefFn);
  g = declareDef(g, 'Geometry.P1GlobalSections', p1GlobalSectionsFnTy, p1GlobalSectionsDefFn);
  g = declareTheorem(g, 'Geometry.bool_is_set', boolIsSetTy, boolIsSetProof);
  g = declareTheorem(
    g,
    'Geometry.p1_global_sections_equiv_base',
    p1GlobalSectionsEquivBaseTy,
    p1GlobalSectionsEquivBaseProof,
  );
  g = declareTheorem(
    g,
    'Geometry.affine_line_f2_not_equiv_base',
    affineLineF2NotEquivBaseTy,
    affineLineF2NotEquivBaseProof,
  );
  if (!globals) {
    cachedDefaultGeometryGlobals = g;
  }
  return g;
}

export function installSchemesAndProjectiveLine(env: ElabEnv): ElabEnv {
  const defCore = (fullName: string, ty: Term, body: Term): void => {
    const nextG = declareDef(env.globals, fullName, ty, body);
    env.commitVerifiedDecl(nextG, { fullName, kind: 'def', binders: [], typeTerm: ty, valueTerm: body });
  };
  const thmCore = (fullName: string, ty: Term, proof: Term): void => {
    const nextG = declareTheorem(env.globals, fullName, ty, proof);
    env.commitVerifiedDecl(nextG, { fullName, kind: 'theorem', binders: [], typeTerm: ty, valueTerm: proof });
  };

  if (!env.tryGetDeclExact('Geometry.CommRing1')) {
    defCore('Geometry.CommRing1', grpdU(1), commRing1InlineG);
    defCore('Geometry.IsUnitElem', isUnitElemFnTy, isUnitElemDefFn);
    defCore('Geometry.RingHom1', ringHom1FnTy, ringHom1DefFn);
    defCore('Geometry.P1GlobalSections', p1GlobalSectionsFnTy, p1GlobalSectionsDefFn);

    thmCore('Geometry.bool_is_set', boolIsSetTy, boolIsSetProof);
    thmCore('Geometry.is_unit_elem_is_prop', isUnitElemIsPropTy, isUnitElemIsPropProof);
    thmCore('Geometry.ring_hom_preserves_unit', ringHomPreservesUnitTy, ringHomPreservesUnitProof);
    defCore('Geometry.zariskiPrincipalSieve', zariskiPrincipalSieveTy, zariskiPrincipalSieveFn);
    thmCore(
      'Geometry.laurent_universal_swap_equiv',
      laurentUniversalSwapEquivTy,
      laurentUniversalSwapEquivProof,
    );
    thmCore('Geometry.laurent_formal_equiv', laurentFormalEquivTy, laurentFormalEquivProof);
    thmCore(
      'Geometry.laurent_transition_add_hom',
      laurentTransitionAddHomTy,
      laurentTransitionAddHomProof,
    );

    defCore('Geometry.F2Laurent', grpdU(0), f2LaurentCarrierG);
    defCore('Geometry.f2LaurentOne', f2LaurentCarrierG, f2LaurentOneTerm);
    defCore('Geometry.f2LaurentT', f2LaurentCarrierG, f2LaurentTTerm);
    defCore('Geometry.f2LaurentTInv', f2LaurentCarrierG, f2LaurentTInvTerm);
    defCore(
      'Geometry.f2LaurentMul',
      arrG(f2LaurentCarrierG, arrG(f2LaurentCarrierG, f2LaurentCarrierG)),
      f2LaurentMulFn,
    );
    thmCore('Geometry.f2_laurent_t_inv_unit', f2LaurentTInvUnitTy, f2LaurentTInvUnitProof);

    thmCore(
      'Geometry.p1_global_sections_equiv_base',
      p1GlobalSectionsEquivBaseTy,
      p1GlobalSectionsEquivBaseProof,
    );
    thmCore(
      'Geometry.affine_line_f2_not_equiv_base',
      affineLineF2NotEquivBaseTy,
      affineLineF2NotEquivBaseProof,
    );
    thmCore('Geometry.p1_not_affine_line_f2', p1NotAffineLineF2Ty, p1NotAffineLineF2Proof);

    // Reified Čech coboundary matrices `d^0_n` & canonical Smith normal forms `D_n` for
    // `O_{P^1}(-2)`, `O_{P^1}(0)`, and `O_{P^1}(+2)` over `F_2` and `Q` (for `.en` showcase tactics!):
    const matF2 = formalMatrixTy(boolG);
    const matQ = formalMatrixTy(ratBoxCarrierG);
    const om2F2 = computeAndCertifyP1TwistingCohomologyF2(-2);
    const o0F2 = computeAndCertifyP1TwistingCohomologyF2(0);
    const o2F2 = computeAndCertifyP1TwistingCohomologyF2(2);
    const om2Q = computeAndCertifyP1TwistingCohomologyQ(-2);

    defCore('Geometry.P1_Om2_d0_F2', matF2, reifyMatrix(F2FieldReifySpec, om2F2.cechBlock.d0Matrix));
    defCore('Geometry.P1_Om2_D_F2', matF2, reifyMatrix(F2FieldReifySpec, om2F2.snf.D));
    defCore('Geometry.P1_O0_d0_F2', matF2, reifyMatrix(F2FieldReifySpec, o0F2.cechBlock.d0Matrix));
    defCore('Geometry.P1_O0_D_F2', matF2, reifyMatrix(F2FieldReifySpec, o0F2.snf.D));
    defCore('Geometry.P1_O2_d0_F2', matF2, reifyMatrix(F2FieldReifySpec, o2F2.cechBlock.d0Matrix));
    defCore('Geometry.P1_O2_D_F2', matF2, reifyMatrix(F2FieldReifySpec, o2F2.snf.D));
    defCore('Geometry.P1_Om2_d0_Q', matQ, reifyMatrix(RatFieldReifySpec, om2Q.cechBlock.d0Matrix));
    defCore('Geometry.P1_Om2_D_Q', matQ, reifyMatrix(RatFieldReifySpec, om2Q.snf.D));
  }

  void listLit;
  void natLit;
  void piHapply;
  return installGeometryTacticsOnly(env);
}

/**
 * Attach the `.en` `cas_cech_p1` tactic handler to an `ElabEnv`
 * (used both during fresh elaboration and when hydrating `Algebra.Geometry`
 * and downstream modules from a verified Core snapshot).
 */
export function installGeometryTacticsOnly(env: ElabEnv): ElabEnv {
  env.registerTactic('cas_cech_p1', (state: ProofState) => {
    while (state.goals.length > 0 && state.goals[0]!.targetTy.tag === 'v-pi-grpd') {
      T.intro()(state);
    }
    if (
      trySolveBasisChangeGoalWithSpec(state, F2FieldReifySpec) ||
      trySolveBasisChangeGoalWithSpec(state, RatFieldReifySpec)
    ) {
      return;
    }
    T.rfl()(state);
    if (state.goals.length > 0) {
      throw new EndashElabError('TACTIC_FAILURE', "'cas_cech_p1' could not solve Čech goal");
    }
  });

  return env;
}
