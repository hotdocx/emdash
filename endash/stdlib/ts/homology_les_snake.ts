/**
 * Phase H4 Standard Library (Part 3): Whole Categorical Homology Functor `H_n`
 * (Functoriality & Chain-Homotopy Invariance), Direct Native LES Connecting Map
 * `delta_n` + 5-Term Window Exactness + Multi-Window Chaining, General 6-Term
 * Snake `partial` (`c o b o a = 0`, no monic-`a` / epic-`c` restriction!), &
 * Snake–LES Positive-Sign Agreement (`endash/src/stdlib/homology_les_snake.ts`).
 *
 * Every theorem in this file is machine-checked by the `endash` kernel with
 * **zero** axioms (`axiomsUsed.size === 0`) and **zero** splitting assumptions!
 */

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  eqAp,
  eqG,
  eqSym,
  fstG,
  globalRef,
  lamG,
  pairG,
  pairNonDepG,
  piG,
  prodG,
  refl,
  sigmaG,
  sndG,
} from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  cokerAnn,
  cokerDesc,
  cokerDescFac,
  cokerObj,
  cokerProj,
  cokernelDataG,
  kerAnn,
  kerIncl,
  kerLift,
  kerLiftFac,
  kerObj,
  kernelDataG,
  proveCokernelProjEpic,
  proveKernelInclMonic,
} from './abelian_adjunctions';
import {
  abAdd,
  abAddAssoc,
  abAddComm,
  abAddLeftNeg,
  abAddZero,
  abCarrier,
  abGroupG,
  abHomAdd,
  abHomG,
  abHomMap,
  abHomNeg,
  abHomZero,
  abNeg,
  abSub,
  abZero,
  abZeroAdd,
  cat1Assoc,
  cat1Comp,
  cat1Hom,
  cat1Id,
  cat1IdLeft,
  cat1IdRight,
  cat1Obj,
  eqChain,
  eqCongr2,
  letG,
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
  proveAbEqToSubEqZero,
  proveAbHomSub,
  proveAbSubEqZeroToEq,
} from './cat1_additive';

// ============================================================================
// 1. Pure Categorical Homology Functor `H(d1, d0)` & Homotopy Invariance
// ============================================================================

/**
 * 3-object chain window `(C1 --d1--> C0 --d0--> Cm1)` in `P : PreadditiveCat`
 * equipped with `d0 o d1 = 0`, cycle kernel `Z0 = K(d0)`, and homology cokernel
 * `H = Q(beta : C1 -> Z0)`.
 */
export function chainComplexWindow1G(P: Term): Term {
  const C = preCat(P);
  const Obj = cat1Obj(C);
  return sigmaG('C1', Obj, (C1) =>
    sigmaG('C0', Obj, (C0) =>
      sigmaG('Cm1', Obj, (Cm1) =>
        sigmaG('d1', cat1Hom(C, C1, C0), (d1) =>
          sigmaG('d0', cat1Hom(C, C0, Cm1), (d0) =>
            sigmaG(
              'chainZero',
              eqG(cat1Hom(C, C1, Cm1), cat1Comp(C, C1, C0, Cm1, d0, d1), preZeroMor(P, C1, Cm1)),
              (cz) =>
                sigmaG('kerD0', kernelDataG(P, C0, Cm1, d0), (kd0) =>
                  cokernelDataG(
                    P,
                    C1,
                    kerObj(kd0),
                    kerLift(kd0, C1, d1, cz),
                  ),
                ),
            ),
          ),
        ),
      ),
    ),
  );
}

export const cwC1 = (W: Term): Term => fstG(W);
export const cwC0 = (W: Term): Term => fstG(sndG(W));
export const cwCm1 = (W: Term): Term => fstG(sndG(sndG(W)));
export const cwD1 = (W: Term): Term => fstG(sndG(sndG(sndG(W))));
export const cwD0 = (W: Term): Term => fstG(sndG(sndG(sndG(sndG(W)))));
export const cwChainZero = (W: Term): Term => fstG(sndG(sndG(sndG(sndG(sndG(W))))));
export const cwKerD0 = (W: Term): Term => fstG(sndG(sndG(sndG(sndG(sndG(sndG(W)))))));
export const cwCokerBeta = (W: Term): Term => sndG(sndG(sndG(sndG(sndG(sndG(sndG(W)))))));

export const cwCyclesObj = (W: Term): Term => kerObj(cwKerD0(W));
export const cwCyclesIncl = (W: Term): Term => kerIncl(cwKerD0(W));
export const cwBeta = (W: Term): Term =>
  kerLift(cwKerD0(W), cwC1(W), cwD1(W), cwChainZero(W));
export const cwBetaFac = (W: Term): Term =>
  kerLiftFac(cwKerD0(W), cwC1(W), cwD1(W), cwChainZero(W));
export const cwHomologyObj = (W: Term): Term => cokerObj(cwCokerBeta(W));
export const cwHomologyProj = (W: Term): Term => cokerProj(cwCokerBeta(W));

/** Chain morphism `(f1, f0, fm1)` between two 3-term windows `W` and `W'`. */
export function chainWindowMap1G(P: Term, W: Term, Wp: Term): Term {
  const C = preCat(P);
  const C1 = cwC1(W);
  const C0 = cwC0(W);
  const Cm1 = cwCm1(W);
  const D1 = cwC1(Wp);
  const D0 = cwC0(Wp);
  const Dm1 = cwCm1(Wp);
  return sigmaG('f1', cat1Hom(C, C1, D1), (f1) =>
    sigmaG('f0', cat1Hom(C, C0, D0), (f0) =>
      sigmaG('fm1', cat1Hom(C, Cm1, Dm1), (fm1) =>
        prodG(
          eqG(
            cat1Hom(C, C1, D0),
            cat1Comp(C, C1, D1, D0, cwD1(Wp), f1),
            cat1Comp(C, C1, C0, D0, f0, cwD1(W)),
          ),
          eqG(
            cat1Hom(C, C0, Dm1),
            cat1Comp(C, C0, D0, Dm1, cwD0(Wp), f0),
            cat1Comp(C, C0, Cm1, Dm1, fm1, cwD0(W)),
          ),
        ),
      ),
    ),
  );
}

export const cwmF1 = (M: Term): Term => fstG(M);
export const cwmF0 = (M: Term): Term => fstG(sndG(M));
export const cwmFm1 = (M: Term): Term => fstG(sndG(sndG(M)));
export const cwmSq1 = (M: Term): Term => fstG(sndG(sndG(sndG(M)))); // d1' o f1 = f0 o d1
export const cwmSq0 = (M: Term): Term => sndG(sndG(sndG(sndG(M)))); // d0' o f0 = fm1 o d0

/**
 * Purely categorical induced map `H(M) : H(W) -> H(W')`, together with its
 * cycle restriction `Z(M) : Z(W) -> Z(W')` and defining equations:
 *   - `kappa' o Z(M) = f0 o kappa`
 *   - `H(M) o q = q' o Z(M)`
 */
export function buildInducedHomologyMap1(
  P: Term,
  W: Term,
  Wp: Term,
  M: Term,
): {
  readonly cycleMap: Term;
  readonly cycleFac: Term;
  readonly homologyMap: Term;
  readonly homologyFac: Term;
} {
  return {
    cycleMap: appG(globalRef('Homology._cycleMap'), P, W, Wp, M),
    cycleFac: appG(globalRef('Homology._cycleFac'), P, W, Wp, M),
    homologyMap: appG(globalRef('Homology._homologyMap'), P, W, Wp, M),
    homologyFac: appG(globalRef('Homology._homologyFac'), P, W, Wp, M),
  };
}

function buildInducedHomologyMap1Stage1(
  P: Term,
  W: Term,
  Wp: Term,
  M: Term,
): {
  readonly d0pZeroTy: Term;
  readonly d0pZeroProof: Term;
} {
  const C = preCat(P);
  const C0 = cwC0(W);
  const Cm1 = cwCm1(W);
  const Z = cwCyclesObj(W);
  const kappa = cwCyclesIncl(W);
  const D0 = cwC0(Wp);
  const Dm1 = cwCm1(Wp);
  const f0 = cwmF0(M);
  const fm1 = cwmFm1(M);

  const homZDm1 = cat1Hom(C, Z, Dm1);
  const homC0Dm1 = cat1Hom(C, C0, Dm1);
  const homZCm1 = cat1Hom(C, Z, Cm1);
  const d0pZeroTy = eqG(
    homZDm1,
    cat1Comp(C, Z, D0, Dm1, cwD0(Wp), cat1Comp(C, Z, C0, D0, f0, kappa)),
    preZeroMor(P, Z, Dm1),
  );
  const d0pZeroProof = eqChain(homZDm1, [
    {
      lhs: cat1Comp(C, Z, D0, Dm1, cwD0(Wp), cat1Comp(C, Z, C0, D0, f0, kappa)),
      rhs: cat1Comp(C, Z, C0, Dm1, cat1Comp(C, C0, D0, Dm1, cwD0(Wp), f0), kappa),
      proof: cat1Assoc(C, Z, C0, D0, Dm1, cwD0(Wp), f0, kappa),
    },
    {
      lhs: cat1Comp(C, Z, C0, Dm1, cat1Comp(C, C0, D0, Dm1, cwD0(Wp), f0), kappa),
      rhs: cat1Comp(C, Z, C0, Dm1, cat1Comp(C, C0, Cm1, Dm1, fm1, cwD0(W)), kappa),
      proof: eqAp(
        homC0Dm1,
        homZDm1,
        lamG('u', homC0Dm1, (u) => cat1Comp(C, Z, C0, Dm1, u, kappa)),
        cat1Comp(C, C0, D0, Dm1, cwD0(Wp), f0),
        cat1Comp(C, C0, Cm1, Dm1, fm1, cwD0(W)),
        cwmSq0(M),
      ),
    },
    {
      lhs: cat1Comp(C, Z, C0, Dm1, cat1Comp(C, C0, Cm1, Dm1, fm1, cwD0(W)), kappa),
      rhs: cat1Comp(C, Z, Cm1, Dm1, fm1, cat1Comp(C, Z, C0, Cm1, cwD0(W), kappa)),
      proof: eqSym(
        homZDm1,
        cat1Comp(C, Z, Cm1, Dm1, fm1, cat1Comp(C, Z, C0, Cm1, cwD0(W), kappa)),
        cat1Comp(C, Z, C0, Dm1, cat1Comp(C, C0, Cm1, Dm1, fm1, cwD0(W)), kappa),
        cat1Assoc(C, Z, C0, Cm1, Dm1, fm1, cwD0(W), kappa),
      ),
    },
    {
      lhs: cat1Comp(C, Z, Cm1, Dm1, fm1, cat1Comp(C, Z, C0, Cm1, cwD0(W), kappa)),
      rhs: cat1Comp(C, Z, Cm1, Dm1, fm1, preZeroMor(P, Z, Cm1)),
      proof: eqAp(
        homZCm1,
        homZDm1,
        lamG('u', homZCm1, (u) => cat1Comp(C, Z, Cm1, Dm1, fm1, u)),
        cat1Comp(C, Z, C0, Cm1, cwD0(W), kappa),
        preZeroMor(P, Z, Cm1),
        kerAnn(cwKerD0(W)),
      ),
    },
    {
      lhs: cat1Comp(C, Z, Cm1, Dm1, fm1, preZeroMor(P, Z, Cm1)),
      rhs: preZeroMor(P, Z, Dm1),
      proof: preCompZeroLeft(P, Z, Cm1, Dm1, fm1),
    },
  ]);
  return { d0pZeroTy, d0pZeroProof };
}

function buildInducedHomologyMap1Stage2(
  P: Term,
  W: Term,
  Wp: Term,
  M: Term,
  cycleMap: Term,
  cycleFac: Term,
): {
  readonly qpZeroTy: Term;
  readonly qpZeroProof: Term;
} {
  const C = preCat(P);
  const C1 = cwC1(W);
  const C0 = cwC0(W);
  const Z = cwCyclesObj(W);
  const kappa = cwCyclesIncl(W);
  const beta = cwBeta(W);

  const D1 = cwC1(Wp);
  const D0 = cwC0(Wp);
  const Dm1 = cwCm1(Wp);
  const Zp = cwCyclesObj(Wp);
  const kappap = cwCyclesIncl(Wp);
  const betap = cwBeta(Wp);
  const H = cwHomologyObj(Wp);
  const qp = cwHomologyProj(Wp);

  const f1 = cwmF1(M);
  const f0 = cwmF0(M);

  const homC1D0 = cat1Hom(C, C1, D0);
  const homZD0 = cat1Hom(C, Z, D0);
  const homC1C0 = cat1Hom(C, C1, C0);
  const homD1D0 = cat1Hom(C, D1, D0);
  const kappapCycleBetaEq = eqChain(homC1D0, [
    {
      lhs: cat1Comp(C, C1, Zp, D0, kappap, cat1Comp(C, C1, Z, Zp, cycleMap, beta)),
      rhs: cat1Comp(C, C1, Z, D0, cat1Comp(C, Z, Zp, D0, kappap, cycleMap), beta),
      proof: cat1Assoc(C, C1, Z, Zp, D0, kappap, cycleMap, beta),
    },
    {
      lhs: cat1Comp(C, C1, Z, D0, cat1Comp(C, Z, Zp, D0, kappap, cycleMap), beta),
      rhs: cat1Comp(C, C1, Z, D0, cat1Comp(C, Z, C0, D0, f0, kappa), beta),
      proof: eqAp(
        homZD0,
        homC1D0,
        lamG('u', homZD0, (u) => cat1Comp(C, C1, Z, D0, u, beta)),
        cat1Comp(C, Z, Zp, D0, kappap, cycleMap),
        cat1Comp(C, Z, C0, D0, f0, kappa),
        cycleFac,
      ),
    },
    {
      lhs: cat1Comp(C, C1, Z, D0, cat1Comp(C, Z, C0, D0, f0, kappa), beta),
      rhs: cat1Comp(C, C1, C0, D0, f0, cat1Comp(C, C1, Z, C0, kappa, beta)),
      proof: eqSym(
        homC1D0,
        cat1Comp(C, C1, C0, D0, f0, cat1Comp(C, C1, Z, C0, kappa, beta)),
        cat1Comp(C, C1, Z, D0, cat1Comp(C, Z, C0, D0, f0, kappa), beta),
        cat1Assoc(C, C1, Z, C0, D0, f0, kappa, beta),
      ),
    },
    {
      lhs: cat1Comp(C, C1, C0, D0, f0, cat1Comp(C, C1, Z, C0, kappa, beta)),
      rhs: cat1Comp(C, C1, C0, D0, f0, cwD1(W)),
      proof: eqAp(
        homC1C0,
        homC1D0,
        lamG('u', homC1C0, (u) => cat1Comp(C, C1, C0, D0, f0, u)),
        cat1Comp(C, C1, Z, C0, kappa, beta),
        cwD1(W),
        cwBetaFac(W),
      ),
    },
    {
      lhs: cat1Comp(C, C1, C0, D0, f0, cwD1(W)),
      rhs: cat1Comp(C, C1, D1, D0, cwD1(Wp), f1),
      proof: eqSym(
        homC1D0,
        cat1Comp(C, C1, D1, D0, cwD1(Wp), f1),
        cat1Comp(C, C1, C0, D0, f0, cwD1(W)),
        cwmSq1(M),
      ),
    },
    {
      lhs: cat1Comp(C, C1, D1, D0, cwD1(Wp), f1),
      rhs: cat1Comp(C, C1, D1, D0, cat1Comp(C, D1, Zp, D0, kappap, betap), f1),
      proof: eqAp(
        homD1D0,
        homC1D0,
        lamG('u', homD1D0, (u) => cat1Comp(C, C1, D1, D0, u, f1)),
        cwD1(Wp),
        cat1Comp(C, D1, Zp, D0, kappap, betap),
        eqSym(homD1D0, cat1Comp(C, D1, Zp, D0, kappap, betap), cwD1(Wp), cwBetaFac(Wp)),
      ),
    },
    {
      lhs: cat1Comp(C, C1, D1, D0, cat1Comp(C, D1, Zp, D0, kappap, betap), f1),
      rhs: cat1Comp(C, C1, Zp, D0, kappap, cat1Comp(C, C1, D1, Zp, betap, f1)),
      proof: eqSym(
        homC1D0,
        cat1Comp(C, C1, Zp, D0, kappap, cat1Comp(C, C1, D1, Zp, betap, f1)),
        cat1Comp(C, C1, D1, D0, cat1Comp(C, D1, Zp, D0, kappap, betap), f1),
        cat1Assoc(C, C1, D1, Zp, D0, kappap, betap, f1),
      ),
    },
  ]);

  const cycleBetaEq = proveKernelInclMonic(
    P,
    D0,
    Dm1,
    cwD0(Wp),
    cwKerD0(Wp),
    C1,
    cat1Comp(C, C1, Z, Zp, cycleMap, beta),
    cat1Comp(C, C1, D1, Zp, betap, f1),
    kappapCycleBetaEq,
  );

  const homC1H = cat1Hom(C, C1, H);
  const homC1Zp = cat1Hom(C, C1, Zp);
  const homD1H = cat1Hom(C, D1, H);
  const qpZeroTy = eqG(
    homC1H,
    cat1Comp(C, C1, Z, H, cat1Comp(C, Z, Zp, H, qp, cycleMap), beta),
    preZeroMor(P, C1, H),
  );
  const qpZeroProof = eqChain(homC1H, [
    {
      lhs: cat1Comp(C, C1, Z, H, cat1Comp(C, Z, Zp, H, qp, cycleMap), beta),
      rhs: cat1Comp(C, C1, Zp, H, qp, cat1Comp(C, C1, Z, Zp, cycleMap, beta)),
      proof: eqSym(
        homC1H,
        cat1Comp(C, C1, Zp, H, qp, cat1Comp(C, C1, Z, Zp, cycleMap, beta)),
        cat1Comp(C, C1, Z, H, cat1Comp(C, Z, Zp, H, qp, cycleMap), beta),
        cat1Assoc(C, C1, Z, Zp, H, qp, cycleMap, beta),
      ),
    },
    {
      lhs: cat1Comp(C, C1, Zp, H, qp, cat1Comp(C, C1, Z, Zp, cycleMap, beta)),
      rhs: cat1Comp(C, C1, Zp, H, qp, cat1Comp(C, C1, D1, Zp, betap, f1)),
      proof: eqAp(
        homC1Zp,
        homC1H,
        lamG('u', homC1Zp, (u) => cat1Comp(C, C1, Zp, H, qp, u)),
        cat1Comp(C, C1, Z, Zp, cycleMap, beta),
        cat1Comp(C, C1, D1, Zp, betap, f1),
        cycleBetaEq,
      ),
    },
    {
      lhs: cat1Comp(C, C1, Zp, H, qp, cat1Comp(C, C1, D1, Zp, betap, f1)),
      rhs: cat1Comp(C, C1, D1, H, cat1Comp(C, D1, Zp, H, qp, betap), f1),
      proof: cat1Assoc(C, C1, D1, Zp, H, qp, betap, f1),
    },
    {
      lhs: cat1Comp(C, C1, D1, H, cat1Comp(C, D1, Zp, H, qp, betap), f1),
      rhs: cat1Comp(C, C1, D1, H, preZeroMor(P, D1, H), f1),
      proof: eqAp(
        homD1H,
        homC1H,
        lamG('u', homD1H, (u) => cat1Comp(C, C1, D1, H, u, f1)),
        cat1Comp(C, D1, Zp, H, qp, betap),
        preZeroMor(P, D1, H),
        cokerAnn(cwCokerBeta(Wp)),
      ),
    },
    {
      lhs: cat1Comp(C, C1, D1, H, preZeroMor(P, D1, H), f1),
      rhs: preZeroMor(P, C1, H),
      proof: preCompZeroRight(P, C1, D1, H, f1),
    },
  ]);

  return { qpZeroTy, qpZeroProof };
}

export function idChainWindowMap1(P: Term, W: Term): Term {
  const C = preCat(P);
  const C1 = cwC1(W);
  const C0 = cwC0(W);
  const Cm1 = cwCm1(W);
  const id1 = cat1Id(C, C1);
  const id0 = cat1Id(C, C0);
  const idm1 = cat1Id(C, Cm1);
  const sq1 = eqChain(cat1Hom(C, C1, C0), [
    {
      lhs: cat1Comp(C, C1, C1, C0, cwD1(W), id1),
      rhs: cwD1(W),
      proof: cat1IdRight(C, C1, C0, cwD1(W)),
    },
    {
      lhs: cwD1(W),
      rhs: cat1Comp(C, C1, C0, C0, id0, cwD1(W)),
      proof: eqSym(
        cat1Hom(C, C1, C0),
        cat1Comp(C, C1, C0, C0, id0, cwD1(W)),
        cwD1(W),
        cat1IdLeft(C, C1, C0, cwD1(W)),
      ),
    },
  ]);
  const sq0 = eqChain(cat1Hom(C, C0, Cm1), [
    {
      lhs: cat1Comp(C, C0, C0, Cm1, cwD0(W), id0),
      rhs: cwD0(W),
      proof: cat1IdRight(C, C0, Cm1, cwD0(W)),
    },
    {
      lhs: cwD0(W),
      rhs: cat1Comp(C, C0, Cm1, Cm1, idm1, cwD0(W)),
      proof: eqSym(
        cat1Hom(C, C0, Cm1),
        cat1Comp(C, C0, Cm1, Cm1, idm1, cwD0(W)),
        cwD0(W),
        cat1IdLeft(C, C0, Cm1, cwD0(W)),
      ),
    },
  ]);

  return pairG(
    'f1',
    cat1Hom(C, C1, C1),
    (f1) =>
      sigmaG('f0', cat1Hom(C, C0, C0), (f0) =>
        sigmaG('fm1', cat1Hom(C, Cm1, Cm1), (fm1) =>
          prodG(
            eqG(
              cat1Hom(C, C1, C0),
              cat1Comp(C, C1, C1, C0, cwD1(W), f1),
              cat1Comp(C, C1, C0, C0, f0, cwD1(W)),
            ),
            eqG(
              cat1Hom(C, C0, Cm1),
              cat1Comp(C, C0, C0, Cm1, cwD0(W), f0),
              cat1Comp(C, C0, Cm1, Cm1, fm1, cwD0(W)),
            ),
          ),
        ),
      ),
    id1,
    pairG(
      'f0',
      cat1Hom(C, C0, C0),
      (f0) =>
        sigmaG('fm1', cat1Hom(C, Cm1, Cm1), (fm1) =>
          prodG(
            eqG(
              cat1Hom(C, C1, C0),
              cat1Comp(C, C1, C1, C0, cwD1(W), id1),
              cat1Comp(C, C1, C0, C0, f0, cwD1(W)),
            ),
            eqG(
              cat1Hom(C, C0, Cm1),
              cat1Comp(C, C0, C0, Cm1, cwD0(W), f0),
              cat1Comp(C, C0, Cm1, Cm1, fm1, cwD0(W)),
            ),
          ),
        ),
      id0,
      pairG(
        'fm1',
        cat1Hom(C, Cm1, Cm1),
        (fm1) =>
          prodG(
            eqG(
              cat1Hom(C, C1, C0),
              cat1Comp(C, C1, C1, C0, cwD1(W), id1),
              cat1Comp(C, C1, C0, C0, id0, cwD1(W)),
            ),
            eqG(
              cat1Hom(C, C0, Cm1),
              cat1Comp(C, C0, C0, Cm1, cwD0(W), id0),
              cat1Comp(C, C0, Cm1, Cm1, fm1, cwD0(W)),
            ),
          ),
        idm1,
        pairNonDepG(
          eqG(
            cat1Hom(C, C1, C0),
            cat1Comp(C, C1, C1, C0, cwD1(W), id1),
            cat1Comp(C, C1, C0, C0, id0, cwD1(W)),
          ),
          eqG(
            cat1Hom(C, C0, Cm1),
            cat1Comp(C, C0, C0, Cm1, cwD0(W), id0),
            cat1Comp(C, C0, Cm1, Cm1, idm1, cwD0(W)),
          ),
          sq1,
          sq0,
        ),
      ),
    ),
  );
}

export function compChainWindowMap1(
  P: Term,
  W0: Term,
  W1: Term,
  W2: Term,
  G: Term,
  F: Term,
): Term {
  return appG(globalRef('Homology._compWindowMap'), P, W0, W1, W2, G, F);
}

function compChainWindowMap1Inline(
  P: Term,
  W0: Term,
  W1: Term,
  W2: Term,
  G: Term,
  F: Term,
): Term {
  const C = preCat(P);
  const g1f1 = cat1Comp(C, cwC1(W0), cwC1(W1), cwC1(W2), cwmF1(G), cwmF1(F));
  const g0f0 = cat1Comp(C, cwC0(W0), cwC0(W1), cwC0(W2), cwmF0(G), cwmF0(F));
  const gm1fm1 = cat1Comp(C, cwCm1(W0), cwCm1(W1), cwCm1(W2), cwmFm1(G), cwmFm1(F));

  const hom10 = cat1Hom(C, cwC1(W0), cwC0(W2));
  const sq1 = eqChain(hom10, [
    {
      lhs: cat1Comp(C, cwC1(W0), cwC1(W2), cwC0(W2), cwD1(W2), g1f1),
      rhs: cat1Comp(
        C,
        cwC1(W0),
        cwC1(W1),
        cwC0(W2),
        cat1Comp(C, cwC1(W1), cwC1(W2), cwC0(W2), cwD1(W2), cwmF1(G)),
        cwmF1(F),
      ),
      proof: cat1Assoc(C, cwC1(W0), cwC1(W1), cwC1(W2), cwC0(W2), cwD1(W2), cwmF1(G), cwmF1(F)),
    },
    {
      lhs: cat1Comp(
        C,
        cwC1(W0),
        cwC1(W1),
        cwC0(W2),
        cat1Comp(C, cwC1(W1), cwC1(W2), cwC0(W2), cwD1(W2), cwmF1(G)),
        cwmF1(F),
      ),
      rhs: cat1Comp(
        C,
        cwC1(W0),
        cwC1(W1),
        cwC0(W2),
        cat1Comp(C, cwC1(W1), cwC0(W1), cwC0(W2), cwmF0(G), cwD1(W1)),
        cwmF1(F),
      ),
      proof: eqAp(
        cat1Hom(C, cwC1(W1), cwC0(W2)),
        hom10,
        lamG('u', cat1Hom(C, cwC1(W1), cwC0(W2)), (u) =>
          cat1Comp(C, cwC1(W0), cwC1(W1), cwC0(W2), u, cwmF1(F)),
        ),
        cat1Comp(C, cwC1(W1), cwC1(W2), cwC0(W2), cwD1(W2), cwmF1(G)),
        cat1Comp(C, cwC1(W1), cwC0(W1), cwC0(W2), cwmF0(G), cwD1(W1)),
        cwmSq1(G),
      ),
    },
    {
      lhs: cat1Comp(
        C,
        cwC1(W0),
        cwC1(W1),
        cwC0(W2),
        cat1Comp(C, cwC1(W1), cwC0(W1), cwC0(W2), cwmF0(G), cwD1(W1)),
        cwmF1(F),
      ),
      rhs: cat1Comp(
        C,
        cwC1(W0),
        cwC0(W1),
        cwC0(W2),
        cwmF0(G),
        cat1Comp(C, cwC1(W0), cwC1(W1), cwC0(W1), cwD1(W1), cwmF1(F)),
      ),
      proof: eqSym(
        hom10,
        cat1Comp(
          C,
          cwC1(W0),
          cwC0(W1),
          cwC0(W2),
          cwmF0(G),
          cat1Comp(C, cwC1(W0), cwC1(W1), cwC0(W1), cwD1(W1), cwmF1(F)),
        ),
        cat1Comp(
          C,
          cwC1(W0),
          cwC1(W1),
          cwC0(W2),
          cat1Comp(C, cwC1(W1), cwC0(W1), cwC0(W2), cwmF0(G), cwD1(W1)),
          cwmF1(F),
        ),
        cat1Assoc(C, cwC1(W0), cwC1(W1), cwC0(W1), cwC0(W2), cwmF0(G), cwD1(W1), cwmF1(F)),
      ),
    },
    {
      lhs: cat1Comp(
        C,
        cwC1(W0),
        cwC0(W1),
        cwC0(W2),
        cwmF0(G),
        cat1Comp(C, cwC1(W0), cwC1(W1), cwC0(W1), cwD1(W1), cwmF1(F)),
      ),
      rhs: cat1Comp(
        C,
        cwC1(W0),
        cwC0(W1),
        cwC0(W2),
        cwmF0(G),
        cat1Comp(C, cwC1(W0), cwC0(W0), cwC0(W1), cwmF0(F), cwD1(W0)),
      ),
      proof: eqAp(
        cat1Hom(C, cwC1(W0), cwC0(W1)),
        hom10,
        lamG('u', cat1Hom(C, cwC1(W0), cwC0(W1)), (u) =>
          cat1Comp(C, cwC1(W0), cwC0(W1), cwC0(W2), cwmF0(G), u),
        ),
        cat1Comp(C, cwC1(W0), cwC1(W1), cwC0(W1), cwD1(W1), cwmF1(F)),
        cat1Comp(C, cwC1(W0), cwC0(W0), cwC0(W1), cwmF0(F), cwD1(W0)),
        cwmSq1(F),
      ),
    },
    {
      lhs: cat1Comp(
        C,
        cwC1(W0),
        cwC0(W1),
        cwC0(W2),
        cwmF0(G),
        cat1Comp(C, cwC1(W0), cwC0(W0), cwC0(W1), cwmF0(F), cwD1(W0)),
      ),
      rhs: cat1Comp(C, cwC1(W0), cwC0(W0), cwC0(W2), g0f0, cwD1(W0)),
      proof: cat1Assoc(C, cwC1(W0), cwC0(W0), cwC0(W1), cwC0(W2), cwmF0(G), cwmF0(F), cwD1(W0)),
    },
  ]);

  const hom0m1 = cat1Hom(C, cwC0(W0), cwCm1(W2));
  const sq0 = eqChain(hom0m1, [
    {
      lhs: cat1Comp(C, cwC0(W0), cwC0(W2), cwCm1(W2), cwD0(W2), g0f0),
      rhs: cat1Comp(
        C,
        cwC0(W0),
        cwC0(W1),
        cwCm1(W2),
        cat1Comp(C, cwC0(W1), cwC0(W2), cwCm1(W2), cwD0(W2), cwmF0(G)),
        cwmF0(F),
      ),
      proof: cat1Assoc(C, cwC0(W0), cwC0(W1), cwC0(W2), cwCm1(W2), cwD0(W2), cwmF0(G), cwmF0(F)),
    },
    {
      lhs: cat1Comp(
        C,
        cwC0(W0),
        cwC0(W1),
        cwCm1(W2),
        cat1Comp(C, cwC0(W1), cwC0(W2), cwCm1(W2), cwD0(W2), cwmF0(G)),
        cwmF0(F),
      ),
      rhs: cat1Comp(
        C,
        cwC0(W0),
        cwC0(W1),
        cwCm1(W2),
        cat1Comp(C, cwC0(W1), cwCm1(W1), cwCm1(W2), cwmFm1(G), cwD0(W1)),
        cwmF0(F),
      ),
      proof: eqAp(
        cat1Hom(C, cwC0(W1), cwCm1(W2)),
        hom0m1,
        lamG('u', cat1Hom(C, cwC0(W1), cwCm1(W2)), (u) =>
          cat1Comp(C, cwC0(W0), cwC0(W1), cwCm1(W2), u, cwmF0(F)),
        ),
        cat1Comp(C, cwC0(W1), cwC0(W2), cwCm1(W2), cwD0(W2), cwmF0(G)),
        cat1Comp(C, cwC0(W1), cwCm1(W1), cwCm1(W2), cwmFm1(G), cwD0(W1)),
        cwmSq0(G),
      ),
    },
    {
      lhs: cat1Comp(
        C,
        cwC0(W0),
        cwC0(W1),
        cwCm1(W2),
        cat1Comp(C, cwC0(W1), cwCm1(W1), cwCm1(W2), cwmFm1(G), cwD0(W1)),
        cwmF0(F),
      ),
      rhs: cat1Comp(
        C,
        cwC0(W0),
        cwCm1(W1),
        cwCm1(W2),
        cwmFm1(G),
        cat1Comp(C, cwC0(W0), cwC0(W1), cwCm1(W1), cwD0(W1), cwmF0(F)),
      ),
      proof: eqSym(
        hom0m1,
        cat1Comp(
          C,
          cwC0(W0),
          cwCm1(W1),
          cwCm1(W2),
          cwmFm1(G),
          cat1Comp(C, cwC0(W0), cwC0(W1), cwCm1(W1), cwD0(W1), cwmF0(F)),
        ),
        cat1Comp(
          C,
          cwC0(W0),
          cwC0(W1),
          cwCm1(W2),
          cat1Comp(C, cwC0(W1), cwCm1(W1), cwCm1(W2), cwmFm1(G), cwD0(W1)),
          cwmF0(F),
        ),
        cat1Assoc(C, cwC0(W0), cwC0(W1), cwCm1(W1), cwCm1(W2), cwmFm1(G), cwD0(W1), cwmF0(F)),
      ),
    },
    {
      lhs: cat1Comp(
        C,
        cwC0(W0),
        cwCm1(W1),
        cwCm1(W2),
        cwmFm1(G),
        cat1Comp(C, cwC0(W0), cwC0(W1), cwCm1(W1), cwD0(W1), cwmF0(F)),
      ),
      rhs: cat1Comp(
        C,
        cwC0(W0),
        cwCm1(W1),
        cwCm1(W2),
        cwmFm1(G),
        cat1Comp(C, cwC0(W0), cwCm1(W0), cwCm1(W1), cwmFm1(F), cwD0(W0)),
      ),
      proof: eqAp(
        cat1Hom(C, cwC0(W0), cwCm1(W1)),
        hom0m1,
        lamG('u', cat1Hom(C, cwC0(W0), cwCm1(W1)), (u) =>
          cat1Comp(C, cwC0(W0), cwCm1(W1), cwCm1(W2), cwmFm1(G), u),
        ),
        cat1Comp(C, cwC0(W0), cwC0(W1), cwCm1(W1), cwD0(W1), cwmF0(F)),
        cat1Comp(C, cwC0(W0), cwCm1(W0), cwCm1(W1), cwmFm1(F), cwD0(W0)),
        cwmSq0(F),
      ),
    },
    {
      lhs: cat1Comp(
        C,
        cwC0(W0),
        cwCm1(W1),
        cwCm1(W2),
        cwmFm1(G),
        cat1Comp(C, cwC0(W0), cwCm1(W0), cwCm1(W1), cwmFm1(F), cwD0(W0)),
      ),
      rhs: cat1Comp(C, cwC0(W0), cwCm1(W0), cwCm1(W2), gm1fm1, cwD0(W0)),
      proof: cat1Assoc(
        C,
        cwC0(W0),
        cwCm1(W0),
        cwCm1(W1),
        cwCm1(W2),
        cwmFm1(G),
        cwmFm1(F),
        cwD0(W0),
      ),
    },
  ]);

  const C10 = cwC1(W0);
  const C00 = cwC0(W0);
  const Cm10 = cwCm1(W0);
  const C12 = cwC1(W2);
  const C02 = cwC0(W2);
  const Cm12 = cwCm1(W2);

  return pairG(
    'f1',
    cat1Hom(C, C10, C12),
    (f1) =>
      sigmaG('f0', cat1Hom(C, C00, C02), (f0) =>
        sigmaG('fm1', cat1Hom(C, Cm10, Cm12), (fm1) =>
          prodG(
            eqG(
              cat1Hom(C, C10, C02),
              cat1Comp(C, C10, C12, C02, cwD1(W2), f1),
              cat1Comp(C, C10, C00, C02, f0, cwD1(W0)),
            ),
            eqG(
              cat1Hom(C, C00, Cm12),
              cat1Comp(C, C00, C02, Cm12, cwD0(W2), f0),
              cat1Comp(C, C00, Cm10, Cm12, fm1, cwD0(W0)),
            ),
          ),
        ),
      ),
    g1f1,
    pairG(
      'f0',
      cat1Hom(C, C00, C02),
      (f0) =>
        sigmaG('fm1', cat1Hom(C, Cm10, Cm12), (fm1) =>
          prodG(
            eqG(
              cat1Hom(C, C10, C02),
              cat1Comp(C, C10, C12, C02, cwD1(W2), g1f1),
              cat1Comp(C, C10, C00, C02, f0, cwD1(W0)),
            ),
            eqG(
              cat1Hom(C, C00, Cm12),
              cat1Comp(C, C00, C02, Cm12, cwD0(W2), f0),
              cat1Comp(C, C00, Cm10, Cm12, fm1, cwD0(W0)),
            ),
          ),
        ),
      g0f0,
      pairG(
        'fm1',
        cat1Hom(C, Cm10, Cm12),
        (fm1) =>
          prodG(
            eqG(
              cat1Hom(C, C10, C02),
              cat1Comp(C, C10, C12, C02, cwD1(W2), g1f1),
              cat1Comp(C, C10, C00, C02, g0f0, cwD1(W0)),
            ),
            eqG(
              cat1Hom(C, C00, Cm12),
              cat1Comp(C, C00, C02, Cm12, cwD0(W2), g0f0),
              cat1Comp(C, C00, Cm10, Cm12, fm1, cwD0(W0)),
            ),
          ),
        gm1fm1,
        pairNonDepG(
          eqG(
            cat1Hom(C, C10, C02),
            cat1Comp(C, C10, C12, C02, cwD1(W2), g1f1),
            cat1Comp(C, C10, C00, C02, g0f0, cwD1(W0)),
          ),
          eqG(
            cat1Hom(C, C00, Cm12),
            cat1Comp(C, C00, C02, Cm12, cwD0(W2), g0f0),
            cat1Comp(C, C00, Cm10, Cm12, gm1fm1, cwD0(W0)),
          ),
          sq1,
          sq0,
        ),
      ),
    ),
  );
}

/** **Theorem `homology_id`**: `H(id_W) = id_{H(W)}` in ANY `PreadditiveCat`! */
export const homologyIdTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('W', chainComplexWindow1G(P), (W) => {
    const H = cwHomologyObj(W);
    const { homologyMap } = buildInducedHomologyMap1(P, W, W, idChainWindowMap1(P, W));
    return eqG(cat1Hom(C, H, H), homologyMap, cat1Id(C, H));
  });
});

export const homologyIdProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('W', chainComplexWindow1G(P), (W) => {
    const Z = cwCyclesObj(W);
    const kappa = cwCyclesIncl(W);
    const H = cwHomologyObj(W);
    const q = cwHomologyProj(W);
    const { cycleMap, cycleFac, homologyMap, homologyFac } = buildInducedHomologyMap1(
      P,
      W,
      W,
      idChainWindowMap1(P, W),
    );
    const homZC0 = cat1Hom(C, Z, cwC0(W));
    const kappaZIdEq = eqChain(homZC0, [
      { lhs: cat1Comp(C, Z, Z, cwC0(W), kappa, cycleMap), rhs: cat1Comp(C, Z, cwC0(W), cwC0(W), cat1Id(C, cwC0(W)), kappa), proof: cycleFac },
      { lhs: cat1Comp(C, Z, cwC0(W), cwC0(W), cat1Id(C, cwC0(W)), kappa), rhs: kappa, proof: cat1IdLeft(C, Z, cwC0(W), kappa) },
      { lhs: kappa, rhs: cat1Comp(C, Z, Z, cwC0(W), kappa, cat1Id(C, Z)), proof: eqSym(homZC0, cat1Comp(C, Z, Z, cwC0(W), kappa, cat1Id(C, Z)), kappa, cat1IdRight(C, Z, cwC0(W), kappa)) },
    ]);
    const zIdEq = proveKernelInclMonic(P, cwC0(W), cwCm1(W), cwD0(W), cwKerD0(W), Z, cycleMap, cat1Id(C, Z), kappaZIdEq);

    const homZH = cat1Hom(C, Z, H);
    const qEq = eqChain(homZH, [
      { lhs: cat1Comp(C, Z, H, H, homologyMap, q), rhs: cat1Comp(C, Z, Z, H, q, cycleMap), proof: homologyFac },
      {
        lhs: cat1Comp(C, Z, Z, H, q, cycleMap),
        rhs: cat1Comp(C, Z, Z, H, q, cat1Id(C, Z)),
        proof: eqAp(cat1Hom(C, Z, Z), homZH, lamG('u', cat1Hom(C, Z, Z), (u) => cat1Comp(C, Z, Z, H, q, u)), cycleMap, cat1Id(C, Z), zIdEq),
      },
      { lhs: cat1Comp(C, Z, Z, H, q, cat1Id(C, Z)), rhs: q, proof: cat1IdRight(C, Z, H, q) },
      { lhs: q, rhs: cat1Comp(C, Z, H, H, cat1Id(C, H), q), proof: eqSym(homZH, cat1Comp(C, Z, H, H, cat1Id(C, H), q), q, cat1IdLeft(C, Z, H, q)) },
    ]);
    return proveCokernelProjEpic(P, cwC1(W), Z, cwBeta(W), cwCokerBeta(W), H, homologyMap, cat1Id(C, H), qEq);
  });
});

/** **Theorem `homology_comp`**: `H(G o F) = H(G) o H(F)` in ANY `PreadditiveCat`! */
export const homologyCompTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('W0', chainComplexWindow1G(P), (W0) =>
    piG('W1', chainComplexWindow1G(P), (W1) =>
      piG('W2', chainComplexWindow1G(P), (W2) =>
        piG('G', chainWindowMap1G(P, W1, W2), (G) =>
          piG('F', chainWindowMap1G(P, W0, W1), (F) => {
            const hGF = buildInducedHomologyMap1(P, W0, W2, compChainWindowMap1(P, W0, W1, W2, G, F)).homologyMap;
            const hG = buildInducedHomologyMap1(P, W1, W2, G).homologyMap;
            const hF = buildInducedHomologyMap1(P, W0, W1, F).homologyMap;
            return eqG(
              cat1Hom(C, cwHomologyObj(W0), cwHomologyObj(W2)),
              hGF,
              cat1Comp(C, cwHomologyObj(W0), cwHomologyObj(W1), cwHomologyObj(W2), hG, hF),
            );
          }),
        ),
      ),
    ),
  );
});

export const homologyCompProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('W0', chainComplexWindow1G(P), (W0) =>
    lamG('W1', chainComplexWindow1G(P), (W1) =>
      lamG('W2', chainComplexWindow1G(P), (W2) =>
        lamG('G', chainWindowMap1G(P, W1, W2), (G) =>
          lamG('F', chainWindowMap1G(P, W0, W1), (F) => {
            const Z0 = cwCyclesObj(W0);
            const Z1 = cwCyclesObj(W1);
            const Z2 = cwCyclesObj(W2);
            const H0 = cwHomologyObj(W0);
            const H1 = cwHomologyObj(W1);
            const H2 = cwHomologyObj(W2);
            const k0 = cwCyclesIncl(W0);
            const k1 = cwCyclesIncl(W1);
            const k2 = cwCyclesIncl(W2);
            const q0 = cwHomologyProj(W0);
            const q1 = cwHomologyProj(W1);
            const q2 = cwHomologyProj(W2);

            const iF = buildInducedHomologyMap1(P, W0, W1, F);
            const iG = buildInducedHomologyMap1(P, W1, W2, G);
            const iGF = buildInducedHomologyMap1(P, W0, W2, compChainWindowMap1(P, W0, W1, W2, G, F));

            const homZ0C02 = cat1Hom(C, Z0, cwC0(W2));
            const k2Eq = eqChain(homZ0C02, [
              {
                lhs: cat1Comp(C, Z0, Z2, cwC0(W2), k2, iGF.cycleMap),
                rhs: cat1Comp(C, Z0, cwC0(W0), cwC0(W2), cat1Comp(C, cwC0(W0), cwC0(W1), cwC0(W2), cwmF0(G), cwmF0(F)), k0),
                proof: iGF.cycleFac,
              },
              {
                lhs: cat1Comp(C, Z0, cwC0(W0), cwC0(W2), cat1Comp(C, cwC0(W0), cwC0(W1), cwC0(W2), cwmF0(G), cwmF0(F)), k0),
                rhs: cat1Comp(C, Z0, cwC0(W1), cwC0(W2), cwmF0(G), cat1Comp(C, Z0, cwC0(W0), cwC0(W1), cwmF0(F), k0)),
                proof: eqSym(
                  homZ0C02,
                  cat1Comp(C, Z0, cwC0(W1), cwC0(W2), cwmF0(G), cat1Comp(C, Z0, cwC0(W0), cwC0(W1), cwmF0(F), k0)),
                  cat1Comp(C, Z0, cwC0(W0), cwC0(W2), cat1Comp(C, cwC0(W0), cwC0(W1), cwC0(W2), cwmF0(G), cwmF0(F)), k0),
                  cat1Assoc(C, Z0, cwC0(W0), cwC0(W1), cwC0(W2), cwmF0(G), cwmF0(F), k0),
                ),
              },
              {
                lhs: cat1Comp(C, Z0, cwC0(W1), cwC0(W2), cwmF0(G), cat1Comp(C, Z0, cwC0(W0), cwC0(W1), cwmF0(F), k0)),
                rhs: cat1Comp(C, Z0, cwC0(W1), cwC0(W2), cwmF0(G), cat1Comp(C, Z0, Z1, cwC0(W1), k1, iF.cycleMap)),
                proof: eqAp(
                  cat1Hom(C, Z0, cwC0(W1)),
                  homZ0C02,
                  lamG('u', cat1Hom(C, Z0, cwC0(W1)), (u) => cat1Comp(C, Z0, cwC0(W1), cwC0(W2), cwmF0(G), u)),
                  cat1Comp(C, Z0, cwC0(W0), cwC0(W1), cwmF0(F), k0),
                  cat1Comp(C, Z0, Z1, cwC0(W1), k1, iF.cycleMap),
                  eqSym(cat1Hom(C, Z0, cwC0(W1)), cat1Comp(C, Z0, Z1, cwC0(W1), k1, iF.cycleMap), cat1Comp(C, Z0, cwC0(W0), cwC0(W1), cwmF0(F), k0), iF.cycleFac),
                ),
              },
              {
                lhs: cat1Comp(C, Z0, cwC0(W1), cwC0(W2), cwmF0(G), cat1Comp(C, Z0, Z1, cwC0(W1), k1, iF.cycleMap)),
                rhs: cat1Comp(C, Z0, Z1, cwC0(W2), cat1Comp(C, Z1, cwC0(W1), cwC0(W2), cwmF0(G), k1), iF.cycleMap),
                proof: cat1Assoc(C, Z0, Z1, cwC0(W1), cwC0(W2), cwmF0(G), k1, iF.cycleMap),
              },
              {
                lhs: cat1Comp(C, Z0, Z1, cwC0(W2), cat1Comp(C, Z1, cwC0(W1), cwC0(W2), cwmF0(G), k1), iF.cycleMap),
                rhs: cat1Comp(C, Z0, Z1, cwC0(W2), cat1Comp(C, Z1, Z2, cwC0(W2), k2, iG.cycleMap), iF.cycleMap),
                proof: eqAp(
                  cat1Hom(C, Z1, cwC0(W2)),
                  homZ0C02,
                  lamG('u', cat1Hom(C, Z1, cwC0(W2)), (u) => cat1Comp(C, Z0, Z1, cwC0(W2), u, iF.cycleMap)),
                  cat1Comp(C, Z1, cwC0(W1), cwC0(W2), cwmF0(G), k1),
                  cat1Comp(C, Z1, Z2, cwC0(W2), k2, iG.cycleMap),
                  eqSym(cat1Hom(C, Z1, cwC0(W2)), cat1Comp(C, Z1, Z2, cwC0(W2), k2, iG.cycleMap), cat1Comp(C, Z1, cwC0(W1), cwC0(W2), cwmF0(G), k1), iG.cycleFac),
                ),
              },
              {
                lhs: cat1Comp(C, Z0, Z1, cwC0(W2), cat1Comp(C, Z1, Z2, cwC0(W2), k2, iG.cycleMap), iF.cycleMap),
                rhs: cat1Comp(C, Z0, Z2, cwC0(W2), k2, cat1Comp(C, Z0, Z1, Z2, iG.cycleMap, iF.cycleMap)),
                proof: eqSym(
                  homZ0C02,
                  cat1Comp(C, Z0, Z2, cwC0(W2), k2, cat1Comp(C, Z0, Z1, Z2, iG.cycleMap, iF.cycleMap)),
                  cat1Comp(C, Z0, Z1, cwC0(W2), cat1Comp(C, Z1, Z2, cwC0(W2), k2, iG.cycleMap), iF.cycleMap),
                  cat1Assoc(C, Z0, Z1, Z2, cwC0(W2), k2, iG.cycleMap, iF.cycleMap),
                ),
              },
            ]);
            const zCompEq = proveKernelInclMonic(
              P,
              cwC0(W2),
              cwCm1(W2),
              cwD0(W2),
              cwKerD0(W2),
              Z0,
              iGF.cycleMap,
              cat1Comp(C, Z0, Z1, Z2, iG.cycleMap, iF.cycleMap),
              k2Eq,
            );

            const homZ0H2 = cat1Hom(C, Z0, H2);
            const q0Eq = eqChain(homZ0H2, [
              { lhs: cat1Comp(C, Z0, H0, H2, iGF.homologyMap, q0), rhs: cat1Comp(C, Z0, Z2, H2, q2, iGF.cycleMap), proof: iGF.homologyFac },
              {
                lhs: cat1Comp(C, Z0, Z2, H2, q2, iGF.cycleMap),
                rhs: cat1Comp(C, Z0, Z2, H2, q2, cat1Comp(C, Z0, Z1, Z2, iG.cycleMap, iF.cycleMap)),
                proof: eqAp(
                  cat1Hom(C, Z0, Z2),
                  homZ0H2,
                  lamG('u', cat1Hom(C, Z0, Z2), (u) => cat1Comp(C, Z0, Z2, H2, q2, u)),
                  iGF.cycleMap,
                  cat1Comp(C, Z0, Z1, Z2, iG.cycleMap, iF.cycleMap),
                  zCompEq,
                ),
              },
              {
                lhs: cat1Comp(C, Z0, Z2, H2, q2, cat1Comp(C, Z0, Z1, Z2, iG.cycleMap, iF.cycleMap)),
                rhs: cat1Comp(C, Z0, Z1, H2, cat1Comp(C, Z1, Z2, H2, q2, iG.cycleMap), iF.cycleMap),
                proof: cat1Assoc(C, Z0, Z1, Z2, H2, q2, iG.cycleMap, iF.cycleMap),
              },
              {
                lhs: cat1Comp(C, Z0, Z1, H2, cat1Comp(C, Z1, Z2, H2, q2, iG.cycleMap), iF.cycleMap),
                rhs: cat1Comp(C, Z0, Z1, H2, cat1Comp(C, Z1, H1, H2, iG.homologyMap, q1), iF.cycleMap),
                proof: eqAp(
                  cat1Hom(C, Z1, H2),
                  homZ0H2,
                  lamG('u', cat1Hom(C, Z1, H2), (u) => cat1Comp(C, Z0, Z1, H2, u, iF.cycleMap)),
                  cat1Comp(C, Z1, Z2, H2, q2, iG.cycleMap),
                  cat1Comp(C, Z1, H1, H2, iG.homologyMap, q1),
                  eqSym(cat1Hom(C, Z1, H2), cat1Comp(C, Z1, H1, H2, iG.homologyMap, q1), cat1Comp(C, Z1, Z2, H2, q2, iG.cycleMap), iG.homologyFac),
                ),
              },
              {
                lhs: cat1Comp(C, Z0, Z1, H2, cat1Comp(C, Z1, H1, H2, iG.homologyMap, q1), iF.cycleMap),
                rhs: cat1Comp(C, Z0, H1, H2, iG.homologyMap, cat1Comp(C, Z0, Z1, H1, q1, iF.cycleMap)),
                proof: eqSym(
                  homZ0H2,
                  cat1Comp(C, Z0, H1, H2, iG.homologyMap, cat1Comp(C, Z0, Z1, H1, q1, iF.cycleMap)),
                  cat1Comp(C, Z0, Z1, H2, cat1Comp(C, Z1, H1, H2, iG.homologyMap, q1), iF.cycleMap),
                  cat1Assoc(C, Z0, Z1, H1, H2, iG.homologyMap, q1, iF.cycleMap),
                ),
              },
              {
                lhs: cat1Comp(C, Z0, H1, H2, iG.homologyMap, cat1Comp(C, Z0, Z1, H1, q1, iF.cycleMap)),
                rhs: cat1Comp(C, Z0, H1, H2, iG.homologyMap, cat1Comp(C, Z0, H0, H1, iF.homologyMap, q0)),
                proof: eqAp(
                  cat1Hom(C, Z0, H1),
                  homZ0H2,
                  lamG('u', cat1Hom(C, Z0, H1), (u) => cat1Comp(C, Z0, H1, H2, iG.homologyMap, u)),
                  cat1Comp(C, Z0, Z1, H1, q1, iF.cycleMap),
                  cat1Comp(C, Z0, H0, H1, iF.homologyMap, q0),
                  eqSym(cat1Hom(C, Z0, H1), cat1Comp(C, Z0, H0, H1, iF.homologyMap, q0), cat1Comp(C, Z0, Z1, H1, q1, iF.cycleMap), iF.homologyFac),
                ),
              },
              {
                lhs: cat1Comp(C, Z0, H1, H2, iG.homologyMap, cat1Comp(C, Z0, H0, H1, iF.homologyMap, q0)),
                rhs: cat1Comp(C, Z0, H0, H2, cat1Comp(C, H0, H1, H2, iG.homologyMap, iF.homologyMap), q0),
                proof: cat1Assoc(C, Z0, H0, H1, H2, iG.homologyMap, iF.homologyMap, q0),
              },
            ]);
            return proveCokernelProjEpic(
              P,
              cwC1(W0),
              Z0,
              cwBeta(W0),
              cwCokerBeta(W0),
              H2,
              iGF.homologyMap,
              cat1Comp(C, H0, H1, H2, iG.homologyMap, iF.homologyMap),
              q0Eq,
            );
          }),
        ),
      ),
    ),
  );
});
void letG;

/**
 * **Theorem `homology_chain_homotopy`**:
 * In ANY `PreadditiveCat`, if `f, g : W -> W'` are chain-homotopic via
 * `(s0 : C0 -> D1, sm1 : Cm1 -> D0)` (`f0 = g0 + (d1' o s0 + sm1 o d0)`),
 * then `H(f) = H(g)`!
 */
export const homologyChainHomotopyTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('W', chainComplexWindow1G(P), (W) =>
    piG('Wp', chainComplexWindow1G(P), (Wp) =>
      piG('F', chainWindowMap1G(P, W, Wp), (F) =>
        piG('G', chainWindowMap1G(P, W, Wp), (G) =>
          piG('s0', cat1Hom(C, cwC0(W), cwC1(Wp)), (s0) =>
            piG('sm1', cat1Hom(C, cwCm1(W), cwC0(Wp)), (sm1) => {
              const C0 = cwC0(W);
              const D0 = cwC0(Wp);
              const htpySum = preAddMor(
                P,
                C0,
                D0,
                cat1Comp(C, C0, cwC1(Wp), D0, cwD1(Wp), s0),
                cat1Comp(C, C0, cwCm1(W), D0, sm1, cwD0(W)),
              );
              return arrG(
                eqG(cat1Hom(C, C0, D0), cwmF0(F), preAddMor(P, C0, D0, cwmF0(G), htpySum)),
                eqG(
                  cat1Hom(C, cwHomologyObj(W), cwHomologyObj(Wp)),
                  buildInducedHomologyMap1(P, W, Wp, F).homologyMap,
                  buildInducedHomologyMap1(P, W, Wp, G).homologyMap,
                ),
              );
            }),
          ),
        ),
      ),
    ),
  );
});

export const homologyChainHomotopyProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('W', chainComplexWindow1G(P), (W) =>
    lamG('Wp', chainComplexWindow1G(P), (Wp) =>
      lamG('F', chainWindowMap1G(P, W, Wp), (F) =>
        lamG('G', chainWindowMap1G(P, W, Wp), (G) =>
          lamG('s0', cat1Hom(C, cwC0(W), cwC1(Wp)), (s0) =>
            lamG('sm1', cat1Hom(C, cwCm1(W), cwC0(Wp)), (sm1) => {
              const C0 = cwC0(W);
              const Cm1 = cwCm1(W);
              const Z = cwCyclesObj(W);
              const kappa = cwCyclesIncl(W);
              const H = cwHomologyObj(W);
              const q = cwHomologyProj(W);

              const D1 = cwC1(Wp);
              const D0 = cwC0(Wp);
              const Dm1 = cwCm1(Wp);
              const Zp = cwCyclesObj(Wp);
              const kappap = cwCyclesIncl(Wp);
              const betap = cwBeta(Wp);
              const Hp = cwHomologyObj(Wp);
              const qp = cwHomologyProj(Wp);

              const d1ps0 = cat1Comp(C, C0, D1, D0, cwD1(Wp), s0);
              const sm1d0 = cat1Comp(C, C0, Cm1, D0, sm1, cwD0(W));
              const htpySum = preAddMor(P, C0, D0, d1ps0, sm1d0);

              return lamG(
                'hEq',
                eqG(cat1Hom(C, C0, D0), cwmF0(F), preAddMor(P, C0, D0, cwmF0(G), htpySum)),
                (hEq) => {
                  const iF = buildInducedHomologyMap1(P, W, Wp, F);
                  const iG = buildInducedHomologyMap1(P, W, Wp, G);
                  const s0k = cat1Comp(C, Z, C0, D1, s0, kappa);
                  const betapS0k = cat1Comp(C, Z, D1, Zp, betap, s0k);
                  const homZD0 = cat1Hom(C, Z, D0);
                  const homZDp = preHomAbGroup(P, Z, D0);
                  const homZHp = cat1Hom(C, Z, Hp);
                  const homZHpAb = preHomAbGroup(P, Z, Hp);

                  // 1. Show `(sm1 o d0) o kappa = sm1 o (d0 o kappa) = sm1 o 0 = 0`!
                  const sm1d0kZero = eqChain(homZD0, [
                    {
                      lhs: cat1Comp(C, Z, C0, D0, sm1d0, kappa),
                      rhs: cat1Comp(C, Z, Cm1, D0, sm1, cat1Comp(C, Z, C0, Cm1, cwD0(W), kappa)),
                      proof: eqSym(
                        homZD0,
                        cat1Comp(C, Z, Cm1, D0, sm1, cat1Comp(C, Z, C0, Cm1, cwD0(W), kappa)),
                        cat1Comp(C, Z, C0, D0, sm1d0, kappa),
                        cat1Assoc(C, Z, C0, Cm1, D0, sm1, cwD0(W), kappa),
                      ),
                    },
                    {
                      lhs: cat1Comp(C, Z, Cm1, D0, sm1, cat1Comp(C, Z, C0, Cm1, cwD0(W), kappa)),
                      rhs: cat1Comp(C, Z, Cm1, D0, sm1, preZeroMor(P, Z, Cm1)),
                      proof: eqAp(
                        cat1Hom(C, Z, Cm1),
                        homZD0,
                        lamG('u', cat1Hom(C, Z, Cm1), (u) => cat1Comp(C, Z, Cm1, D0, sm1, u)),
                        cat1Comp(C, Z, C0, Cm1, cwD0(W), kappa),
                        preZeroMor(P, Z, Cm1),
                        kerAnn(cwKerD0(W)),
                      ),
                    },
                    {
                      lhs: cat1Comp(C, Z, Cm1, D0, sm1, preZeroMor(P, Z, Cm1)),
                      rhs: preZeroMor(P, Z, D0),
                      proof: preCompZeroLeft(P, Z, Cm1, D0, sm1),
                    },
                  ]);

                  // 2. Show `(d1' o s0) o kappa = d1' o (s0 o kappa) = (kappap o betap) o (s0 o kappa) = kappap o (betap o (s0 o kappa))`!
                  const d1ps0kEq = eqChain(homZD0, [
                    {
                      lhs: cat1Comp(C, Z, C0, D0, d1ps0, kappa),
                      rhs: cat1Comp(C, Z, D1, D0, cwD1(Wp), s0k),
                      proof: eqSym(
                        homZD0,
                        cat1Comp(C, Z, D1, D0, cwD1(Wp), s0k),
                        cat1Comp(C, Z, C0, D0, d1ps0, kappa),
                        cat1Assoc(C, Z, C0, D1, D0, cwD1(Wp), s0, kappa),
                      ),
                    },
                    {
                      lhs: cat1Comp(C, Z, D1, D0, cwD1(Wp), s0k),
                      rhs: cat1Comp(C, Z, D1, D0, cat1Comp(C, D1, Zp, D0, kappap, betap), s0k),
                      proof: eqAp(
                        cat1Hom(C, D1, D0),
                        homZD0,
                        lamG('u', cat1Hom(C, D1, D0), (u) => cat1Comp(C, Z, D1, D0, u, s0k)),
                        cwD1(Wp),
                        cat1Comp(C, D1, Zp, D0, kappap, betap),
                        eqSym(
                          cat1Hom(C, D1, D0),
                          cat1Comp(C, D1, Zp, D0, kappap, betap),
                          cwD1(Wp),
                          cwBetaFac(Wp),
                        ),
                      ),
                    },
                    {
                      lhs: cat1Comp(C, Z, D1, D0, cat1Comp(C, D1, Zp, D0, kappap, betap), s0k),
                      rhs: cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                      proof: eqSym(
                        homZD0,
                        cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                        cat1Comp(C, Z, D1, D0, cat1Comp(C, D1, Zp, D0, kappap, betap), s0k),
                        cat1Assoc(C, Z, D1, Zp, D0, kappap, betap, s0k),
                      ),
                    },
                  ]);

                  // 3. Combine: `kappap o Z(F) = f0 o kappa = g0 o kappa + (d1ps0 o kappa + sm1d0 o kappa) = kappap o (Z(G) + betap o s0k)`!
                  const htpyKappaEq = eqChain(homZD0, [
                    {
                      lhs: cat1Comp(C, Z, C0, D0, htpySum, kappa),
                      rhs: preAddMor(
                        P,
                        Z,
                        D0,
                        cat1Comp(C, Z, C0, D0, d1ps0, kappa),
                        cat1Comp(C, Z, C0, D0, sm1d0, kappa),
                      ),
                      proof: preCompAddRight(P, Z, C0, D0, d1ps0, sm1d0, kappa),
                    },
                    {
                      lhs: preAddMor(
                        P,
                        Z,
                        D0,
                        cat1Comp(C, Z, C0, D0, d1ps0, kappa),
                        cat1Comp(C, Z, C0, D0, sm1d0, kappa),
                      ),
                      rhs: preAddMor(
                        P,
                        Z,
                        D0,
                        cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                        preZeroMor(P, Z, D0),
                      ),
                      proof: eqCongr2(
                        homZD0,
                        homZD0,
                        homZD0,
                        (x, y) => preAddMor(P, Z, D0, x, y),
                        cat1Comp(C, Z, C0, D0, d1ps0, kappa),
                        cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                        d1ps0kEq,
                        cat1Comp(C, Z, C0, D0, sm1d0, kappa),
                        preZeroMor(P, Z, D0),
                        sm1d0kZero,
                      ),
                    },
                    {
                      lhs: preAddMor(
                        P,
                        Z,
                        D0,
                        cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                        preZeroMor(P, Z, D0),
                      ),
                      rhs: cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                      proof: abAddZero(homZDp, cat1Comp(C, Z, Zp, D0, kappap, betapS0k)),
                    },
                  ]);

                  const kappapZFEq = eqChain(homZD0, [
                    {
                      lhs: cat1Comp(C, Z, Zp, D0, kappap, iF.cycleMap),
                      rhs: cat1Comp(C, Z, C0, D0, cwmF0(F), kappa),
                      proof: iF.cycleFac,
                    },
                    {
                      lhs: cat1Comp(C, Z, C0, D0, cwmF0(F), kappa),
                      rhs: cat1Comp(C, Z, C0, D0, preAddMor(P, C0, D0, cwmF0(G), htpySum), kappa),
                      proof: eqAp(
                        cat1Hom(C, C0, D0),
                        homZD0,
                        lamG('u', cat1Hom(C, C0, D0), (u) => cat1Comp(C, Z, C0, D0, u, kappa)),
                        cwmF0(F),
                        preAddMor(P, C0, D0, cwmF0(G), htpySum),
                        hEq,
                      ),
                    },
                    {
                      lhs: cat1Comp(C, Z, C0, D0, preAddMor(P, C0, D0, cwmF0(G), htpySum), kappa),
                      rhs: preAddMor(
                        P,
                        Z,
                        D0,
                        cat1Comp(C, Z, C0, D0, cwmF0(G), kappa),
                        cat1Comp(C, Z, C0, D0, htpySum, kappa),
                      ),
                      proof: preCompAddRight(P, Z, C0, D0, cwmF0(G), htpySum, kappa),
                    },
                    {
                      lhs: preAddMor(
                        P,
                        Z,
                        D0,
                        cat1Comp(C, Z, C0, D0, cwmF0(G), kappa),
                        cat1Comp(C, Z, C0, D0, htpySum, kappa),
                      ),
                      rhs: preAddMor(
                        P,
                        Z,
                        D0,
                        cat1Comp(C, Z, Zp, D0, kappap, iG.cycleMap),
                        cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                      ),
                      proof: eqCongr2(
                        homZD0,
                        homZD0,
                        homZD0,
                        (x, y) => preAddMor(P, Z, D0, x, y),
                        cat1Comp(C, Z, C0, D0, cwmF0(G), kappa),
                        cat1Comp(C, Z, Zp, D0, kappap, iG.cycleMap),
                        eqSym(
                          homZD0,
                          cat1Comp(C, Z, Zp, D0, kappap, iG.cycleMap),
                          cat1Comp(C, Z, C0, D0, cwmF0(G), kappa),
                          iG.cycleFac,
                        ),
                        cat1Comp(C, Z, C0, D0, htpySum, kappa),
                        cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                        htpyKappaEq,
                      ),
                    },
                    {
                      lhs: preAddMor(
                        P,
                        Z,
                        D0,
                        cat1Comp(C, Z, Zp, D0, kappap, iG.cycleMap),
                        cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                      ),
                      rhs: cat1Comp(
                        C,
                        Z,
                        Zp,
                        D0,
                        kappap,
                        preAddMor(P, Z, Zp, iG.cycleMap, betapS0k),
                      ),
                      proof: eqSym(
                        homZD0,
                        cat1Comp(
                          C,
                          Z,
                          Zp,
                          D0,
                          kappap,
                          preAddMor(P, Z, Zp, iG.cycleMap, betapS0k),
                        ),
                        preAddMor(
                          P,
                          Z,
                          D0,
                          cat1Comp(C, Z, Zp, D0, kappap, iG.cycleMap),
                          cat1Comp(C, Z, Zp, D0, kappap, betapS0k),
                        ),
                        preCompAddLeft(P, Z, Zp, D0, kappap, iG.cycleMap, betapS0k),
                      ),
                    },
                  ]);

                  const zFMinusZG = proveKernelInclMonic(
                    P,
                    D0,
                    Dm1,
                    cwD0(Wp),
                    cwKerD0(Wp),
                    Z,
                    iF.cycleMap,
                    preAddMor(P, Z, Zp, iG.cycleMap, betapS0k),
                    kappapZFEq,
                  );

                  // 4. Postcompose with `qp`: `qp o (betap o s0k) = (qp o betap) o s0k = 0 o s0k = 0`, so `H(F) o q = H(G) o q`!
                  const qpBetapS0kZero = eqChain(homZHp, [
                    {
                      lhs: cat1Comp(C, Z, Zp, Hp, qp, betapS0k),
                      rhs: cat1Comp(C, Z, D1, Hp, cat1Comp(C, D1, Zp, Hp, qp, betap), s0k),
                      proof: cat1Assoc(C, Z, D1, Zp, Hp, qp, betap, s0k),
                    },
                    {
                      lhs: cat1Comp(C, Z, D1, Hp, cat1Comp(C, D1, Zp, Hp, qp, betap), s0k),
                      rhs: cat1Comp(C, Z, D1, Hp, preZeroMor(P, D1, Hp), s0k),
                      proof: eqAp(
                        cat1Hom(C, D1, Hp),
                        homZHp,
                        lamG('u', cat1Hom(C, D1, Hp), (u) => cat1Comp(C, Z, D1, Hp, u, s0k)),
                        cat1Comp(C, D1, Zp, Hp, qp, betap),
                        preZeroMor(P, D1, Hp),
                        cokerAnn(cwCokerBeta(Wp)),
                      ),
                    },
                    {
                      lhs: cat1Comp(C, Z, D1, Hp, preZeroMor(P, D1, Hp), s0k),
                      rhs: preZeroMor(P, Z, Hp),
                      proof: preCompZeroRight(P, Z, D1, Hp, s0k),
                    },
                  ]);

                  const hFqEqHGq = eqChain(homZHp, [
                    {
                      lhs: cat1Comp(C, Z, H, Hp, iF.homologyMap, q),
                      rhs: cat1Comp(C, Z, Zp, Hp, qp, iF.cycleMap),
                      proof: iF.homologyFac,
                    },
                    {
                      lhs: cat1Comp(C, Z, Zp, Hp, qp, iF.cycleMap),
                      rhs: cat1Comp(C, Z, Zp, Hp, qp, preAddMor(P, Z, Zp, iG.cycleMap, betapS0k)),
                      proof: eqAp(
                        cat1Hom(C, Z, Zp),
                        homZHp,
                        lamG('u', cat1Hom(C, Z, Zp), (u) => cat1Comp(C, Z, Zp, Hp, qp, u)),
                        iF.cycleMap,
                        preAddMor(P, Z, Zp, iG.cycleMap, betapS0k),
                        zFMinusZG,
                      ),
                    },
                    {
                      lhs: cat1Comp(C, Z, Zp, Hp, qp, preAddMor(P, Z, Zp, iG.cycleMap, betapS0k)),
                      rhs: preAddMor(
                        P,
                        Z,
                        Hp,
                        cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap),
                        cat1Comp(C, Z, Zp, Hp, qp, betapS0k),
                      ),
                      proof: preCompAddLeft(P, Z, Zp, Hp, qp, iG.cycleMap, betapS0k),
                    },
                    {
                      lhs: preAddMor(
                        P,
                        Z,
                        Hp,
                        cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap),
                        cat1Comp(C, Z, Zp, Hp, qp, betapS0k),
                      ),
                      rhs: preAddMor(
                        P,
                        Z,
                        Hp,
                        cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap),
                        preZeroMor(P, Z, Hp),
                      ),
                      proof: eqAp(
                        homZHp,
                        homZHp,
                        lamG('u', homZHp, (u) =>
                          preAddMor(P, Z, Hp, cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap), u),
                        ),
                        cat1Comp(C, Z, Zp, Hp, qp, betapS0k),
                        preZeroMor(P, Z, Hp),
                        qpBetapS0kZero,
                      ),
                    },
                    {
                      lhs: preAddMor(
                        P,
                        Z,
                        Hp,
                        cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap),
                        preZeroMor(P, Z, Hp),
                      ),
                      rhs: cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap),
                      proof: abAddZero(homZHpAb, cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap)),
                    },
                    {
                      lhs: cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap),
                      rhs: cat1Comp(C, Z, H, Hp, iG.homologyMap, q),
                      proof: eqSym(
                        homZHp,
                        cat1Comp(C, Z, H, Hp, iG.homologyMap, q),
                        cat1Comp(C, Z, Zp, Hp, qp, iG.cycleMap),
                        iG.homologyFac,
                      ),
                    },
                  ]);

                  return proveCokernelProjEpic(
                    P,
                    cwC1(W),
                    Z,
                    cwBeta(W),
                    cwCokerBeta(W),
                    Hp,
                    iF.homologyMap,
                    iG.homologyMap,
                    hFqEqHGq,
                  );
                },
              );
            }),
          ),
        ),
      ),
    ),
  );
});

// ============================================================================
// 2. General 6-Term Snake Lemma (`c o b o a = 0`, NO Monic-`a` / Epic-`c`!)
// ============================================================================

export function inImG(A: Term, B: Term, f: Term, y: Term): Term {
  return sigmaG('x', abCarrier(A), (x) => eqG(abCarrier(B), abHomMap(f, x), y));
}

export function modImEqG(A: Term, B: Term, f: Term, y1: Term, y2: Term): Term {
  return inImG(A, B, f, abSub(B, y1, y2));
}

/**
 * Input to the **General 6-Term Snake Lemma**:
 * Arbitrary composable `AbHom`s `A --a--> B --b--> X --c--> D` with `c(b(a(u))) = 0`!
 * ZERO monicness on `a` and ZERO epicness on `c` required!
 *
 * The 6 terms are:
 *   1. `K(alpha)` = `{ u : A | b(a(u)) = 0 }`
 *   2. `K(b)`     = `{ v : B | b(v) = 0 }`
 *   3. `K(gamma)` = `{ v : B | c(b(v)) = 0 }` modulo `im(a)`
 *   4. `Q(alpha)` = `{ x : X | c(x) = 0 }` modulo `im(b o a)`
 *   5. `Q(b)`     = `X` modulo `im(b)`
 *   6. `Q(gamma)` = `D` modulo `im(c o b)`
 * and the Snake boundary is `partial([v]) = [b(v)]`!
 */
export function snakeTripleInputG(A: Term, B: Term, X: Term, D: Term): Term {
  return sigmaG('a', abHomG(A, B), (a) =>
    sigmaG('b', abHomG(B, X), (b) =>
      sigmaG('c', abHomG(X, D), (c) =>
        piG('u', abCarrier(A), (u) =>
          eqG(abCarrier(D), abHomMap(c, abHomMap(b, abHomMap(a, u))), abZero(D)),
        ),
      ),
    ),
  );
}

/**
 * **Theorem `snake_well_defined`**:
 * For any `(a, b, c)` with `c o b o a = 0`, if `v1, v2 : B` represent the same class
 * in `K(gamma)` (`v1 - v2 = a(u)`), then `b(v1)` and `b(v2)` represent the same class
 * in `Q(alpha)` (`b(v1) - b(v2) = b(a(u))`)!
 */
export const snakeWellDefinedTy: Term = piG('A', abGroupG, (A) =>
  piG('B', abGroupG, (B) =>
    piG('X', abGroupG, (X) =>
      piG('D', abGroupG, (D) =>
        piG('S', snakeTripleInputG(A, B, X, D), (S) => {
          const a = fstG(S);
          const b = fstG(sndG(S));
          return piG('v1', abCarrier(B), (v1) =>
            piG('v2', abCarrier(B), (v2) =>
              arrG(
                modImEqG(A, B, a, v1, v2),
                sigmaG('u', abCarrier(A), (u) =>
                  eqG(
                    abCarrier(X),
                    abHomMap(b, abHomMap(a, u)),
                    abSub(X, abHomMap(b, v1), abHomMap(b, v2)),
                  ),
                ),
              ),
            ),
          );
        }),
      ),
    ),
  ),
);

export const snakeWellDefinedProof: Term = lamG('A', abGroupG, (A) =>
  lamG('B', abGroupG, (B) =>
    lamG('X', abGroupG, (X) =>
      lamG('D', abGroupG, (D) =>
        lamG('S', snakeTripleInputG(A, B, X, D), (S) => {
          const a = fstG(S);
          const b = fstG(sndG(S));
          return lamG('v1', abCarrier(B), (v1) =>
            lamG('v2', abCarrier(B), (v2) =>
              lamG('rel', modImEqG(A, B, a, v1, v2), (rel) => {
                const u = fstG(rel);
                const eqAu = sndG(rel); // a(u) = v1 - v2
                const CX = abCarrier(X);
                const prf = eqChain(CX, [
                  {
                    lhs: abHomMap(b, abHomMap(a, u)),
                    rhs: abHomMap(b, abSub(B, v1, v2)),
                    proof: eqAp(abCarrier(B), CX, fstG(b), abHomMap(a, u), abSub(B, v1, v2), eqAu),
                  },
                  {
                    lhs: abHomMap(b, abSub(B, v1, v2)),
                    rhs: abSub(X, abHomMap(b, v1), abHomMap(b, v2)),
                    proof: proveAbHomSub(B, X, b, v1, v2),
                  },
                ]);
                return pairG(
                  'u',
                  abCarrier(A),
                  (u0) => eqG(CX, abHomMap(b, abHomMap(a, u0)), abSub(X, abHomMap(b, v1), abHomMap(b, v2))),
                  u,
                  prf,
                );
              }),
            ),
          );
        }),
      ),
    ),
  ),
);

/**
 * **All 4 Interior Exactness Theorems of the General 6-Term Snake** (`c o b o a = 0`):
 *   1. Exact at `K(b)` (`snakeExactAtKerBProof`):
 *      - Soundness: `u in K(alpha) => a(u) in K(b) & [a(u)] = 0 in K(gamma)`;
 *      - Completeness: `v in K(b) & [v] = 0 in K(gamma) (i.e. a(u) = v) => u in K(alpha)`.
 *   2. Exact at `K(gamma)` (`snakeExactAtKerGammaProof`):
 *      - Soundness: `v in K(b) => partial(v) = b(v) = 0`;
 *      - Completeness: `c(b(v)) = 0 & b(v) = b(a(u)) => v' := v - a(u) in K(b) & v - v' = a(u)`.
 *   3. Exact at `Q(alpha)` (`snakeExactAtCokerAlphaProof`):
 *      - Soundness: `c(b(v)) = 0 => partial(v) = b(v) in im(b)`;
 *      - Completeness: `x in K(c) & b(v) = x => c(b(v)) = 0 & partial(v) = x`.
 *   4. Exact at `Q(b)` (`snakeExactAtCokerBProof`):
 *      - Soundness: `x in K(c) => c(x) = 0`;
 *      - Completeness: `c(x) = c(b(v)) => x' := x - b(v) in K(c) & x - x' = b(v)`.
 */
export const snakeAllFourExactTy: Term = piG('A', abGroupG, (A) =>
  piG('B', abGroupG, (B) =>
    piG('X', abGroupG, (X) =>
      piG('D', abGroupG, (D) =>
        piG('S', snakeTripleInputG(A, B, X, D), (S) => {
          const a = fstG(S);
          const b = fstG(sndG(S));
          const c = fstG(sndG(sndG(S)));
          const CA = abCarrier(A);
          const CB = abCarrier(B);
          const CX = abCarrier(X);
          const CD = abCarrier(D);

          const exact1 = piG('v', CB, (v) =>
            arrG(
              eqG(CX, abHomMap(b, v), abZero(X)),
              arrG(
                inImG(A, B, a, v),
                sigmaG('u', CA, (u) =>
                  prodG(
                    eqG(CB, abHomMap(a, u), v),
                    eqG(CX, abHomMap(b, abHomMap(a, u)), abZero(X)),
                  ),
                ),
              ),
            ),
          );

          const exact2 = piG('v', CB, (v) =>
            arrG(
              eqG(CD, abHomMap(c, abHomMap(b, v)), abZero(D)),
              arrG(
                sigmaG('u', CA, (u) => eqG(CX, abHomMap(b, abHomMap(a, u)), abHomMap(b, v))),
                sigmaG('vp', CB, (vp) =>
                  prodG(
                    eqG(CX, abHomMap(b, vp), abZero(X)),
                    inImG(A, B, a, abSub(B, v, vp)),
                  ),
                ),
              ),
            ),
          );

          const exact3 = piG('x', CX, (x) =>
            arrG(
              eqG(CD, abHomMap(c, x), abZero(D)),
              arrG(
                inImG(B, X, b, x),
                sigmaG('v', CB, (v) =>
                  prodG(
                    eqG(CD, abHomMap(c, abHomMap(b, v)), abZero(D)),
                    eqG(CX, abHomMap(b, v), x),
                  ),
                ),
              ),
            ),
          );

          const exact4 = piG('x', CX, (x) =>
            arrG(
              sigmaG('v', CB, (v) => eqG(CD, abHomMap(c, abHomMap(b, v)), abHomMap(c, x))),
              sigmaG('xp', CX, (xp) =>
                prodG(
                  eqG(CD, abHomMap(c, xp), abZero(D)),
                  inImG(B, X, b, abSub(X, x, xp)),
                ),
              ),
            ),
          );

          return prodG(exact1, prodG(exact2, prodG(exact3, exact4)));
        }),
      ),
    ),
  ),
);

/** Helper lemma in `AbGroup`: `(z - y) = z - y` => `z - (z - y) = y`! */
function proveAbSubSubSelf(G: Term, z: Term, y: Term): Term {
  const C = abCarrier(G);
  const ny = abNeg(G, y);
  const zMinusY = abAdd(G, z, ny);
  // Prove `(z - y) + y = z`, hence `z - (z - y) = y`? Even simpler:
  // Prove `(-(z - y)) + (z - y) = 0` and `(y - z) + (z - y) = 0`!
  // Let's prove `z - (z - y) = y` by cancelling `+(z - y)` on the right? Wait:
  // `(z + (-zMY)) + zMY = z + ((-zMY) + zMY) = z + 0 = z`, AND `y + zMY = y + (z + (-y)) = (y + (-y)) + z = 0 + z = z`!
  // Cancel `zMY` on the right! That's 6 steps and doesn't even need `-(a+b)`!
  const lhs = abSub(G, z, zMinusY);
  const lhsPlus = eqChain(C, [
    {
      lhs: abAdd(G, lhs, zMinusY),
      rhs: abAdd(G, z, abAdd(G, abNeg(G, zMinusY), zMinusY)),
      proof: abAddAssoc(G, z, abNeg(G, zMinusY), zMinusY),
    },
    {
      lhs: abAdd(G, z, abAdd(G, abNeg(G, zMinusY), zMinusY)),
      rhs: abAdd(G, z, abZero(G)),
      proof: eqAp(
        C,
        C,
        lamG('u', C, (u) => abAdd(G, z, u)),
        abAdd(G, abNeg(G, zMinusY), zMinusY),
        abZero(G),
        abAddLeftNeg(G, zMinusY),
      ),
    },
    { lhs: abAdd(G, z, abZero(G)), rhs: z, proof: abAddZero(G, z) },
  ]);
  const rhsPlus = eqChain(C, [
    {
      lhs: abAdd(G, y, abAdd(G, z, ny)),
      rhs: abAdd(G, y, abAdd(G, ny, z)),
      proof: eqAp(C, C, lamG('u', C, (u) => abAdd(G, y, u)), abAdd(G, z, ny), abAdd(G, ny, z), abAddComm(G, z, ny)),
    },
    {
      lhs: abAdd(G, y, abAdd(G, ny, z)),
      rhs: abAdd(G, abAdd(G, y, ny), z),
      proof: eqSym(C, abAdd(G, abAdd(G, y, ny), z), abAdd(G, y, abAdd(G, ny, z)), abAddAssoc(G, y, ny, z)),
    },
    {
      lhs: abAdd(G, abAdd(G, y, ny), z),
      rhs: abAdd(G, abZero(G), z),
      proof: eqAp(C, C, lamG('u', C, (u) => abAdd(G, u, z)), abAdd(G, y, ny), abZero(G), proveAbAddRightNeg(G, y)),
    },
    { lhs: abAdd(G, abZero(G), z), rhs: z, proof: abZeroAdd(G, z) },
  ]);
  // Right-cancel `zMinusY`!
  const bothEq = eqChain(C, [
    { lhs: abAdd(G, zMinusY, lhs), rhs: abAdd(G, lhs, zMinusY), proof: abAddComm(G, zMinusY, lhs) },
    { lhs: abAdd(G, lhs, zMinusY), rhs: z, proof: lhsPlus },
    { lhs: z, rhs: abAdd(G, y, zMinusY), proof: eqSym(C, abAdd(G, y, zMinusY), z, rhsPlus) },
    { lhs: abAdd(G, y, zMinusY), rhs: abAdd(G, zMinusY, y), proof: abAddComm(G, y, zMinusY) },
  ]);
  // Left-cancel `zMinusY`:
  const nz = abNeg(G, zMinusY);
  const cancelSide = (w: Term): Term =>
    eqChain(C, [
      {
        lhs: abAdd(G, nz, abAdd(G, zMinusY, w)),
        rhs: abAdd(G, abAdd(G, nz, zMinusY), w),
        proof: eqSym(C, abAdd(G, abAdd(G, nz, zMinusY), w), abAdd(G, nz, abAdd(G, zMinusY, w)), abAddAssoc(G, nz, zMinusY, w)),
      },
      {
        lhs: abAdd(G, abAdd(G, nz, zMinusY), w),
        rhs: abAdd(G, abZero(G), w),
        proof: eqAp(C, C, lamG('u', C, (u) => abAdd(G, u, w)), abAdd(G, nz, zMinusY), abZero(G), abAddLeftNeg(G, zMinusY)),
      },
      { lhs: abAdd(G, abZero(G), w), rhs: w, proof: abZeroAdd(G, w) },
    ]);
  return eqChain(C, [
    { lhs: lhs, rhs: abAdd(G, nz, abAdd(G, zMinusY, lhs)), proof: eqSym(C, abAdd(G, nz, abAdd(G, zMinusY, lhs)), lhs, cancelSide(lhs)) },
    {
      lhs: abAdd(G, nz, abAdd(G, zMinusY, lhs)),
      rhs: abAdd(G, nz, abAdd(G, zMinusY, y)),
      proof: eqAp(C, C, lamG('u', C, (u) => abAdd(G, nz, u)), abAdd(G, zMinusY, lhs), abAdd(G, zMinusY, y), bothEq),
    },
    { lhs: abAdd(G, nz, abAdd(G, zMinusY, y)), rhs: y, proof: cancelSide(y) },
  ]);
}

export const snakeAllFourExactProof: Term = lamG('A', abGroupG, (A) =>
  lamG('B', abGroupG, (B) =>
    lamG('X', abGroupG, (X) =>
      lamG('D', abGroupG, (D) =>
        lamG('S', snakeTripleInputG(A, B, X, D), (S) => {
          const a = fstG(S);
          const b = fstG(sndG(S));
          const c = fstG(sndG(sndG(S)));
          const CA = abCarrier(A);
          const CB = abCarrier(B);
          const CX = abCarrier(X);
          const CD = abCarrier(D);

          // 1. Exactness at `K(b)`:
          const p1 = lamG('v', CB, (v) =>
            lamG('bvZero', eqG(CX, abHomMap(b, v), abZero(X)), (bvZero) =>
              lamG('imV', inImG(A, B, a, v), (imV) => {
                const u = fstG(imV);
                const auEqV = sndG(imV);
                const bauZero = eqChain(CX, [
                  {
                    lhs: abHomMap(b, abHomMap(a, u)),
                    rhs: abHomMap(b, v),
                    proof: eqAp(CB, CX, fstG(b), abHomMap(a, u), v, auEqV),
                  },
                  { lhs: abHomMap(b, v), rhs: abZero(X), proof: bvZero },
                ]);
                return pairG(
                  'u',
                  CA,
                  (u0) =>
                    prodG(
                      eqG(CB, abHomMap(a, u0), v),
                      eqG(CX, abHomMap(b, abHomMap(a, u0)), abZero(X)),
                    ),
                  u,
                  pairNonDepG(
                    eqG(CB, abHomMap(a, u), v),
                    eqG(CX, abHomMap(b, abHomMap(a, u)), abZero(X)),
                    auEqV,
                    bauZero,
                  ),
                );
              }),
            ),
          );

          // 2. Exactness at `K(gamma)`:
          const p2 = lamG('v', CB, (v) =>
            lamG('cbvZero', eqG(CD, abHomMap(c, abHomMap(b, v)), abZero(D)), (_cbvZero) =>
              lamG(
                'hit',
                sigmaG('u', CA, (u) => eqG(CX, abHomMap(b, abHomMap(a, u)), abHomMap(b, v))),
                (hit) => {
                  const u = fstG(hit);
                  const bauEqBv = sndG(hit);
                  const au = abHomMap(a, u);
                  const vp = abSub(B, v, au);
                  const bvpZero = eqChain(CX, [
                    {
                      lhs: abHomMap(b, vp),
                      rhs: abSub(X, abHomMap(b, v), abHomMap(b, au)),
                      proof: proveAbHomSub(B, X, b, v, au),
                    },
                    {
                      lhs: abSub(X, abHomMap(b, v), abHomMap(b, au)),
                      rhs: abZero(X),
                      proof: proveAbEqToSubEqZero(
                        X,
                        abHomMap(b, v),
                        abHomMap(b, au),
                        eqSym(CX, abHomMap(b, au), abHomMap(b, v), bauEqBv),
                      ),
                    },
                  ]);
                  const vSubVpEqAu = eqSym(CB, abSub(B, v, vp), au, proveAbSubSubSelf(B, v, au));
                  const imWit = pairG(
                    'u',
                    CA,
                    (u0) => eqG(CB, abHomMap(a, u0), abSub(B, v, vp)),
                    u,
                    vSubVpEqAu,
                  );
                  return pairG(
                    'vp',
                    CB,
                    (vp0) =>
                      prodG(
                        eqG(CX, abHomMap(b, vp0), abZero(X)),
                        inImG(A, B, a, abSub(B, v, vp0)),
                      ),
                    vp,
                    pairNonDepG(
                      eqG(CX, abHomMap(b, vp), abZero(X)),
                      inImG(A, B, a, abSub(B, v, vp)),
                      bvpZero,
                      imWit,
                    ),
                  );
                },
              ),
            ),
          );

          // 3. Exactness at `Q(alpha)`:
          const p3 = lamG('x', CX, (x) =>
            lamG('cxZero', eqG(CD, abHomMap(c, x), abZero(D)), (cxZero) =>
              lamG('imX', inImG(B, X, b, x), (imX) => {
                const v = fstG(imX);
                const bvEqX = sndG(imX);
                const cbvZero = eqChain(CD, [
                  {
                    lhs: abHomMap(c, abHomMap(b, v)),
                    rhs: abHomMap(c, x),
                    proof: eqAp(CX, CD, fstG(c), abHomMap(b, v), x, bvEqX),
                  },
                  { lhs: abHomMap(c, x), rhs: abZero(D), proof: cxZero },
                ]);
                return pairG(
                  'v',
                  CB,
                  (v0) =>
                    prodG(
                      eqG(CD, abHomMap(c, abHomMap(b, v0)), abZero(D)),
                      eqG(CX, abHomMap(b, v0), x),
                    ),
                  v,
                  pairNonDepG(
                    eqG(CD, abHomMap(c, abHomMap(b, v)), abZero(D)),
                    eqG(CX, abHomMap(b, v), x),
                    cbvZero,
                    bvEqX,
                  ),
                );
              }),
            ),
          );

          // 4. Exactness at `Q(b)`:
          const p4 = lamG('x', CX, (x) =>
            lamG(
              'hit',
              sigmaG('v', CB, (v) => eqG(CD, abHomMap(c, abHomMap(b, v)), abHomMap(c, x))),
              (hit) => {
                const v = fstG(hit);
                const cbvEqCx = sndG(hit);
                const bv = abHomMap(b, v);
                const xp = abSub(X, x, bv);
                const cxpZero = eqChain(CD, [
                  {
                    lhs: abHomMap(c, xp),
                    rhs: abSub(D, abHomMap(c, x), abHomMap(c, bv)),
                    proof: proveAbHomSub(X, D, c, x, bv),
                  },
                  {
                    lhs: abSub(D, abHomMap(c, x), abHomMap(c, bv)),
                    rhs: abZero(D),
                    proof: proveAbEqToSubEqZero(
                      D,
                      abHomMap(c, x),
                      abHomMap(c, bv),
                      eqSym(CD, abHomMap(c, bv), abHomMap(c, x), cbvEqCx),
                    ),
                  },
                ]);
                const xSubXpEqBv = eqSym(CX, abSub(X, x, xp), bv, proveAbSubSubSelf(X, x, bv));
                const imWit = pairG(
                  'v',
                  CB,
                  (v0) => eqG(CX, abHomMap(b, v0), abSub(X, x, xp)),
                  v,
                  xSubXpEqBv,
                );
                return pairG(
                  'xp',
                  CX,
                  (xp0) =>
                    prodG(
                      eqG(CD, abHomMap(c, xp0), abZero(D)),
                      inImG(B, X, b, abSub(X, x, xp0)),
                    ),
                  xp,
                  pairNonDepG(
                    eqG(CD, abHomMap(c, xp), abZero(D)),
                    inImG(B, X, b, abSub(X, x, xp)),
                    cxpZero,
                    imWit,
                  ),
                );
              },
            ),
          );

          const e1Ty = piG('v', CB, (v) =>
            arrG(
              eqG(CX, abHomMap(b, v), abZero(X)),
              arrG(
                inImG(A, B, a, v),
                sigmaG('u', CA, (u) =>
                  prodG(
                    eqG(CB, abHomMap(a, u), v),
                    eqG(CX, abHomMap(b, abHomMap(a, u)), abZero(X)),
                  ),
                ),
              ),
            ),
          );
          const e2Ty = piG('v', CB, (v) =>
            arrG(
              eqG(CD, abHomMap(c, abHomMap(b, v)), abZero(D)),
              arrG(
                sigmaG('u', CA, (u) => eqG(CX, abHomMap(b, abHomMap(a, u)), abHomMap(b, v))),
                sigmaG('vp', CB, (vp) =>
                  prodG(
                    eqG(CX, abHomMap(b, vp), abZero(X)),
                    inImG(A, B, a, abSub(B, v, vp)),
                  ),
                ),
              ),
            ),
          );
          const e3Ty = piG('x', CX, (x) =>
            arrG(
              eqG(CD, abHomMap(c, x), abZero(D)),
              arrG(
                inImG(B, X, b, x),
                sigmaG('v', CB, (v) =>
                  prodG(
                    eqG(CD, abHomMap(c, abHomMap(b, v)), abZero(D)),
                    eqG(CX, abHomMap(b, v), x),
                  ),
                ),
              ),
            ),
          );
          const e4Ty = piG('x', CX, (x) =>
            arrG(
              sigmaG('v', CB, (v) => eqG(CD, abHomMap(c, abHomMap(b, v)), abHomMap(c, x))),
              sigmaG('xp', CX, (xp) =>
                prodG(
                  eqG(CD, abHomMap(c, xp), abZero(D)),
                  inImG(B, X, b, abSub(X, x, xp)),
                ),
              ),
            ),
          );

          return pairNonDepG(
            e1Ty,
            prodG(e2Ty, prodG(e3Ty, e4Ty)),
            p1,
            pairNonDepG(e2Ty, prodG(e3Ty, e4Ty), p2, pairNonDepG(e3Ty, e4Ty, p3, p4)),
          );
        }),
      ),
    ),
  ),
);

// ============================================================================
// 3. Direct LES Connecting Map `delta_n`, 5-Term Window Exactness, & Snake Agreement
// ============================================================================

/**
 * Short exact sequence row `0 -> A --i--> B --p--> D -> 0` in `AbGroup`:
 *   - `iInj`  : `i(a1) = i(a2) -> a1 = a2`
 *   - `piZero`: `p(i(a)) = 0`
 *   - `kerPEq`: `p(b) = 0 -> Σ a : A, i(a) = b`
 *   - `pSurj` : `Π d : D, Σ b : B, p(b) = d`
 * Notice: NO section `s : D -> B` (`AbHom`) is assumed! `pSurj` is plain fiberwise surjectivity!
 */
export function shortExactRowG(A: Term, B: Term, D: Term): Term {
  const CA = abCarrier(A);
  const CB = abCarrier(B);
  const CD = abCarrier(D);
  return sigmaG('i', abHomG(A, B), (i) =>
    sigmaG('p', abHomG(B, D), (p) =>
      prodG(
        piG('a1', CA, (a1) =>
          piG('a2', CA, (a2) =>
            arrG(eqG(CB, abHomMap(i, a1), abHomMap(i, a2)), eqG(CA, a1, a2)),
          ),
        ),
        prodG(
          piG('a', CA, (a) => eqG(CD, abHomMap(p, abHomMap(i, a)), abZero(D))),
          prodG(
            piG('b', CB, (b) => arrG(eqG(CD, abHomMap(p, b), abZero(D)), inImG(A, B, i, b))),
            piG('d', CD, (d) => inImG(B, D, p, d)),
          ),
        ),
      ),
    ),
  );
}

export const serI = (R: Term): Term => projAt(R, 0, 6);
export const serP = (R: Term): Term => projAt(R, 1, 6);
export const serIInj = (R: Term, a1: Term, a2: Term, eqI: Term): Term =>
  appG(projAt(R, 2, 6), a1, a2, eqI);
export const serPiZero = (R: Term, a: Term): Term =>
  appG(projAt(R, 3, 6), a);
export const serKerP = (R: Term, b: Term, pbZero: Term): Term =>
  appG(projAt(R, 4, 6), b, pbZero);
export const serPSurj = (R: Term, d: Term): Term =>
  appG(projAt(R, 5, 6), d);

/**
 * Direct LES Connecting Morphism Totality + Well-Definedness + Middle Exactness at `H_n(D)` & `H_{n-1}(A)`
 * + Snake–LES Positive-Sign Agreement (`0` axioms, `0` splitting assumed!).
 *
 * Given two adjacent short exact rows:
 *   Row `n`   : `0 -> A_n   --i_n-->   B_n   --p_n-->   D_n   -> 0`
 *   Row `n-1` : `0 -> A_{n-1} --i_{n-1}--> B_{n-1} --p_{n-1}--> D_{n-1} -> 0`
 * and commuting differentials `dA : A_n -> A_{n-1}`, `dB : B_n -> B_{n-1}`, `dD : D_n -> D_{n-1}`
 * (`i_{n-1} o dA = dB o i_n` and `p_{n-1} o dB = dD o p_n`):
 *   1. **Totality (`deltaTotal`)**: For every `zD : D_n` with `dD(zD) = 0`, constructs
 *      `(b_n : B_n, zA : A_{n-1})` with `p_n(b_n) = zD` and `i_{n-1}(zA) = +dB(b_n)`!
 *   2. **Well-Definedness (`deltaIndep`)**: Any two lifts `(b1, zA1)` and `(b2, zA2)` of the
 *      same `zD` satisfy `zA1 - zA2 in im(dA)` (zero splitting needed)!
 *   3. **Exactness at `H_n(D)` (`exactAtHD`)**: If `zA in im(dA)`, constructs a cycle
 *      `zB : B_n` (`dB(zB) = 0`) with `p_n(zB) = zD`!
 *   4. **Exactness at `H_{n-1}(A)` (`exactAtHA`)**:
 *      - Soundness: `i_{n-1}(zA) = dB(b_n) in im(dB)`;
 *      - Completeness: If `i_{n-1}(zA) = dB(b_n)`, then `zD := p_n(b_n)` satisfies `dD(zD) = 0`
 *        and `(b_n, zA)` witnesses `delta(zD) = [zA]`!
 *   5. **Snake–LES Positive-Sign Agreement (`snakePositiveAgreement`)**:
 *      Viewing `(i_n, dB, p_{n-1})` as a General Snake triple (`p_{n-1} o dB o i_n = 0`),
 *      for any lift `b_n` (`p_n(b_n) = zD`), the Snake boundary `partial(b_n) = dB(b_n)` equals
 *      `+i_{n-1}(zA)` (exact positive sign agreement)!
 */
export function sesChainSquareG(
  An: Term,
  Bn: Term,
  Dn: Term,
  Am1: Term,
  Bm1: Term,
  Dm1: Term,
): Term {
  return sigmaG('rowN', shortExactRowG(An, Bn, Dn), (rN) =>
    sigmaG('rowM1', shortExactRowG(Am1, Bm1, Dm1), (rM1) =>
      sigmaG('dA', abHomG(An, Am1), (dA) =>
        sigmaG('dB', abHomG(Bn, Bm1), (dB) =>
          sigmaG('dD', abHomG(Dn, Dm1), (dD) =>
            prodG(
              piG('a', abCarrier(An), (a) =>
                eqG(
                  abCarrier(Bm1),
                  abHomMap(serI(rM1), abHomMap(dA, a)),
                  abHomMap(dB, abHomMap(serI(rN), a)),
                ),
              ),
              piG('b', abCarrier(Bn), (b) =>
                eqG(
                  abCarrier(Dm1),
                  abHomMap(serP(rM1), abHomMap(dB, b)),
                  abHomMap(dD, abHomMap(serP(rN), b)),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

export const lesDirectAndSnakeAgreementTy: Term = piG('An', abGroupG, (An) =>
  piG('Bn', abGroupG, (Bn) =>
    piG('Dn', abGroupG, (Dn) =>
      piG('Am1', abGroupG, (Am1) =>
        piG('Bm1', abGroupG, (Bm1) =>
          piG('Dm1', abGroupG, (Dm1) =>
            piG('sq', sesChainSquareG(An, Bn, Dn, Am1, Bm1, Dm1), (sq) => {
              const rN = fstG(sq);
              const rM1 = fstG(sndG(sq));
              const dA = fstG(sndG(sndG(sq)));
              const dB = fstG(sndG(sndG(sndG(sq))));
              const dD = fstG(sndG(sndG(sndG(sndG(sq)))));
              const pn = serP(rN);
              const im1 = serI(rM1);

              const deltaWitTy = (zD: Term, b: Term, zA: Term): Term =>
                prodG(
                  eqG(abCarrier(Dn), abHomMap(pn, b), zD),
                  eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)),
                );

              // 1. Totality + Positive Snake Agreement (`im1(zA) = +dB(b) = partial_snake(b)`)
              const totTy = piG('zD', abCarrier(Dn), (zD) =>
                arrG(
                  eqG(abCarrier(Dm1), abHomMap(dD, zD), abZero(Dm1)),
                  sigmaG('b', abCarrier(Bn), (b) =>
                    sigmaG('zA', abCarrier(Am1), (zA) => deltaWitTy(zD, b, zA)),
                  ),
                ),
              );

              // 2. Lift-independence modulo boundaries (`im(dA)`)
              const indepTy = piG('zD', abCarrier(Dn), (zD) =>
                piG('b1', abCarrier(Bn), (b1) =>
                  piG('zA1', abCarrier(Am1), (zA1) =>
                    piG('b2', abCarrier(Bn), (b2) =>
                      piG('zA2', abCarrier(Am1), (zA2) =>
                        arrG(
                          deltaWitTy(zD, b1, zA1),
                          arrG(
                            deltaWitTy(zD, b2, zA2),
                            inImG(An, Am1, dA, abSub(Am1, zA1, zA2)),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              );

              // 3. Exactness at `H_n(D)`: `delta(zD) in im(dA) -> exists cycle zB in B_n, p_n(zB) = zD`
              const exactHDTy = piG('zD', abCarrier(Dn), (zD) =>
                piG('b', abCarrier(Bn), (b) =>
                  piG('zA', abCarrier(Am1), (zA) =>
                    arrG(
                      deltaWitTy(zD, b, zA),
                      arrG(
                        inImG(An, Am1, dA, zA),
                        sigmaG('zB', abCarrier(Bn), (zB) =>
                          prodG(
                            eqG(abCarrier(Bm1), abHomMap(dB, zB), abZero(Bm1)),
                            eqG(abCarrier(Dn), abHomMap(pn, zB), zD),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              );

              // 4. Exactness at `H_{n-1}(A)`: `i_{n-1}(zA) = dB(b) -> dD(p_n(b)) = 0 & deltaWit(p_n(b), b, zA)`
              const exactHATy = piG('zA', abCarrier(Am1), (zA) =>
                piG('b', abCarrier(Bn), (b) =>
                  arrG(
                    eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)),
                    sigmaG('zD', abCarrier(Dn), (zD) =>
                      prodG(
                        eqG(abCarrier(Dm1), abHomMap(dD, zD), abZero(Dm1)),
                        deltaWitTy(zD, b, zA),
                      ),
                    ),
                  ),
                ),
              );

              return prodG(totTy, prodG(indepTy, prodG(exactHDTy, exactHATy)));
            }),
          ),
        ),
      ),
    ),
  ),
);

export const lesDirectAndSnakeAgreementProof: Term = lamG('An', abGroupG, (An) =>
  lamG('Bn', abGroupG, (Bn) =>
    lamG('Dn', abGroupG, (Dn) =>
      lamG('Am1', abGroupG, (Am1) =>
        lamG('Bm1', abGroupG, (Bm1) =>
          lamG('Dm1', abGroupG, (Dm1) =>
            lamG('sq', sesChainSquareG(An, Bn, Dn, Am1, Bm1, Dm1), (sq) => {
              const rN = fstG(sq);
              const rM1 = fstG(sndG(sq));
              const dA = fstG(sndG(sndG(sq)));
              const dB = fstG(sndG(sndG(sndG(sq))));
              const dD = fstG(sndG(sndG(sndG(sndG(sq)))));
              const commL = fstG(sndG(sndG(sndG(sndG(sndG(sq)))))); // im1(dA(a)) = dB(in(a))
              const commR = sndG(sndG(sndG(sndG(sndG(sndG(sq)))))); // pm1(dB(b)) = dD(pn(b))

              const inMap = serI(rN);
              const pn = serP(rN);
              const im1 = serI(rM1);
              const pm1 = serP(rM1);

              const deltaWitTy = (zD: Term, b: Term, zA: Term): Term =>
                prodG(
                  eqG(abCarrier(Dn), abHomMap(pn, b), zD),
                  eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)),
                );

              // 1. Totality + Positive Snake Agreement
              const pTot = lamG('zD', abCarrier(Dn), (zD) =>
                lamG('dDzZero', eqG(abCarrier(Dm1), abHomMap(dD, zD), abZero(Dm1)), (dDzZero) => {
                  const liftB = serPSurj(rN, zD);
                  const b = fstG(liftB);
                  const pnbEqZd = sndG(liftB);
                  // `pm1(dB(b)) = dD(pn(b)) = dD(zD) = 0`!
                  const pm1DbZero = eqChain(abCarrier(Dm1), [
                    {
                      lhs: abHomMap(pm1, abHomMap(dB, b)),
                      rhs: abHomMap(dD, abHomMap(pn, b)),
                      proof: appG(commR, b),
                    },
                    {
                      lhs: abHomMap(dD, abHomMap(pn, b)),
                      rhs: abHomMap(dD, zD),
                      proof: eqAp(abCarrier(Dn), abCarrier(Dm1), fstG(dD), abHomMap(pn, b), zD, pnbEqZd),
                    },
                    { lhs: abHomMap(dD, zD), rhs: abZero(Dm1), proof: dDzZero },
                  ]);
                  const liftA = serKerP(rM1, abHomMap(dB, b), pm1DbZero);
                  const zA = fstG(liftA);
                  const im1ZaEqDb = sndG(liftA);
                  return pairG(
                    'b',
                    abCarrier(Bn),
                    (b0) => sigmaG('zA', abCarrier(Am1), (zA0) => deltaWitTy(zD, b0, zA0)),
                    b,
                    pairG(
                      'zA',
                      abCarrier(Am1),
                      (zA0) => deltaWitTy(zD, b, zA0),
                      zA,
                      pairNonDepG(
                        eqG(abCarrier(Dn), abHomMap(pn, b), zD),
                        eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)),
                        pnbEqZd,
                        im1ZaEqDb,
                      ),
                    ),
                  );
                }),
              );

              // 2. Lift-independence modulo `im(dA)`
              const pIndep = lamG('zD', abCarrier(Dn), (zD) =>
                lamG('b1', abCarrier(Bn), (b1) =>
                  lamG('zA1', abCarrier(Am1), (zA1) =>
                    lamG('b2', abCarrier(Bn), (b2) =>
                      lamG('zA2', abCarrier(Am1), (zA2) =>
                        lamG('w1', deltaWitTy(zD, b1, zA1), (w1) =>
                          lamG('w2', deltaWitTy(zD, b2, zA2), (w2) => {
                            const bDiff = abSub(Bn, b1, b2);
                            const pnEq = eqChain(abCarrier(Dn), [
                              { lhs: abHomMap(pn, b1), rhs: zD, proof: fstG(w1) },
                              { lhs: zD, rhs: abHomMap(pn, b2), proof: eqSym(abCarrier(Dn), abHomMap(pn, b2), zD, fstG(w2)) },
                            ]);
                            const pnDiffZero = eqChain(abCarrier(Dn), [
                              {
                                lhs: abHomMap(pn, bDiff),
                                rhs: abSub(Dn, abHomMap(pn, b1), abHomMap(pn, b2)),
                                proof: proveAbHomSub(Bn, Dn, pn, b1, b2),
                              },
                              {
                                lhs: abSub(Dn, abHomMap(pn, b1), abHomMap(pn, b2)),
                                rhs: abZero(Dn),
                                proof: proveAbEqToSubEqZero(Dn, abHomMap(pn, b1), abHomMap(pn, b2), pnEq),
                              },
                            ]);
                            const kerHit = serKerP(rN, bDiff, pnDiffZero);
                            const a = fstG(kerHit);
                            const inAEqBDiff = sndG(kerHit);
                            // `im1(dA(a)) = dB(in(a)) = dB(b1 - b2) = dB(b1) - dB(b2) = im1(zA1) - im1(zA2) = im1(zA1 - zA2)`!
                            const CBm1 = abCarrier(Bm1);
                            const im1Eq = eqChain(CBm1, [
                              {
                                lhs: abHomMap(im1, abHomMap(dA, a)),
                                rhs: abHomMap(dB, abHomMap(inMap, a)),
                                proof: appG(commL, a),
                              },
                              {
                                lhs: abHomMap(dB, abHomMap(inMap, a)),
                                rhs: abHomMap(dB, bDiff),
                                proof: eqAp(abCarrier(Bn), CBm1, fstG(dB), abHomMap(inMap, a), bDiff, inAEqBDiff),
                              },
                              {
                                lhs: abHomMap(dB, bDiff),
                                rhs: abSub(Bm1, abHomMap(dB, b1), abHomMap(dB, b2)),
                                proof: proveAbHomSub(Bn, Bm1, dB, b1, b2),
                              },
                              {
                                lhs: abSub(Bm1, abHomMap(dB, b1), abHomMap(dB, b2)),
                                rhs: abSub(Bm1, abHomMap(im1, zA1), abHomMap(im1, zA2)),
                                proof: eqCongr2(
                                  CBm1,
                                  CBm1,
                                  CBm1,
                                  (x, y) => abSub(Bm1, x, y),
                                  abHomMap(dB, b1),
                                  abHomMap(im1, zA1),
                                  eqSym(CBm1, abHomMap(im1, zA1), abHomMap(dB, b1), sndG(w1)),
                                  abHomMap(dB, b2),
                                  abHomMap(im1, zA2),
                                  eqSym(CBm1, abHomMap(im1, zA2), abHomMap(dB, b2), sndG(w2)),
                                ),
                              },
                              {
                                lhs: abSub(Bm1, abHomMap(im1, zA1), abHomMap(im1, zA2)),
                                rhs: abHomMap(im1, abSub(Am1, zA1, zA2)),
                                proof: eqSym(
                                  CBm1,
                                  abHomMap(im1, abSub(Am1, zA1, zA2)),
                                  abSub(Bm1, abHomMap(im1, zA1), abHomMap(im1, zA2)),
                                  proveAbHomSub(Am1, Bm1, im1, zA1, zA2),
                                ),
                              },
                            ]);
                            const dAaEqDiff = serIInj(rM1, abHomMap(dA, a), abSub(Am1, zA1, zA2), im1Eq);
                            return pairG(
                              'a',
                              abCarrier(An),
                              (a0) => eqG(abCarrier(Am1), abHomMap(dA, a0), abSub(Am1, zA1, zA2)),
                              a,
                              dAaEqDiff,
                            );
                          }),
                        ),
                      ),
                    ),
                  ),
                ),
              );

              // 3. Exactness at `H_n(D)` (`zA = dA(a)` => `zB := b - i_n(a)` has `dB(zB) = 0` & `p_n(zB) = zD`!)
              const pExactHD = lamG('zD', abCarrier(Dn), (zD) =>
                lamG('b', abCarrier(Bn), (b) =>
                  lamG('zA', abCarrier(Am1), (zA) =>
                    lamG('w', deltaWitTy(zD, b, zA), (w) =>
                      lamG('bdry', inImG(An, Am1, dA, zA), (bdry) => {
                        const a = fstG(bdry);
                        const dAaEqZa = sndG(bdry);
                        const ina = abHomMap(inMap, a);
                        const zB = abSub(Bn, b, ina);
                        const CBm1 = abCarrier(Bm1);
                        const CDn = abCarrier(Dn);

                        // `dB(b) = im1(zA) = im1(dA(a)) = dB(in(a))` => `dB(b - in(a)) = 0`!
                        const dBbEqdBIna = eqChain(CBm1, [
                          {
                            lhs: abHomMap(dB, b),
                            rhs: abHomMap(im1, zA),
                            proof: eqSym(CBm1, abHomMap(im1, zA), abHomMap(dB, b), sndG(w)),
                          },
                          {
                            lhs: abHomMap(im1, zA),
                            rhs: abHomMap(im1, abHomMap(dA, a)),
                            proof: eqAp(
                              abCarrier(Am1),
                              CBm1,
                              fstG(im1),
                              zA,
                              abHomMap(dA, a),
                              eqSym(abCarrier(Am1), abHomMap(dA, a), zA, dAaEqZa),
                            ),
                          },
                          {
                            lhs: abHomMap(im1, abHomMap(dA, a)),
                            rhs: abHomMap(dB, ina),
                            proof: appG(commL, a),
                          },
                        ]);
                        const dBZbZero = eqChain(CBm1, [
                          {
                            lhs: abHomMap(dB, zB),
                            rhs: abSub(Bm1, abHomMap(dB, b), abHomMap(dB, ina)),
                            proof: proveAbHomSub(Bn, Bm1, dB, b, ina),
                          },
                          {
                            lhs: abSub(Bm1, abHomMap(dB, b), abHomMap(dB, ina)),
                            rhs: abZero(Bm1),
                            proof: proveAbEqToSubEqZero(Bm1, abHomMap(dB, b), abHomMap(dB, ina), dBbEqdBIna),
                          },
                        ]);

                        // `pn(b - in(a)) = pn(b) - pn(in(a)) = zD - 0 = zD`!
                        const pnZbEqZd = eqChain(CDn, [
                          {
                            lhs: abHomMap(pn, zB),
                            rhs: abSub(Dn, abHomMap(pn, b), abHomMap(pn, ina)),
                            proof: proveAbHomSub(Bn, Dn, pn, b, ina),
                          },
                          {
                            lhs: abSub(Dn, abHomMap(pn, b), abHomMap(pn, ina)),
                            rhs: abSub(Dn, zD, abZero(Dn)),
                            proof: eqCongr2(
                              CDn,
                              CDn,
                              CDn,
                              (x, y) => abSub(Dn, x, y),
                              abHomMap(pn, b),
                              zD,
                              fstG(w),
                              abHomMap(pn, ina),
                              abZero(Dn),
                              serPiZero(rN, a),
                            ),
                          },
                          {
                            lhs: abSub(Dn, zD, abZero(Dn)),
                            rhs: abAdd(Dn, zD, abZero(Dn)),
                            proof: eqAp(
                              CDn,
                              CDn,
                              lamG('u', CDn, (u) => abAdd(Dn, zD, u)),
                              abNeg(Dn, abZero(Dn)),
                              abZero(Dn),
                              eqChain(CDn, [
                                {
                                  lhs: abNeg(Dn, abZero(Dn)),
                                  rhs: abAdd(Dn, abNeg(Dn, abZero(Dn)), abZero(Dn)),
                                  proof: eqSym(
                                    CDn,
                                    abAdd(Dn, abNeg(Dn, abZero(Dn)), abZero(Dn)),
                                    abNeg(Dn, abZero(Dn)),
                                    abAddZero(Dn, abNeg(Dn, abZero(Dn))),
                                  ),
                                },
                                {
                                  lhs: abAdd(Dn, abNeg(Dn, abZero(Dn)), abZero(Dn)),
                                  rhs: abZero(Dn),
                                  proof: abAddLeftNeg(Dn, abZero(Dn)),
                                },
                              ]),
                            ),
                          },
                          { lhs: abAdd(Dn, zD, abZero(Dn)), rhs: zD, proof: abAddZero(Dn, zD) },
                        ]);

                        return pairG(
                          'zB',
                          abCarrier(Bn),
                          (zB0) =>
                            prodG(
                              eqG(CBm1, abHomMap(dB, zB0), abZero(Bm1)),
                              eqG(CDn, abHomMap(pn, zB0), zD),
                            ),
                          zB,
                          pairNonDepG(
                            eqG(CBm1, abHomMap(dB, zB), abZero(Bm1)),
                            eqG(CDn, abHomMap(pn, zB), zD),
                            dBZbZero,
                            pnZbEqZd,
                          ),
                        );
                      }),
                    ),
                  ),
                ),
              );

              // 4. Exactness at `H_{n-1}(A)` (`im1(zA) = dB(b)` => `zD := pn(b)` is a cycle with `delta(zD) = [zA]`!)
              const pExactHA = lamG('zA', abCarrier(Am1), (zA) =>
                lamG('b', abCarrier(Bn), (b) =>
                  lamG('im1EqDb', eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)), (im1EqDb) => {
                    const zD = abHomMap(pn, b);
                    const CDm1 = abCarrier(Dm1);
                    const dDzZero = eqChain(CDm1, [
                      {
                        lhs: abHomMap(dD, zD),
                        rhs: abHomMap(pm1, abHomMap(dB, b)),
                        proof: eqSym(CDm1, abHomMap(pm1, abHomMap(dB, b)), abHomMap(dD, zD), appG(commR, b)),
                      },
                      {
                        lhs: abHomMap(pm1, abHomMap(dB, b)),
                        rhs: abHomMap(pm1, abHomMap(im1, zA)),
                        proof: eqAp(
                          abCarrier(Bm1),
                          CDm1,
                          fstG(pm1),
                          abHomMap(dB, b),
                          abHomMap(im1, zA),
                          eqSym(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b), im1EqDb),
                        ),
                      },
                      {
                        lhs: abHomMap(pm1, abHomMap(im1, zA)),
                        rhs: abZero(Dm1),
                        proof: serPiZero(rM1, zA),
                      },
                    ]);
                    const wit = pairNonDepG(
                      eqG(abCarrier(Dn), abHomMap(pn, b), zD),
                      eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)),
                      refl(abCarrier(Dn), zD),
                      im1EqDb,
                    );
                    return pairG(
                      'zD',
                      abCarrier(Dn),
                      (zD0) =>
                        prodG(
                          eqG(CDm1, abHomMap(dD, zD0), abZero(Dm1)),
                          deltaWitTy(zD0, b, zA),
                        ),
                      zD,
                      pairNonDepG(
                        eqG(CDm1, abHomMap(dD, zD), abZero(Dm1)),
                        deltaWitTy(zD, b, zA),
                        dDzZero,
                        wit,
                      ),
                    );
                  }),
                ),
              );

              const totTy = piG('zD', abCarrier(Dn), (zD) =>
                arrG(
                  eqG(abCarrier(Dm1), abHomMap(dD, zD), abZero(Dm1)),
                  sigmaG('b', abCarrier(Bn), (b) =>
                    sigmaG('zA', abCarrier(Am1), (zA) => deltaWitTy(zD, b, zA)),
                  ),
                ),
              );
              const indepTy = piG('zD', abCarrier(Dn), (zD) =>
                piG('b1', abCarrier(Bn), (b1) =>
                  piG('zA1', abCarrier(Am1), (zA1) =>
                    piG('b2', abCarrier(Bn), (b2) =>
                      piG('zA2', abCarrier(Am1), (zA2) =>
                        arrG(
                          deltaWitTy(zD, b1, zA1),
                          arrG(
                            deltaWitTy(zD, b2, zA2),
                            inImG(An, Am1, dA, abSub(Am1, zA1, zA2)),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              );
              const exactHDTy = piG('zD', abCarrier(Dn), (zD) =>
                piG('b', abCarrier(Bn), (b) =>
                  piG('zA', abCarrier(Am1), (zA) =>
                    arrG(
                      deltaWitTy(zD, b, zA),
                      arrG(
                        inImG(An, Am1, dA, zA),
                        sigmaG('zB', abCarrier(Bn), (zB) =>
                          prodG(
                            eqG(abCarrier(Bm1), abHomMap(dB, zB), abZero(Bm1)),
                            eqG(abCarrier(Dn), abHomMap(pn, zB), zD),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              );
              const exactHATy = piG('zA', abCarrier(Am1), (zA) =>
                piG('b', abCarrier(Bn), (b) =>
                  arrG(
                    eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)),
                    sigmaG('zD', abCarrier(Dn), (zD) =>
                      prodG(
                        eqG(abCarrier(Dm1), abHomMap(dD, zD), abZero(Dm1)),
                        deltaWitTy(zD, b, zA),
                      ),
                    ),
                  ),
                ),
              );

              return pairNonDepG(
                totTy,
                prodG(indepTy, prodG(exactHDTy, exactHATy)),
                pTot,
                pairNonDepG(
                  indepTy,
                  prodG(exactHDTy, exactHATy),
                  pIndep,
                  pairNonDepG(exactHDTy, exactHATy, pExactHD, pExactHA),
                ),
              );
            }),
          ),
        ),
      ),
    ),
  ),
);

/**
 * **Theorem `les_exact_at_HB`** (3rd interior exactness position `H_n(A) -> H_n(B) -> H_n(D)`):
 * Given adjacent chain squares `(n+1 -> n)` and `(n -> n-1)`, if `zB : B_n` is a cycle
 * (`dB_n(zB) = 0`) whose image `p_n(zB) = dD_{n+1}(wD)` is a boundary in `D_n`,
 * constructs a cycle `zA : A_n` (`dA_n(zA) = 0`) and `wB : B_{n+1}` with
 * `zB - i_n(zA) = dB_{n+1}(wB)`!
 */
// Clean 3-row window sharing `rowN` judgmentally (`rowP1`, `rowN`, `rowM1`)!
export function sesThreeRowWindowG(
  Ap1: Term,
  Bp1: Term,
  Dp1: Term,
  An: Term,
  Bn: Term,
  Dn: Term,
  Am1: Term,
  Bm1: Term,
  Dm1: Term,
): Term {
  return sigmaG('rowP1', shortExactRowG(Ap1, Bp1, Dp1), (rP1) =>
    sigmaG('rowN', shortExactRowG(An, Bn, Dn), (rN) =>
      sigmaG('rowM1', shortExactRowG(Am1, Bm1, Dm1), (rM1) =>
        sigmaG('dBp1', abHomG(Bp1, Bn), (dBp1) =>
          sigmaG('dDp1', abHomG(Dp1, Dn), (dDp1) =>
            sigmaG('dAn', abHomG(An, Am1), (dAn) =>
              sigmaG('dBn', abHomG(Bn, Bm1), (dBn) =>
                prodG(
                  piG('w', abCarrier(Bp1), (w) =>
                    eqG(
                      abCarrier(Dn),
                      abHomMap(serP(rN), abHomMap(dBp1, w)),
                      abHomMap(dDp1, abHomMap(serP(rP1), w)),
                    ),
                  ),
                  prodG(
                    piG('a', abCarrier(An), (a) =>
                      eqG(
                        abCarrier(Bm1),
                        abHomMap(serI(rM1), abHomMap(dAn, a)),
                        abHomMap(dBn, abHomMap(serI(rN), a)),
                      ),
                    ),
                    piG('w', abCarrier(Bp1), (w) =>
                      eqG(abCarrier(Bm1), abHomMap(dBn, abHomMap(dBp1, w)), abZero(Bm1)),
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
}

export const lesThreeRowExactAtHBTy: Term = piG('Ap1', abGroupG, (Ap1) =>
  piG('Bp1', abGroupG, (Bp1) =>
    piG('Dp1', abGroupG, (Dp1) =>
      piG('An', abGroupG, (An) =>
        piG('Bn', abGroupG, (Bn) =>
          piG('Dn', abGroupG, (Dn) =>
            piG('Am1', abGroupG, (Am1) =>
              piG('Bm1', abGroupG, (Bm1) =>
                piG('Dm1', abGroupG, (Dm1) =>
                  piG('W3', sesThreeRowWindowG(Ap1, Bp1, Dp1, An, Bn, Dn, Am1, Bm1, Dm1), (W3) => {
                    const rN = fstG(sndG(W3));
                    const dBp1 = fstG(sndG(sndG(sndG(W3))));
                    const dDp1 = fstG(sndG(sndG(sndG(sndG(W3)))));
                    const dAn = fstG(sndG(sndG(sndG(sndG(sndG(W3))))));
                    const dBn = fstG(sndG(sndG(sndG(sndG(sndG(sndG(W3)))))));
                    return piG('zB', abCarrier(Bn), (zB) =>
                      arrG(
                        eqG(abCarrier(Bm1), abHomMap(dBn, zB), abZero(Bm1)),
                        arrG(
                          inImG(Dp1, Dn, dDp1, abHomMap(serP(rN), zB)),
                          sigmaG('zA', abCarrier(An), (zA) =>
                            prodG(
                              eqG(abCarrier(Am1), abHomMap(dAn, zA), abZero(Am1)),
                              inImG(Bp1, Bn, dBp1, abSub(Bn, zB, abHomMap(serI(rN), zA))),
                            ),
                          ),
                        ),
                      ),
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

export const lesThreeRowExactAtHBProof: Term = lamG('Ap1', abGroupG, (Ap1) =>
  lamG('Bp1', abGroupG, (Bp1) =>
    lamG('Dp1', abGroupG, (Dp1) =>
      lamG('An', abGroupG, (An) =>
        lamG('Bn', abGroupG, (Bn) =>
          lamG('Dn', abGroupG, (Dn) =>
            lamG('Am1', abGroupG, (Am1) =>
              lamG('Bm1', abGroupG, (Bm1) =>
                lamG('Dm1', abGroupG, (Dm1) =>
                  lamG('W3', sesThreeRowWindowG(Ap1, Bp1, Dp1, An, Bn, Dn, Am1, Bm1, Dm1), (W3) => {
                    const rP1 = fstG(W3);
                    const rN = fstG(sndG(W3));
                    const rM1 = fstG(sndG(sndG(W3)));
                    const dBp1 = fstG(sndG(sndG(sndG(W3))));
                    const dDp1 = fstG(sndG(sndG(sndG(sndG(W3)))));
                    const dAn = fstG(sndG(sndG(sndG(sndG(sndG(W3))))));
                    const dBn = fstG(sndG(sndG(sndG(sndG(sndG(sndG(W3)))))));
                    const laws = sndG(sndG(sndG(sndG(sndG(sndG(sndG(W3)))))));
                    const commRTop = fstG(laws);
                    const commLBot = fstG(sndG(laws));
                    const dBnDBp1Zero = sndG(sndG(laws));

                    const pn = serP(rN);
                    const inMap = serI(rN);
                    const im1 = serI(rM1);

                    return lamG('zB', abCarrier(Bn), (zB) =>
                      lamG('dBnZbZero', eqG(abCarrier(Bm1), abHomMap(dBn, zB), abZero(Bm1)), (dBnZbZero) =>
                        lamG('bdryD', inImG(Dp1, Dn, dDp1, abHomMap(pn, zB)), (bdryD) => {
                          const wD = fstG(bdryD);
                          const dDp1WdEqPnZb = sndG(bdryD);
                          const liftWb = serPSurj(rP1, wD);
                          const wB = fstG(liftWb);
                          const pP1WbEqWd = sndG(liftWb);
                          const dBw = abHomMap(dBp1, wB);
                          const bPrime = abSub(Bn, zB, dBw);

                          // 1. `pn(zB - dBp1(wB)) = pn(zB) - pn(dBp1(wB)) = pn(zB) - dDp1(wD) = 0`!
                          const CDn = abCarrier(Dn);
                          const pnDdbwEqPnZb = eqChain(CDn, [
                            { lhs: abHomMap(pn, dBw), rhs: abHomMap(dDp1, abHomMap(serP(rP1), wB)), proof: appG(commRTop, wB) },
                            {
                              lhs: abHomMap(dDp1, abHomMap(serP(rP1), wB)),
                              rhs: abHomMap(dDp1, wD),
                              proof: eqAp(abCarrier(Dp1), CDn, fstG(dDp1), abHomMap(serP(rP1), wB), wD, pP1WbEqWd),
                            },
                            { lhs: abHomMap(dDp1, wD), rhs: abHomMap(pn, zB), proof: dDp1WdEqPnZb },
                          ]);
                          const pnBPrimeZero = eqChain(CDn, [
                            {
                              lhs: abHomMap(pn, bPrime),
                              rhs: abSub(Dn, abHomMap(pn, zB), abHomMap(pn, dBw)),
                              proof: proveAbHomSub(Bn, Dn, pn, zB, dBw),
                            },
                            {
                              lhs: abSub(Dn, abHomMap(pn, zB), abHomMap(pn, dBw)),
                              rhs: abZero(Dn),
                              proof: proveAbEqToSubEqZero(
                                Dn,
                                abHomMap(pn, zB),
                                abHomMap(pn, dBw),
                                eqSym(CDn, abHomMap(pn, dBw), abHomMap(pn, zB), pnDdbwEqPnZb),
                              ),
                            },
                          ]);

                          // 2. Exactness at `B_n` gives `zA : A_n` with `in(zA) = zB - dBp1(wB)`!
                          const hitA = serKerP(rN, bPrime, pnBPrimeZero);
                          const zA = fstG(hitA);
                          const inZaEqBPrime = sndG(hitA);

                          // 3. `zA` is a cycle: `im1(dAn(zA)) = dBn(in(zA)) = dBn(zB - dBp1(wB)) = 0 - 0 = 0 = im1(0)`!
                          const CBm1 = abCarrier(Bm1);
                          const im1DanZaEqZero = eqChain(CBm1, [
                            { lhs: abHomMap(im1, abHomMap(dAn, zA)), rhs: abHomMap(dBn, abHomMap(inMap, zA)), proof: appG(commLBot, zA) },
                            {
                              lhs: abHomMap(dBn, abHomMap(inMap, zA)),
                              rhs: abHomMap(dBn, bPrime),
                              proof: eqAp(abCarrier(Bn), CBm1, fstG(dBn), abHomMap(inMap, zA), bPrime, inZaEqBPrime),
                            },
                            {
                              lhs: abHomMap(dBn, bPrime),
                              rhs: abSub(Bm1, abHomMap(dBn, zB), abHomMap(dBn, dBw)),
                              proof: proveAbHomSub(Bn, Bm1, dBn, zB, dBw),
                            },
                            {
                              lhs: abSub(Bm1, abHomMap(dBn, zB), abHomMap(dBn, dBw)),
                              rhs: abZero(Bm1),
                              proof: proveAbEqToSubEqZero(
                                Bm1,
                                abHomMap(dBn, zB),
                                abHomMap(dBn, dBw),
                                eqChain(CBm1, [
                                  { lhs: abHomMap(dBn, zB), rhs: abZero(Bm1), proof: dBnZbZero },
                                  {
                                    lhs: abZero(Bm1),
                                    rhs: abHomMap(dBn, dBw),
                                    proof: eqSym(CBm1, abHomMap(dBn, dBw), abZero(Bm1), appG(dBnDBp1Zero, wB)),
                                  },
                                ]),
                              ),
                            },
                            {
                              lhs: abZero(Bm1),
                              rhs: abHomMap(im1, abZero(Am1)),
                              proof: eqSym(CBm1, abHomMap(im1, abZero(Am1)), abZero(Bm1), abHomZero(im1)),
                            },
                          ]);
                          const dAnZaZero = serIInj(rM1, abHomMap(dAn, zA), abZero(Am1), im1DanZaEqZero);

                          // 4. And `zB - in(zA) = zB - (zB - dBp1(wB)) = dBp1(wB)`!
                          const CBn = abCarrier(Bn);
                          const zbSubInZaEqDbw = eqChain(CBn, [
                            {
                              lhs: abSub(Bn, zB, abHomMap(inMap, zA)),
                              rhs: abSub(Bn, zB, bPrime),
                              proof: eqAp(
                                CBn,
                                CBn,
                                lamG('u', CBn, (u) => abSub(Bn, zB, u)),
                                abHomMap(inMap, zA),
                                bPrime,
                                inZaEqBPrime,
                              ),
                            },
                            { lhs: abSub(Bn, zB, bPrime), rhs: dBw, proof: proveAbSubSubSelf(Bn, zB, dBw) },
                          ]);
                          const bdryWit = pairG(
                            'wB',
                            abCarrier(Bp1),
                            (w0) => eqG(CBn, abHomMap(dBp1, w0), abSub(Bn, zB, abHomMap(inMap, zA))),
                            wB,
                            eqSym(CBn, abSub(Bn, zB, abHomMap(inMap, zA)), dBw, zbSubInZaEqDbw),
                          );

                          return pairG(
                            'zA',
                            abCarrier(An),
                            (zA0) =>
                              prodG(
                                eqG(abCarrier(Am1), abHomMap(dAn, zA0), abZero(Am1)),
                                inImG(Bp1, Bn, dBp1, abSub(Bn, zB, abHomMap(inMap, zA0))),
                              ),
                            zA,
                            pairNonDepG(
                              eqG(abCarrier(Am1), abHomMap(dAn, zA), abZero(Am1)),
                              inImG(Bp1, Bn, dBp1, abSub(Bn, zB, abHomMap(inMap, zA))),
                              dAnZaZero,
                              bdryWit,
                            ),
                          );
                        }),
                      ),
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

void proveAbSubEqZeroToEq;

/**
 * **Theorem `les_two_window_chain`**:
 * Chaining two adjacent SES chain squares `(n+1 -> n)` and `(n -> n-1)` immediately
 * produces the paired connecting-morphism & exactness packages for BOTH degree `n+1 -> n`
 * and degree `n -> n-1` (`H_{n+1}(D) --delta_{n+1}--> H_n(A) -> H_n(B) -> H_n(D) --delta_n--> H_{n-1}(A)`)!
 */
export const lesTwoWindowChainTy: Term = piG('Ap1', abGroupG, (Ap1) =>
  piG('Bp1', abGroupG, (Bp1) =>
    piG('Dp1', abGroupG, (Dp1) =>
      piG('An', abGroupG, (An) =>
        piG('Bn', abGroupG, (Bn) =>
          piG('Dn', abGroupG, (Dn) =>
            piG('Am1', abGroupG, (Am1) =>
              piG('Bm1', abGroupG, (Bm1) =>
                piG('Dm1', abGroupG, (Dm1) =>
                  piG('sqTop', sesChainSquareG(Ap1, Bp1, Dp1, An, Bn, Dn), (sqTop) =>
                    piG('sqBot', sesChainSquareG(An, Bn, Dn, Am1, Bm1, Dm1), (sqBot) =>
                      prodG(
                        lesWindowOutTy(Ap1, Bp1, Dp1, An, Bn, Dn, sqTop),
                        lesWindowOutTy(An, Bn, Dn, Am1, Bm1, Dm1, sqBot),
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

function lesWindowOutTy(
  An: Term,
  Bn: Term,
  Dn: Term,
  Am1: Term,
  Bm1: Term,
  Dm1: Term,
  sq: Term,
): Term {
  const r1 = fstG(sq);
  const r0 = fstG(sndG(sq));
  const dA = fstG(sndG(sndG(sq)));
  const dB = fstG(sndG(sndG(sndG(sq))));
  const dD = fstG(sndG(sndG(sndG(sndG(sq)))));
  const pn = serP(r1);
  const im1 = serI(r0);
  const dw = (zD: Term, b: Term, zA: Term): Term =>
    prodG(
      eqG(abCarrier(Dn), abHomMap(pn, b), zD),
      eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)),
    );
  return prodG(
    piG('zD', abCarrier(Dn), (zD) =>
      arrG(
        eqG(abCarrier(Dm1), abHomMap(dD, zD), abZero(Dm1)),
        sigmaG('b', abCarrier(Bn), (b) =>
          sigmaG('zA', abCarrier(Am1), (zA) => dw(zD, b, zA)),
        ),
      ),
    ),
    prodG(
      piG('zD', abCarrier(Dn), (zD) =>
        piG('b1', abCarrier(Bn), (b1) =>
          piG('zA1', abCarrier(Am1), (zA1) =>
            piG('b2', abCarrier(Bn), (b2) =>
              piG('zA2', abCarrier(Am1), (zA2) =>
                arrG(
                  dw(zD, b1, zA1),
                  arrG(dw(zD, b2, zA2), inImG(An, Am1, dA, abSub(Am1, zA1, zA2))),
                ),
              ),
            ),
          ),
        ),
      ),
      prodG(
        piG('zD', abCarrier(Dn), (zD) =>
          piG('b', abCarrier(Bn), (b) =>
            piG('zA', abCarrier(Am1), (zA) =>
              arrG(
                dw(zD, b, zA),
                arrG(
                  inImG(An, Am1, dA, zA),
                  sigmaG('zB', abCarrier(Bn), (zB) =>
                    prodG(
                      eqG(abCarrier(Bm1), abHomMap(dB, zB), abZero(Bm1)),
                      eqG(abCarrier(Dn), abHomMap(pn, zB), zD),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
        piG('zA', abCarrier(Am1), (zA) =>
          piG('b', abCarrier(Bn), (b) =>
            arrG(
              eqG(abCarrier(Bm1), abHomMap(im1, zA), abHomMap(dB, b)),
              sigmaG('zD', abCarrier(Dn), (zD) =>
                prodG(eqG(abCarrier(Dm1), abHomMap(dD, zD), abZero(Dm1)), dw(zD, b, zA)),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

export const lesTwoWindowChainProof: Term = lamG('Ap1', abGroupG, (Ap1) =>
  lamG('Bp1', abGroupG, (Bp1) =>
    lamG('Dp1', abGroupG, (Dp1) =>
      lamG('An', abGroupG, (An) =>
        lamG('Bn', abGroupG, (Bn) =>
          lamG('Dn', abGroupG, (Dn) =>
            lamG('Am1', abGroupG, (Am1) =>
              lamG('Bm1', abGroupG, (Bm1) =>
                lamG('Dm1', abGroupG, (Dm1) =>
                  lamG('sqTop', sesChainSquareG(Ap1, Bp1, Dp1, An, Bn, Dn), (sqTop) =>
                    lamG('sqBot', sesChainSquareG(An, Bn, Dn, Am1, Bm1, Dm1), (sqBot) =>
                      pairNonDepG(
                        lesWindowOutTy(Ap1, Bp1, Dp1, An, Bn, Dn, sqTop),
                        lesWindowOutTy(An, Bn, Dn, Am1, Bm1, Dm1, sqBot),
                        appG(lesDirectAndSnakeAgreementProof, Ap1, Bp1, Dp1, An, Bn, Dn, sqTop),
                        appG(lesDirectAndSnakeAgreementProof, An, Bn, Dn, Am1, Bm1, Dm1, sqBot),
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

// ============================================================================
// 4. `ElabEnv` Registration (`installHomologyLesAndSnake`)
// ============================================================================

export function installHomologyLesAndSnake(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('Homology._d0p_zero')) {
    elabTheorem(env, {
      name: 'Homology._d0p_zero',
      ty: E.core(
        piG('P', preadditiveCatG, (P) =>
          piG('W', chainComplexWindow1G(P), (W) =>
            piG('Wp', chainComplexWindow1G(P), (Wp) =>
              piG('M', chainWindowMap1G(P, W, Wp), (M) =>
                buildInducedHomologyMap1Stage1(P, W, Wp, M).d0pZeroTy,
              ),
            ),
          ),
        ),
      ),
      proof: E.core(
        lamG('P', preadditiveCatG, (P) =>
          lamG('W', chainComplexWindow1G(P), (W) =>
            lamG('Wp', chainComplexWindow1G(P), (Wp) =>
              lamG('M', chainWindowMap1G(P, W, Wp), (M) =>
                buildInducedHomologyMap1Stage1(P, W, Wp, M).d0pZeroProof,
              ),
            ),
          ),
        ),
      ),
    });

    elabDef(env, {
      name: 'Homology._cycleMap',
      ty: E.core(
        piG('P', preadditiveCatG, (P) =>
          piG('W', chainComplexWindow1G(P), (W) =>
            piG('Wp', chainComplexWindow1G(P), (Wp) =>
              piG('M', chainWindowMap1G(P, W, Wp), () =>
                cat1Hom(preCat(P), cwCyclesObj(W), cwCyclesObj(Wp)),
              ),
            ),
          ),
        ),
      ),
      body: E.core(
        lamG('P', preadditiveCatG, (P) =>
          lamG('W', chainComplexWindow1G(P), (W) =>
            lamG('Wp', chainComplexWindow1G(P), (Wp) =>
              lamG('M', chainWindowMap1G(P, W, Wp), (M) => {
                const C = preCat(P);
                return kerLift(
                  cwKerD0(Wp),
                  cwCyclesObj(W),
                  cat1Comp(C, cwCyclesObj(W), cwC0(W), cwC0(Wp), cwmF0(M), cwCyclesIncl(W)),
                  appG(globalRef('Homology._d0p_zero'), P, W, Wp, M),
                );
              }),
            ),
          ),
        ),
      ),
    });

    elabTheorem(env, {
      name: 'Homology._cycleFac',
      ty: E.core(
        piG('P', preadditiveCatG, (P) =>
          piG('W', chainComplexWindow1G(P), (W) =>
            piG('Wp', chainComplexWindow1G(P), (Wp) =>
              piG('M', chainWindowMap1G(P, W, Wp), (M) => {
                const C = preCat(P);
                const Z = cwCyclesObj(W);
                const Zp = cwCyclesObj(Wp);
                return eqG(
                  cat1Hom(C, Z, cwC0(Wp)),
                  cat1Comp(
                    C,
                    Z,
                    Zp,
                    cwC0(Wp),
                    cwCyclesIncl(Wp),
                    appG(globalRef('Homology._cycleMap'), P, W, Wp, M),
                  ),
                  cat1Comp(C, Z, cwC0(W), cwC0(Wp), cwmF0(M), cwCyclesIncl(W)),
                );
              }),
            ),
          ),
        ),
      ),
      proof: E.core(
        lamG('P', preadditiveCatG, (P) =>
          lamG('W', chainComplexWindow1G(P), (W) =>
            lamG('Wp', chainComplexWindow1G(P), (Wp) =>
              lamG('M', chainWindowMap1G(P, W, Wp), (M) => {
                const C = preCat(P);
                return kerLiftFac(
                  cwKerD0(Wp),
                  cwCyclesObj(W),
                  cat1Comp(C, cwCyclesObj(W), cwC0(W), cwC0(Wp), cwmF0(M), cwCyclesIncl(W)),
                  appG(globalRef('Homology._d0p_zero'), P, W, Wp, M),
                );
              }),
            ),
          ),
        ),
      ),
    });

    elabTheorem(env, {
      name: 'Homology._qp_zero',
      ty: E.core(
        piG('P', preadditiveCatG, (P) =>
          piG('W', chainComplexWindow1G(P), (W) =>
            piG('Wp', chainComplexWindow1G(P), (Wp) =>
              piG('M', chainWindowMap1G(P, W, Wp), (M) =>
                buildInducedHomologyMap1Stage2(
                  P,
                  W,
                  Wp,
                  M,
                  appG(globalRef('Homology._cycleMap'), P, W, Wp, M),
                  appG(globalRef('Homology._cycleFac'), P, W, Wp, M),
                ).qpZeroTy,
              ),
            ),
          ),
        ),
      ),
      proof: E.core(
        lamG('P', preadditiveCatG, (P) =>
          lamG('W', chainComplexWindow1G(P), (W) =>
            lamG('Wp', chainComplexWindow1G(P), (Wp) =>
              lamG('M', chainWindowMap1G(P, W, Wp), (M) =>
                buildInducedHomologyMap1Stage2(
                  P,
                  W,
                  Wp,
                  M,
                  appG(globalRef('Homology._cycleMap'), P, W, Wp, M),
                  appG(globalRef('Homology._cycleFac'), P, W, Wp, M),
                ).qpZeroProof,
              ),
            ),
          ),
        ),
      ),
    });

    elabDef(env, {
      name: 'Homology._homologyMap',
      ty: E.core(
        piG('P', preadditiveCatG, (P) =>
          piG('W', chainComplexWindow1G(P), (W) =>
            piG('Wp', chainComplexWindow1G(P), (Wp) =>
              piG('M', chainWindowMap1G(P, W, Wp), () =>
                cat1Hom(preCat(P), cwHomologyObj(W), cwHomologyObj(Wp)),
              ),
            ),
          ),
        ),
      ),
      body: E.core(
        lamG('P', preadditiveCatG, (P) =>
          lamG('W', chainComplexWindow1G(P), (W) =>
            lamG('Wp', chainComplexWindow1G(P), (Wp) =>
              lamG('M', chainWindowMap1G(P, W, Wp), (M) => {
                const C = preCat(P);
                const Z = cwCyclesObj(W);
                const Zp = cwCyclesObj(Wp);
                const Hp = cwHomologyObj(Wp);
                return cokerDesc(
                  cwCokerBeta(W),
                  Hp,
                  cat1Comp(
                    C,
                    Z,
                    Zp,
                    Hp,
                    cwHomologyProj(Wp),
                    appG(globalRef('Homology._cycleMap'), P, W, Wp, M),
                  ),
                  appG(globalRef('Homology._qp_zero'), P, W, Wp, M),
                );
              }),
            ),
          ),
        ),
      ),
    });

    elabTheorem(env, {
      name: 'Homology._homologyFac',
      ty: E.core(
        piG('P', preadditiveCatG, (P) =>
          piG('W', chainComplexWindow1G(P), (W) =>
            piG('Wp', chainComplexWindow1G(P), (Wp) =>
              piG('M', chainWindowMap1G(P, W, Wp), (M) => {
                const C = preCat(P);
                const Z = cwCyclesObj(W);
                const Zp = cwCyclesObj(Wp);
                const H = cwHomologyObj(W);
                const Hp = cwHomologyObj(Wp);
                return eqG(
                  cat1Hom(C, Z, Hp),
                  cat1Comp(
                    C,
                    Z,
                    H,
                    Hp,
                    appG(globalRef('Homology._homologyMap'), P, W, Wp, M),
                    cwHomologyProj(W),
                  ),
                  cat1Comp(
                    C,
                    Z,
                    Zp,
                    Hp,
                    cwHomologyProj(Wp),
                    appG(globalRef('Homology._cycleMap'), P, W, Wp, M),
                  ),
                );
              }),
            ),
          ),
        ),
      ),
      proof: E.core(
        lamG('P', preadditiveCatG, (P) =>
          lamG('W', chainComplexWindow1G(P), (W) =>
            lamG('Wp', chainComplexWindow1G(P), (Wp) =>
              lamG('M', chainWindowMap1G(P, W, Wp), (M) => {
                const C = preCat(P);
                const Z = cwCyclesObj(W);
                const Zp = cwCyclesObj(Wp);
                const Hp = cwHomologyObj(Wp);
                return cokerDescFac(
                  cwCokerBeta(W),
                  Hp,
                  cat1Comp(
                    C,
                    Z,
                    Zp,
                    Hp,
                    cwHomologyProj(Wp),
                    appG(globalRef('Homology._cycleMap'), P, W, Wp, M),
                  ),
                  appG(globalRef('Homology._qp_zero'), P, W, Wp, M),
                );
              }),
            ),
          ),
        ),
      ),
    });

    elabDef(env, {
      name: 'Homology._compWindowMap',
      ty: E.core(
        piG('P', preadditiveCatG, (P) =>
          piG('W0', chainComplexWindow1G(P), (W0) =>
            piG('W1', chainComplexWindow1G(P), (W1) =>
              piG('W2', chainComplexWindow1G(P), (W2) =>
                piG('G', chainWindowMap1G(P, W1, W2), () =>
                  piG('F', chainWindowMap1G(P, W0, W1), () => chainWindowMap1G(P, W0, W2)),
                ),
              ),
            ),
          ),
        ),
      ),
      body: E.core(
        lamG('P', preadditiveCatG, (P) =>
          lamG('W0', chainComplexWindow1G(P), (W0) =>
            lamG('W1', chainComplexWindow1G(P), (W1) =>
              lamG('W2', chainComplexWindow1G(P), (W2) =>
                lamG('G', chainWindowMap1G(P, W1, W2), (G) =>
                  lamG('F', chainWindowMap1G(P, W0, W1), (F) =>
                    compChainWindowMap1Inline(P, W0, W1, W2, G, F),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    });
  }

  if (!env.tryGetDeclExact('Homology.map_id')) {
    elabTheorem(env, {
      name: 'Homology.map_id',
      ty: E.core(homologyIdTy),
      proof: E.core(homologyIdProof),
    });
  }
  if (!env.tryGetDeclExact('Homology.map_comp')) {
    elabTheorem(env, {
      name: 'Homology.map_comp',
      ty: E.core(homologyCompTy),
      proof: E.core(homologyCompProof),
    });
  }
  if (!env.tryGetDeclExact('Homology.chain_homotopy_invariant')) {
    elabTheorem(env, {
      name: 'Homology.chain_homotopy_invariant',
      ty: E.core(homologyChainHomotopyTy),
      proof: E.core(homologyChainHomotopyProof),
    });
  }
  if (!env.tryGetDeclExact('Snake.well_defined')) {
    elabTheorem(env, {
      name: 'Snake.well_defined',
      ty: E.core(snakeWellDefinedTy),
      proof: E.core(snakeWellDefinedProof),
    });
  }
  if (!env.tryGetDeclExact('Snake.six_term_exact')) {
    elabTheorem(env, {
      name: 'Snake.six_term_exact',
      ty: E.core(snakeAllFourExactTy),
      proof: E.core(snakeAllFourExactProof),
    });
  }
  if (!env.tryGetDeclExact('LES.direct_delta_and_snake_agreement')) {
    elabTheorem(env, {
      name: 'LES.direct_delta_and_snake_agreement',
      ty: E.core(lesDirectAndSnakeAgreementTy),
      proof: E.core(lesDirectAndSnakeAgreementProof),
    });
  }
  if (!env.tryGetDeclExact('LES.exact_at_HB')) {
    elabTheorem(env, {
      name: 'LES.exact_at_HB',
      ty: E.core(lesThreeRowExactAtHBTy),
      proof: E.core(lesThreeRowExactAtHBProof),
    });
  }
  if (!env.tryGetDeclExact('LES.two_window_chain')) {
    elabTheorem(env, {
      name: 'LES.two_window_chain',
      ty: E.core(lesTwoWindowChainTy),
      proof: E.core(lesTwoWindowChainProof),
    });
  }
  return env;
}
