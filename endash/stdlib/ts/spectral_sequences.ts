/**
 * Phase S3 Standard Library (`Cat.SpectralSeq` — Benchmark B3 & `NC-13b` Part 2):
 *   1. Categorical **Massey Exact Couples** `ExactCouple(P)` in any `PreadditiveCat` `P`:
 *      `(D, E, i : D -> D, j : D -> E, k : E -> D)` with exactness `j ∘ i = 0`, `k ∘ j = 0`, `i ∘ k = 0`,
 *      page differential `d := j ∘ k : E -> E`, machine-checked proof **`d ∘ d = 0`**
 *      (`exactCoupleDiffSqZeroProof`), and canonical **Derived Page Homology**
 *      `E' := H(E, d)` (`derivedCoupleWindow`, reusing `chainComplexWindow1G` from `Cat.Homology`!);
 *   2. Categorical **2-Step Filtered Complexes** `FilteredComplex2(P)` (`0 -> F^1 C -> C -> G^0 C -> 0`);
 *   3. LCF-Certified **`CohomologyCert`** theorems across `Ext`/`Tor`, **UCSS**, and **AHSS**:
 *      - `ext1_z2_z2_cert` (`Ext^1_Z(Z/2, Z/2) = Z/2`),
 *      - `ext1_z4_z6_gcd2_cert` (`Ext^1_Z(Z/4, Z/6) = Z/gcd(4,6) = Z/2`),
 *      - `tor1_z4_z6_gcd2_cert` (`Tor_1^Z(Z/4, Z/6) = Z/2`),
 *      - `koszul_f2x_ext1_cert` (`Ext^1_{F_2[x]}(F_2, F_2) = F_2`),
 *      - `koszul_f2xy_ext2_cert` (`Ext^2_{F_2[x,y]}(F_2, F_2) = F_2`),
 *      - **UCSS on `RP^2`**: `ucss_rp2_h1_zero_cert` (`H^1(RP^2; Z) = 0`) &
 *        `ucss_rp2_h2_torsion_cert` (`H_1 = Z/2 => H^2(RP^2; Z) = Z/2`),
 *      - **AHSS on `S^1, T^2, RP^2, CP^2`, & `KU^*(RP^2)`**:
 *        `ahss_s1_h1_cert`, `ahss_torus_h1_cert`, `ahss_rp2_e2_torsion_cert`,
 *        `ahss_cp2_h2_cert`, and `ahss_ku_rp2_torsion_cert`!
 *
 * **`0 LOC` TCB delta**; **`0` axioms** (`axiomsUsed.size === 0`).
 */

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  eqAp,
  eqG,
  globalRef,
  grpdU,
  lamG,
  pairG,
  pairNonDepG,
  piG,
  prodG,
  sigmaG,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { mkMatrix, zeroMatrix } from '../../prebuilt/types/cas/matrix';
import { mkPresentedModule } from '../../prebuilt/types/cas/modules_complexes';
import {
  F2FieldDomain,
  F2FieldReifySpec,
  F2PolyReifySpec,
  IntReifySpec,
  QPolyReifySpec,
  RatFieldReifySpec,
  ReifyRingSpec,
  installCasBridgeAndTactics,
} from '../../prebuilt/types/cas/reify_proofs';
import {
  CohomologyStepResult,
  buildCP2AhssComplex,
  buildCircleAhssComplex,
  buildCohomologyCertWitnessTerm,
  buildRP2AhssComplex,
  buildRP2ComplexKTheoryAhss,
  buildTorusAhssComplex,
  computeExtModule,
  computeFilteredSpectralSequence,
  computeKoszulPoly2Ext,
  computeRP2IntegralUCSS,
  computeTorModule,
  installCohomologyCertDefsWithCallback,
  installSpectralSeqTacticsOnly,
} from '../../prebuilt/types/cas/resolutions_spectral_seq';
import { IntRing } from '../../prebuilt/types/cas/rings';
import { cokernelDataG, installAbelianAdjunctions, kerLift, kerObj, kernelDataG } from './abelian_adjunctions';
import {
  cat1Assoc,
  cat1Comp,
  cat1Hom,
  cat1Obj,
  eqChain,
  installCat1AndAdditive,
  preCat,
  preCompZeroLeft,
  preCompZeroRight,
  preZeroMor,
  preadditiveCatG,
  projAt,
} from './cat1_additive';
import { chainComplexWindow1G, installHomologyLesAndSnake } from './homology_les_snake';
import { installHottCircle } from './hott_circle';
import { installJoinConesAndSpectra } from './join_cones_spectra';
import { installNatLemmas } from './nat_lemmas';
import { installPrelude } from './prelude';
import { installSpectraAndCohomology } from './spectra_cohomology';
import { installStableCategoriesAndExt } from './stable_infinity_ext';

// ============================================================================
// 1. Categorical Massey Exact Couples `ExactCouple(P)` & `d ∘ d = 0` (`0` axioms!)
// ============================================================================

/**
 * Massey Exact Couple in `P : PreadditiveCat`:
 *   `(D : Obj, E : Obj, i : D -> D, j : D -> E, k : E -> D)`
 * with exact-triangle zero-composition laws `j ∘ i = 0`, `k ∘ j = 0`, `i ∘ k = 0`!
 */
export function exactCoupleG(P: Term): Term {
  const C = preCat(P);
  const Obj = cat1Obj(C);
  return sigmaG('D', Obj, (D) =>
    sigmaG('E', Obj, (E) =>
      sigmaG('i', cat1Hom(C, D, D), (i) =>
        sigmaG('j', cat1Hom(C, D, E), (j) =>
          sigmaG('k', cat1Hom(C, E, D), (k) =>
            prodG(
              eqG(cat1Hom(C, D, E), cat1Comp(C, D, D, E, j, i), preZeroMor(P, D, E)),
              prodG(
                eqG(cat1Hom(C, D, D), cat1Comp(C, D, E, D, k, j), preZeroMor(P, D, D)),
                eqG(cat1Hom(C, E, D), cat1Comp(C, E, D, D, i, k), preZeroMor(P, E, D)),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

export const ecObjD = (EC: Term): Term => projAt(EC, 0, 8);
export const ecObjE = (EC: Term): Term => projAt(EC, 1, 8);
export const ecMorI = (EC: Term): Term => projAt(EC, 2, 8);
export const ecMorJ = (EC: Term): Term => projAt(EC, 3, 8);
export const ecMorK = (EC: Term): Term => projAt(EC, 4, 8);
export const ecJiZero = (EC: Term): Term => projAt(EC, 5, 8);
export const ecKjZero = (EC: Term): Term => projAt(EC, 6, 8);
export const ecIkZero = (EC: Term): Term => projAt(EC, 7, 8);

/** Induced page differential `d := j ∘ k : E -> E` of a Massey exact couple. */
export function exactCoupleDiffTerm(P: Term, EC: Term): Term {
  const C = preCat(P);
  const D = ecObjD(EC);
  const E = ecObjE(EC);
  return cat1Comp(C, E, D, E, ecMorJ(EC), ecMorK(EC));
}

/**
 * **Theorem `exactCoupleDiffSqZeroProof` (`0` axioms!)**:
 * In ANY `PreadditiveCat` `P` and for ANY `EC : ExactCouple(P)`, the Massey differential
 * `d := j ∘ k : E -> E` satisfies `d ∘ d = 0`:
 *   `(j ∘ k) ∘ (j ∘ k) = j ∘ ((k ∘ j) ∘ k) = j ∘ (0 ∘ k) = j ∘ 0 = 0`!
 */
export const exactCoupleDiffSqZeroTy: Term = piG('P', preadditiveCatG, (P) =>
  piG('EC', exactCoupleG(P), (EC) => {
    const C = preCat(P);
    const E = ecObjE(EC);
    const d = exactCoupleDiffTerm(P, EC);
    return eqG(cat1Hom(C, E, E), cat1Comp(C, E, E, E, d, d), preZeroMor(P, E, E));
  }),
);

export const exactCoupleDiffSqZeroProof: Term = lamG('P', preadditiveCatG, (P) =>
  lamG('EC', exactCoupleG(P), (EC) => {
    const C = preCat(P);
    const D = ecObjD(EC);
    const E = ecObjE(EC);
    const j = ecMorJ(EC);
    const k = ecMorK(EC);
    const kjZero = ecKjZero(EC); // `k ∘ j = 0_{D,D}`
    const d = cat1Comp(C, E, D, E, j, k);
    const kj = cat1Comp(C, D, E, D, k, j);

    return eqChain(cat1Hom(C, E, E), [
      // 1. `(j ∘ k) ∘ d = j ∘ (k ∘ d)`
      {
        lhs: cat1Comp(C, E, E, E, d, d),
        rhs: cat1Comp(C, E, D, E, j, cat1Comp(C, E, E, D, k, d)),
        proof: eqAp(
          cat1Hom(C, E, E),
          cat1Hom(C, E, E),
          lamG('w', cat1Hom(C, E, E), (w) => w),
          cat1Comp(C, E, E, E, d, d),
          cat1Comp(C, E, D, E, j, cat1Comp(C, E, E, D, k, d)),
          {
            tag: 'eq-sym',
            ty: cat1Hom(C, E, E),
            lhs: cat1Comp(C, E, D, E, j, cat1Comp(C, E, E, D, k, d)),
            rhs: cat1Comp(C, E, E, E, d, d),
            path: cat1Assoc(C, E, E, D, E, j, k, d),
          },
        ),
      },
      // 2. `j ∘ (k ∘ (j ∘ k)) = j ∘ ((k ∘ j) ∘ k)`
      {
        lhs: cat1Comp(C, E, D, E, j, cat1Comp(C, E, E, D, k, d)),
        rhs: cat1Comp(C, E, D, E, j, cat1Comp(C, E, D, D, kj, k)),
        proof: eqAp(
          cat1Hom(C, E, D),
          cat1Hom(C, E, E),
          lamG('u', cat1Hom(C, E, D), (u) => cat1Comp(C, E, D, E, j, u)),
          cat1Comp(C, E, E, D, k, d),
          cat1Comp(C, E, D, D, kj, k),
          cat1Assoc(C, E, D, E, D, k, j, k),
        ),
      },
      // 3. `j ∘ ((k ∘ j) ∘ k) = j ∘ (0_{D,D} ∘ k)`
      {
        lhs: cat1Comp(C, E, D, E, j, cat1Comp(C, E, D, D, kj, k)),
        rhs: cat1Comp(C, E, D, E, j, cat1Comp(C, E, D, D, preZeroMor(P, D, D), k)),
        proof: eqAp(
          cat1Hom(C, D, D),
          cat1Hom(C, E, E),
          lamG('z', cat1Hom(C, D, D), (z) =>
            cat1Comp(C, E, D, E, j, cat1Comp(C, E, D, D, z, k)),
          ),
          kj,
          preZeroMor(P, D, D),
          kjZero,
        ),
      },
      // 4. `j ∘ (0_{D,D} ∘ k) = j ∘ 0_{E,D}`
      {
        lhs: cat1Comp(C, E, D, E, j, cat1Comp(C, E, D, D, preZeroMor(P, D, D), k)),
        rhs: cat1Comp(C, E, D, E, j, preZeroMor(P, E, D)),
        proof: eqAp(
          cat1Hom(C, E, D),
          cat1Hom(C, E, E),
          lamG('u', cat1Hom(C, E, D), (u) => cat1Comp(C, E, D, E, j, u)),
          cat1Comp(C, E, D, D, preZeroMor(P, D, D), k),
          preZeroMor(P, E, D),
          preCompZeroRight(P, E, D, D, k),
        ),
      },
      // 5. `j ∘ 0_{E,D} = 0_{E,E}`
      {
        lhs: cat1Comp(C, E, D, E, j, preZeroMor(P, E, D)),
        rhs: preZeroMor(P, E, E),
        proof: preCompZeroLeft(P, E, D, E, j),
      },
    ]);
  }),
);

/**
 * **Derived Page Homology Window `derivedCouplePageWindow` (`0` axioms!)**:
 * Packages `(E --d--> E --d--> E)` + `exactCoupleDiffSqZeroProof` + `(kerD, cokerBeta)`
 * into a genuine `chainComplexWindow1G(P)` (`Cat.Homology`), whose homology object is `E' = H(E, d)`!
 */
export const derivedCouplePageWindowTy: Term = piG('P', preadditiveCatG, (P) =>
  piG('EC', exactCoupleG(P), (EC) => {
    const E = ecObjE(EC);
    const d = exactCoupleDiffTerm(P, EC);
    const dSqZero = appG(globalRef('SpectralSeq.exact_couple_diff_sq_zero'), P, EC);
    return piG('kerD', kernelDataG(P, E, E, d), (kerD) =>
      arrG(
        cokernelDataG(P, E, kerObj(kerD), kerLift(kerD, E, d, dSqZero)),
        chainComplexWindow1G(P),
      ),
    );
  }),
);

export const derivedCouplePageWindowDef: Term = lamG('P', preadditiveCatG, (P) =>
  lamG('EC', exactCoupleG(P), (EC) => {
    const C = preCat(P);
    const Obj = cat1Obj(C);
    const E = ecObjE(EC);
    const d = exactCoupleDiffTerm(P, EC);
    const dSqZero = appG(globalRef('SpectralSeq.exact_couple_diff_sq_zero'), P, EC);

    return lamG('kerD', kernelDataG(P, E, E, d), (kerD) =>
      lamG(
        'cokerB',
        cokernelDataG(P, E, kerObj(kerD), kerLift(kerD, E, d, dSqZero)),
        (cokerB) =>
          pairG(
            'C1',
            Obj,
            (C1) =>
              sigmaG('C0', Obj, (C0) =>
                sigmaG('Cm1', Obj, (Cm1) =>
                  sigmaG('d1', cat1Hom(C, C1, C0), (d1) =>
                    sigmaG('d0', cat1Hom(C, C0, Cm1), (d0) =>
                      sigmaG(
                        'cz',
                        eqG(
                          cat1Hom(C, C1, Cm1),
                          cat1Comp(C, C1, C0, Cm1, d0, d1),
                          preZeroMor(P, C1, Cm1),
                        ),
                        (cz) =>
                          sigmaG('kd0', kernelDataG(P, C0, Cm1, d0), (kd0) =>
                            cokernelDataG(P, C1, kerObj(kd0), kerLift(kd0, C1, d1, cz)),
                          ),
                      ),
                    ),
                  ),
                ),
              ),
            E,
            pairG(
              'C0',
              Obj,
              (C0) =>
                sigmaG('Cm1', Obj, (Cm1) =>
                  sigmaG('d1', cat1Hom(C, E, C0), (d1) =>
                    sigmaG('d0', cat1Hom(C, C0, Cm1), (d0) =>
                      sigmaG(
                        'cz',
                        eqG(
                          cat1Hom(C, E, Cm1),
                          cat1Comp(C, E, C0, Cm1, d0, d1),
                          preZeroMor(P, E, Cm1),
                        ),
                        (cz) =>
                          sigmaG('kd0', kernelDataG(P, C0, Cm1, d0), (kd0) =>
                            cokernelDataG(P, E, kerObj(kd0), kerLift(kd0, E, d1, cz)),
                          ),
                      ),
                    ),
                  ),
                ),
              E,
              pairG(
                'Cm1',
                Obj,
                (Cm1) =>
                  sigmaG('d1', cat1Hom(C, E, E), (d1) =>
                    sigmaG('d0', cat1Hom(C, E, Cm1), (d0) =>
                      sigmaG(
                        'cz',
                        eqG(
                          cat1Hom(C, E, Cm1),
                          cat1Comp(C, E, E, Cm1, d0, d1),
                          preZeroMor(P, E, Cm1),
                        ),
                        (cz) =>
                          sigmaG('kd0', kernelDataG(P, E, Cm1, d0), (kd0) =>
                            cokernelDataG(P, E, kerObj(kd0), kerLift(kd0, E, d1, cz)),
                          ),
                      ),
                    ),
                  ),
                E,
                pairG(
                  'd1',
                  cat1Hom(C, E, E),
                  (d1) =>
                    sigmaG('d0', cat1Hom(C, E, E), (d0) =>
                      sigmaG(
                        'cz',
                        eqG(
                          cat1Hom(C, E, E),
                          cat1Comp(C, E, E, E, d0, d1),
                          preZeroMor(P, E, E),
                        ),
                        (cz) =>
                          sigmaG('kd0', kernelDataG(P, E, E, d0), (kd0) =>
                            cokernelDataG(P, E, kerObj(kd0), kerLift(kd0, E, d1, cz)),
                          ),
                      ),
                    ),
                  d,
                  pairG(
                    'd0',
                    cat1Hom(C, E, E),
                    (d0) =>
                      sigmaG(
                        'cz',
                        eqG(
                          cat1Hom(C, E, E),
                          cat1Comp(C, E, E, E, d0, d),
                          preZeroMor(P, E, E),
                        ),
                        (cz) =>
                          sigmaG('kd0', kernelDataG(P, E, E, d0), (kd0) =>
                            cokernelDataG(P, E, kerObj(kd0), kerLift(kd0, E, d, cz)),
                          ),
                      ),
                    d,
                    pairG(
                      'cz',
                      eqG(cat1Hom(C, E, E), cat1Comp(C, E, E, E, d, d), preZeroMor(P, E, E)),
                      (cz) =>
                        sigmaG('kd0', kernelDataG(P, E, E, d), (kd0) =>
                          cokernelDataG(P, E, kerObj(kd0), kerLift(kd0, E, d, cz)),
                        ),
                      dSqZero,
                      pairG(
                        'kd0',
                        kernelDataG(P, E, E, d),
                        (kd0) => cokernelDataG(P, E, kerObj(kd0), kerLift(kd0, E, d, dSqZero)),
                        kerD,
                        cokerB,
                      ),
                    ),
                  ),
                ),
              ),
            ),
          ),
      ),
    );
  }),
);

/** Bounded 2-Step Filtered Chain Window `0 -> F^1 C --incl--> C --proj--> G^0 C -> 0` in `P : PreadditiveCat`. */
export function filteredComplex2G(P: Term): Term {
  const C = preCat(P);
  return sigmaG('F1', chainComplexWindow1G(P), (F1) =>
    sigmaG('Total', chainComplexWindow1G(P), (Total) =>
      sigmaG('Gr0', chainComplexWindow1G(P), (Gr0) => {
        const i0 = cat1Hom(C, projAt(F1, 1, 8), projAt(Total, 1, 8));
        const p0 = cat1Hom(C, projAt(Total, 1, 8), projAt(Gr0, 1, 8));
        return sigmaG('incl0', i0, (inc) =>
          sigmaG('proj0', p0, (prj) =>
            eqG(
              cat1Hom(C, projAt(F1, 1, 8), projAt(Gr0, 1, 8)),
              cat1Comp(C, projAt(F1, 1, 8), projAt(Total, 1, 8), projAt(Gr0, 1, 8), prj, inc),
              preZeroMor(P, projAt(F1, 1, 8), projAt(Gr0, 1, 8)),
            ),
          ),
        );
      }),
    ),
  );
}

// ============================================================================
// 2. Built-In Stdlib Installer (`Cat.SpectralSeq`, `0` axioms!)
// ============================================================================

let _cachedSpectralSeqGlobals: GlobalEnv | null = null;

function reifyNsMat<T>(spec: ReifyRingSpec<T>, stepMat: import('../../prebuilt/types/cas/matrix').DenseMatrix<T>): Term {
  const carrierRef = globalRef(`${spec.ns}.Carrier`);
  const zeroRef = globalRef(`${spec.ns}.zero`);
  const oneRef = globalRef(`${spec.ns}.one`);
  const rowTy = { tag: 'list-grpd' as const, elemTy: carrierRef };
  let rowsAcc: Term = { tag: 'nil', elemTy: rowTy };
  for (let r = stepMat.rows - 1; r >= 0; r--) {
    let rowAcc: Term = { tag: 'nil', elemTy: carrierRef };
    for (let c = stepMat.cols - 1; c >= 0; c--) {
      const v = stepMat.entries[r]![c]!;
      const elem = spec.domain.isZero(v)
        ? zeroRef
        : spec.domain.eq(v, spec.domain.one)
          ? oneRef
          : spec.reifyElem(v);
      rowAcc = { tag: 'cons', elemTy: carrierRef, head: elem, tail: rowAcc };
    }
    rowsAcc = { tag: 'cons', elemTy: rowTy, head: rowAcc, tail: rowsAcc };
  }
  return rowsAcc;
}

export function installSpectralSequences(env: ElabEnv): ElabEnv {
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
  if (!env.tryGetDeclExact('StableExt.ext_equiv_pi_neg_map_spectrum')) {
    installStableCategoriesAndExt(env);
  }
  if (!env.tryGetDeclExact('Cat1.Obj')) {
    installCat1AndAdditive(env);
  }
  if (!env.tryGetDeclExact('Abelian.KernelData')) {
    installAbelianAdjunctions(env);
  }
  if (!env.tryGetDeclExact('Homology._homologyMap')) {
    installHomologyLesAndSnake(env);
  }
  if (!env.tryGetDeclExact('IntRing.BasisChange')) {
    installCasBridgeAndTactics(env);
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

  // Register `${ns}.matZero` & `${ns}.CohomologyCert` across all 5 ring namespaces:
  for (const spec of [
    IntReifySpec as ReifyRingSpec<unknown>,
    F2FieldReifySpec as ReifyRingSpec<unknown>,
    F2PolyReifySpec as ReifyRingSpec<unknown>,
    RatFieldReifySpec as ReifyRingSpec<unknown>,
    QPolyReifySpec as ReifyRingSpec<unknown>,
  ]) {
    if (!env.tryGetDeclExact(`${spec.ns}.CohomologyCert`)) {
      installCohomologyCertDefsWithCallback(spec.ns, spec, (shortName, ty, body) => {
        defCore(`${spec.ns}.${shortName}`, ty, body);
      });
    }
  }

  const registerStepCert = <T>(name: string, spec: ReifyRingSpec<T>, step: CohomologyStepResult<T>): void => {
    const { certTypeTerm, certProofTerm } = buildCohomologyCertWitnessTerm(
      spec,
      step.dOut.rows,
      step.dOut.cols,
      step.dIn.cols,
      step.cycleBasis.cols,
      reifyNsMat(spec, step.dOut),
      reifyNsMat(spec, step.dIn),
      reifyNsMat(spec, step.snfOut.D),
      reifyNsMat(spec, step.snfH.D),
      reifyNsMat(spec, step.cycleBasis),
      reifyNsMat(spec, step.quotientRelations),
      step.snfOut,
      step.snfH,
    );
    thmCore(name, certTypeTerm, certProofTerm);
  };

  if (!env.tryGetDeclExact('SpectralSeq.exact_couple_diff_sq_zero')) {
    defCore(
      'SpectralSeq.ExactCouple',
      arrG(preadditiveCatG, grpdU(0)),
      lamG('P', preadditiveCatG, (P) => exactCoupleG(P)),
    );
    thmCore(
      'SpectralSeq.exact_couple_diff_sq_zero',
      exactCoupleDiffSqZeroTy,
      exactCoupleDiffSqZeroProof,
    );
    defCore(
      'SpectralSeq.derivedCouplePageWindow',
      derivedCouplePageWindowTy,
      derivedCouplePageWindowDef,
    );
    defCore(
      'SpectralSeq.FilteredComplex2',
      arrG(preadditiveCatG, grpdU(0)),
      lamG('P', preadditiveCatG, (P) => filteredComplex2G(P)),
    );

    // 1. Certified `Ext` & `Tor` computations over `Z` and Koszul `F_2[x, y]`:
    const Z2 = mkPresentedModule(IntRing, mkMatrix(IntRing, 1, 1, [[2n]]));
    const Z4 = mkPresentedModule(IntRing, mkMatrix(IntRing, 1, 1, [[4n]]));
    const Z6 = mkPresentedModule(IntRing, mkMatrix(IntRing, 1, 1, [[6n]]));
    registerStepCert('SpectralSeq.ext1_z2_z2_cert', IntReifySpec, computeExtModule(Z2, Z2, 1));
    registerStepCert('SpectralSeq.ext1_z4_z6_gcd2_cert', IntReifySpec, computeExtModule(Z4, Z6, 1));
    registerStepCert('SpectralSeq.tor1_z4_z6_gcd2_cert', IntReifySpec, computeTorModule(Z4, Z6, 1));

    const koszulF2xy = computeKoszulPoly2Ext(F2FieldDomain);
    registerStepCert('SpectralSeq.koszul_f2xy_ext1_cert', F2FieldReifySpec, koszulF2xy.ext1);
    registerStepCert('SpectralSeq.koszul_f2xy_ext2_cert', F2FieldReifySpec, koszulF2xy.ext2);

    // 2. Certified Universal Coefficient Spectral Sequence (UCSS) on `RP^2`:
    const ucssRP2_1 = computeRP2IntegralUCSS(1);
    const ucssRP2_2 = computeRP2IntegralUCSS(2);
    registerStepCert('SpectralSeq.ucss_rp2_h1_zero_cert', IntReifySpec, ucssRP2_1.directCohomology);
    registerStepCert(
      'SpectralSeq.ucss_rp2_h2_torsion_cert',
      IntReifySpec,
      ucssRP2_2.ext1HnMinus1G,
    );

    // 3. Certified Atiyah–Hirzebruch Spectral Sequences (`S^1`, `T^2`, `RP^2`, `CP^2`, `KU^*(RP^2)`):
    const s1SS = computeFilteredSpectralSequence(buildCircleAhssComplex(), 2, [0, 1], [0, 0]);
    const t2SS = computeFilteredSpectralSequence(buildTorusAhssComplex(), 2, [0, 2], [0, 0]);
    const rp2SS = computeFilteredSpectralSequence(buildRP2AhssComplex(), 2, [0, 2], [0, 0]);
    const cp2SS = computeFilteredSpectralSequence(buildCP2AhssComplex(), 3, [0, 4], [0, 0]);
    const kuRP2 = computeFilteredSpectralSequence(buildRP2ComplexKTheoryAhss(), 2, [0, 2], [-2, 0]);

    registerStepCert('SpectralSeq.ahss_s1_h1_cert', IntReifySpec, s1SS.getEntry(2, 1, 0).step);
    registerStepCert('SpectralSeq.ahss_torus_h1_cert', IntReifySpec, t2SS.getEntry(2, 1, 0).step);
    registerStepCert(
      'SpectralSeq.ahss_rp2_e2_torsion_cert',
      IntReifySpec,
      rp2SS.getEntry(2, 2, 0).step,
    );
    registerStepCert('SpectralSeq.ahss_cp2_h2_cert', IntReifySpec, cp2SS.getEntry(3, 2, 0).step);
    registerStepCert(
      'SpectralSeq.ahss_ku_rp2_torsion_cert',
      IntReifySpec,
      kuRP2.getEntry(2, 2, -2).step,
    );
  }

  installSpectralSeqTacticsOnly(env);
  void ecIkZero;
  void ecJiZero;
  void ecMorI;
  void pairNonDepG;
  return env;
}

export function ensureSpectralSeqGlobals(): GlobalEnv {
  if (!_cachedSpectralSeqGlobals) {
    const env = ElabEnv.empty();
    installSpectralSequences(env);
    _cachedSpectralSeqGlobals = env.globals;
  }
  return _cachedSpectralSeqGlobals;
}
