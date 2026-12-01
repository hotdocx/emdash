/**
 * Phase W2 Standard Library Bridge (`CyclicAlg` in `Cat.SpectralSeq`):
 *
 * Installs `0`-axiom LCF trusted-kernel definitions (`0` let-redexes, reusing `DeRhamAlg._dr*`
 * matrix/SNF/mod-p primitives, `< 10 ms` initialization) for:
 *   - `CyclicAlg.CyclicCert charMod m0 m1 m2 b1 b2 B0 B1 ranks`
 *     verifying inside `src/check.ts`:
 *       1. Exact matrix shapes `b1 : m0 x m1`, `b2 : m1 x m2`, `B0 : m1 x m0`, `B1 : m2 x m1`,
 *          and 6-element `ranks = [hh0, hh1, hc0, hc1, hpEven, hpOdd]`;
 *       2. Field characteristic validity (`charMod = 0` for `Q`, or `charMod >= 2` prime for `F_p`);
 *       3. All 5 Kassel–Loday mixed-complex identities:
 *            `b1 * b2 == 0`, `B1 * B0 == 0`, `b1 * B0 == 0`, `B1 * b2 == 0`,
 *            and `B0 * b1 + b2 * B1 == 0` (`b B + B b = 0`);
 *       4. Invertible change-of-basis witnesses diagonalizing `b1`, `b2`,
 *          `D_even = [B0 | b2]`, and `D_odd = [[b1]; [B1]]` to exact ranks `r_b1, r_b2, r_ev, r_od`;
 *       5. Simultaneous `HH_*`, `HC_*`, and `HP_*` rank equations!
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolG,
  boolTrue,
  cons,
  eqG,
  fstG,
  globalRef,
  lamG,
  listElim,
  listG,
  natElim,
  natG,
  nil,
  piG,
  sigmaG,
  sndG,
  succ,
  sumG,
  zero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  CyclicCertResult,
  ForgedCyclicOverrides,
  buildBaseFieldRatCyclicSpec,
  buildChar2DualNumbersSurvivalSpec,
  buildCyclicCertWitnessTerm,
  buildDualNumbersRatGoodwillieSpec,
  buildPuncturedGmLaurentCyclicSpec,
  computeCyclicCertData,
  installCyclicTacticsOnly,
  mkCyclicWitnessDataTupleType,
  mkSingleRankWitnessTupleType,
} from '../../prebuilt/types/cas/cyclic_homology';
import { IntMatrix2D } from '../../prebuilt/types/cas/derham_hkr';
import { getDeRhamKernelGlobalEnv, installDeRhamBridge } from './derham_bridge';

export function installCyclicDefsWithCallback(
  defFn: (fullName: string, ty: Term, body: Term) => void,
): void {
  const intTy = sumG(natG, natG);
  const rowTy = listG(intTy);
  const matTy = listG(rowTy);
  const listNatTy = listG(natG);
  const grpd0: Term = { tag: 'grpd-u', level: 0 };

  const bAndRef = globalRef('DeRhamAlg._drBoolAnd');
  const bAnd = (a: Term, b: Term): Term => appG(bAndRef, a, b);
  const bAndAll = (xs: readonly Term[]): Term => {
    if (xs.length === 0) return boolTrue;
    let acc = xs[xs.length - 1]!;
    for (let i = xs.length - 2; i >= 0; i--) {
      acc = bAnd(xs[i]!, acc);
    }
    return acc;
  };

  const natAddRef = globalRef('DeRhamAlg._drNatAdd');
  const natEqRef = globalRef('DeRhamAlg._drNatEq');
  const validCharModRef = globalRef('DeRhamAlg._drValidCharMod');
  const intAddRef = globalRef('DeRhamAlg._drIntAdd');
  const lenNatRef = globalRef('DeRhamAlg._drLenNat');
  const nthNatRef = globalRef('DeRhamAlg._drNthNat');
  const nthRowRef = globalRef('DeRhamAlg._drNthRow');
  const matEntryRef = globalRef('DeRhamAlg._drMatEntry');
  const checkMatShapeRef = globalRef('DeRhamAlg._drCheckMatShape');
  const matMulRef = globalRef('DeRhamAlg._drMatMul');
  const isZeroMatRef = globalRef('DeRhamAlg._drIsZeroMat');
  const verifyRankStepRef = globalRef('DeRhamAlg._drVerifyRankStep');

  // 1. List append helpers for `[B0 | b2]` (`_cyHorizConcat`) and `[[b1]; [B1]]` (`_cyVertConcat`)
  const mkAppendFn = (elemTy: Term, hint: string): Term =>
    lamG('xs', listG(elemTy), (xs) =>
      lamG('ys', listG(elemTy), (ys) =>
        listElim(
          elemTy,
          hint,
          () => listG(elemTy),
          ys,
          ['h', '_t', 'ih'],
          (h, _t, ih) => cons(elemTy, h, ih),
          xs,
        ),
      ),
    );

  defFn('CyclicAlg._cyAppendRow', arrG(rowTy, arrG(rowTy, rowTy)), mkAppendFn(intTy, '_cyar'));
  const appendRowRef = globalRef('CyclicAlg._cyAppendRow');

  defFn('CyclicAlg._cyVertConcat', arrG(matTy, arrG(matTy, matTy)), mkAppendFn(rowTy, '_cyvc'));
  const vertConcatRef = globalRef('CyclicAlg._cyVertConcat');

  defFn(
    'CyclicAlg._cyHorizConcat',
    arrG(natG, arrG(matTy, arrG(matTy, matTy))),
    lamG('rows', natG, (rows) =>
      lamG('A', matTy, (A) =>
        lamG('B', matTy, (B) =>
          appG(
            natElim(
              '_cyhc',
              () => arrG(natG, matTy),
              lamG('_i', natG, () => nil(rowTy)),
              ['_r', 'rec'],
              (_r, rec) =>
                lamG('i', natG, (i) =>
                  cons(
                    rowTy,
                    appG(appendRowRef, appG(nthRowRef, i, A), appG(nthRowRef, i, B)),
                    appG(rec, succ(i)),
                  ),
                ),
              rows,
            ),
            zero,
          ),
        ),
      ),
    ),
  );
  const horizConcatRef = globalRef('CyclicAlg._cyHorizConcat');

  // 2. Matrix addition `A + B` (`rows x cols`) for `B0 * b1 + b2 * B1`
  defFn(
    'CyclicAlg._cyAddRowAux',
    arrG(matTy, arrG(matTy, arrG(natG, arrG(natG, arrG(natG, rowTy))))),
    lamG('A', matTy, (A) =>
      lamG('B', matTy, (B) =>
        lamG('i', natG, (i) =>
          lamG('remCols', natG, (remCols) =>
            appG(
              natElim(
                '_cyara',
                () => arrG(natG, rowTy),
                lamG('_j', natG, () => nil(intTy)),
                ['_rc', 'rec'],
                (_rc, rec) =>
                  lamG('j', natG, (j) =>
                    cons(
                      intTy,
                      appG(intAddRef, appG(matEntryRef, A, i, j), appG(matEntryRef, B, i, j)),
                      appG(rec, succ(j)),
                    ),
                  ),
                remCols,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const addRowAuxRef = globalRef('CyclicAlg._cyAddRowAux');

  defFn(
    'CyclicAlg._cyMatAdd',
    arrG(natG, arrG(natG, arrG(matTy, arrG(matTy, matTy)))),
    lamG('rows', natG, (rows) =>
      lamG('cols', natG, (cols) =>
        lamG('A', matTy, (A) =>
          lamG('B', matTy, (B) =>
            appG(
              natElim(
                '_cyma',
                () => arrG(natG, matTy),
                lamG('_i', natG, () => nil(rowTy)),
                ['_rr', 'rec'],
                (_rr, rec) =>
                  lamG('i', natG, (i) =>
                    cons(rowTy, appG(addRowAuxRef, A, B, i, cols, zero), appG(rec, succ(i))),
                  ),
                rows,
              ),
              zero,
            ),
          ),
        ),
      ),
    ),
  );
  const matAddRef = globalRef('CyclicAlg._cyMatAdd');

  // 3. Packed single-rank verifier & `CyclicAlg.CyclicCert`
  const singleRwTy = mkSingleRankWitnessTupleType();
  defFn('CyclicAlg._cySingleRankTy', grpd0, singleRwTy);
  const singleRwTyRef = globalRef('CyclicAlg._cySingleRankTy');

  defFn(
    'CyclicAlg._cyVerifySingleRank',
    arrG(natG, arrG(natG, arrG(natG, arrG(matTy, arrG(singleRwTyRef, boolG))))),
    lamG('cm', natG, (cm) =>
      lamG('rows', natG, (rows) =>
        lamG('cols', natG, (cols) =>
          lamG('M', matTy, (M) =>
            lamG('rw', singleRwTyRef, (rw) => {
              const rk = fstG(rw);
              const q2 = sndG(rw);
              const U = fstG(q2);
              const q3 = sndG(q2);
              const UInv = fstG(q3);
              const q4 = sndG(q3);
              const V = fstG(q4);
              const VInv = sndG(q4);
              return appG(verifyRankStepRef, cm, rows, cols, M, rk, U, UInv, V, VInv);
            }),
          ),
        ),
      ),
    ),
  );
  const verifySingleRankRef = globalRef('CyclicAlg._cyVerifySingleRank');

  const dataTupleTy = mkCyclicWitnessDataTupleType();
  defFn('CyclicAlg._cyWitnessDataTy', grpd0, dataTupleTy);
  const dataTyRef = globalRef('CyclicAlg._cyWitnessDataTy');

  const n1Lit = succ(zero);
  const n2Lit = succ(n1Lit);
  const n3Lit = succ(n2Lit);
  const n4Lit = succ(n3Lit);
  const n5Lit = succ(n4Lit);
  const n6Lit = succ(n5Lit);

  defFn(
    'CyclicAlg._cyVerifyCyclicPacked',
    arrG(
      natG,
      arrG(
        natG,
        arrG(
          natG,
          arrG(
            natG,
            arrG(
              matTy,
              arrG(matTy, arrG(matTy, arrG(matTy, arrG(listNatTy, arrG(dataTyRef, boolG))))),
            ),
          ),
        ),
      ),
    ),
    lamG('cm', natG, (cm) =>
      lamG('m0', natG, (m0) =>
        lamG('m1', natG, (m1) =>
          lamG('m2', natG, (m2) =>
            lamG('b1', matTy, (b1) =>
              lamG('b2', matTy, (b2) =>
                lamG('B0', matTy, (B0) =>
                  lamG('B1', matTy, (B1) =>
                    lamG('ranks', listNatTy, (ranks) =>
                      lamG('w', dataTyRef, (w) => {
                        const wB1 = fstG(w);
                        const s2 = sndG(w);
                        const wB2 = fstG(s2);
                        const s3 = sndG(s2);
                        const wEv = fstG(s3);
                        const wOd = sndG(s3);

                        const rB1 = fstG(wB1);
                        const rB2 = fstG(wB2);
                        const rEv = fstG(wEv);
                        const rOd = fstG(wOd);

                        const m02 = appG(natAddRef, m0, m2);
                        const dEven = appG(horizConcatRef, m1, B0, b2);
                        const dOdd = appG(vertConcatRef, b1, B1);

                        const hh0 = appG(nthNatRef, zero, ranks);
                        const hh1 = appG(nthNatRef, n1Lit, ranks);
                        const hc0 = appG(nthNatRef, n2Lit, ranks);
                        const hc1 = appG(nthNatRef, n3Lit, ranks);
                        const hpEv = appG(nthNatRef, n4Lit, ranks);
                        const hpOd = appG(nthNatRef, n5Lit, ranks);

                        return bAndAll([
                          appG(validCharModRef, cm),
                          appG(checkMatShapeRef, m0, m1, b1),
                          appG(checkMatShapeRef, m1, m2, b2),
                          appG(checkMatShapeRef, m1, m0, B0),
                          appG(checkMatShapeRef, m2, m1, B1),
                          appG(natEqRef, appG(lenNatRef, ranks), n6Lit),
                          // 5 Kassel-Loday mixed-complex identities:
                          appG(isZeroMatRef, cm, appG(matMulRef, m0, m1, m2, b1, b2)),
                          appG(isZeroMatRef, cm, appG(matMulRef, m2, m1, m0, B1, B0)),
                          appG(isZeroMatRef, cm, appG(matMulRef, m0, m1, m0, b1, B0)),
                          appG(isZeroMatRef, cm, appG(matMulRef, m2, m1, m2, B1, b2)),
                          appG(
                            isZeroMatRef,
                            cm,
                            appG(
                              matAddRef,
                              m1,
                              m1,
                              appG(matMulRef, m1, m0, m1, B0, b1),
                              appG(matMulRef, m1, m2, m1, b2, B1),
                            ),
                          ),
                          // 4 rank diagonalizations:
                          appG(verifySingleRankRef, cm, m0, m1, b1, wB1),
                          appG(verifySingleRankRef, cm, m1, m2, b2, wB2),
                          appG(verifySingleRankRef, cm, m1, m02, dEven, wEv),
                          appG(verifySingleRankRef, cm, m02, m1, dOdd, wOd),
                          // 6 exact `HH_*`, `HC_*`, `HP_*` dimension equations:
                          appG(natEqRef, appG(natAddRef, hh0, rB1), m0),
                          appG(natEqRef, appG(natAddRef, hh1, appG(natAddRef, rB1, rB2)), m1),
                          appG(natEqRef, hc0, hh0),
                          appG(natEqRef, appG(natAddRef, hc1, appG(natAddRef, rB1, rEv)), m1),
                          appG(natEqRef, appG(natAddRef, hpEv, appG(natAddRef, rEv, rOd)), m02),
                          appG(natEqRef, appG(natAddRef, hpOd, appG(natAddRef, rOd, rEv)), m1),
                        ]);
                      }),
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
  const verifyPackedRef = globalRef('CyclicAlg._cyVerifyCyclicPacked');

  defFn(
    'CyclicAlg.CyclicCert',
    piG('_cm', natG, () =>
      piG('_m0', natG, () =>
        piG('_m1', natG, () =>
          piG('_m2', natG, () =>
            piG('_b1', matTy, () =>
              piG('_b2', matTy, () =>
                piG('_B0', matTy, () =>
                  piG('_B1', matTy, () => piG('_rks', listNatTy, () => grpd0)),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
    lamG('cm', natG, (cm) =>
      lamG('m0', natG, (m0) =>
        lamG('m1', natG, (m1) =>
          lamG('m2', natG, (m2) =>
            lamG('b1', matTy, (b1) =>
              lamG('b2', matTy, (b2) =>
                lamG('B0', matTy, (B0) =>
                  lamG('B1', matTy, (B1) =>
                    lamG('ranks', listNatTy, (ranks) =>
                      sigmaG('w', dataTyRef, (w) =>
                        eqG(
                          boolG,
                          appG(verifyPackedRef, cm, m0, m1, m2, b1, b2, B0, B1, ranks, w),
                          boolTrue,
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
}

let cachedCyclicKernelEnv: GlobalEnv | null = null;

export function getCyclicKernelGlobalEnv(): GlobalEnv {
  if (cachedCyclicKernelEnv) return cachedCyclicKernelEnv;
  let g = getDeRhamKernelGlobalEnv();
  installCyclicDefsWithCallback((fullName, ty, body) => {
    g = declareDef(g, fullName, ty, body);
  });
  cachedCyclicKernelEnv = g;
  return g;
}

export function certifyCyclicInKernel(
  charMod: number,
  m0: number,
  m1: number,
  m2: number,
  b1: IntMatrix2D,
  b2: IntMatrix2D,
  B0: IntMatrix2D,
  B1: IntMatrix2D,
  forgedOverrides?: ForgedCyclicOverrides,
): {
  readonly solved: CyclicCertResult;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeCyclicCertData(charMod, m0, m1, m2, b1, b2, B0, B1);
  const { certTypeTerm, certProofTerm } = buildCyclicCertWitnessTerm(solved, forgedOverrides);
  const verifiedEnv = declareTheorem(
    getCyclicKernelGlobalEnv(),
    '__cas_cyclic_verified',
    certTypeTerm,
    certProofTerm,
  );
  if (verifiedEnv.lookup('__cas_cyclic_verified').axiomsUsed.size !== 0) {
    throw new Error('Unexpected axiom dependency in CyclicAlg.CyclicCert');
  }
  return { solved, certTypeTerm, certProofTerm };
}

export function installCyclicBridge(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('DeRhamAlg.DeRhamCert')) {
    installDeRhamBridge(env);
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

  if (!env.tryGetDeclExact('CyclicAlg.CyclicCert')) {
    installCyclicDefsWithCallback(defCore);
  }

  if (!env.tryGetDeclExact('CyclicAlg.dual_numbers_q_goodwillie_cert')) {
    for (const [name, spec] of [
      ['CyclicAlg.base_field_q_cyclic_cert', buildBaseFieldRatCyclicSpec()],
      ['CyclicAlg.dual_numbers_q_goodwillie_cert', buildDualNumbersRatGoodwillieSpec()],
      ['CyclicAlg.char2_dual_numbers_survival_cert', buildChar2DualNumbersSurvivalSpec()],
      ['CyclicAlg.punctured_gm_laurent_cyclic_cert', buildPuncturedGmLaurentCyclicSpec()],
    ] as const) {
      const s = computeCyclicCertData(
        spec.charMod,
        spec.m0,
        spec.m1,
        spec.m2,
        spec.b1,
        spec.b2,
        spec.B0,
        spec.B1,
      );
      const w = buildCyclicCertWitnessTerm(s);
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  installCyclicTacticsOnly(env);
  return env;
}
