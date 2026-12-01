/**
 * Wave 15 Standard Library Bridge (`SmithAlg` in `Cat.SpectralSeq`):
 *   - Part 1 (Phase N2): `SmithAlg.SmithDvrCert` (`by cas_smith`)
 *   - Part 2 (Phase N3): `SmithAlg.ResultantLteCert` (`by cas_resultant`)
 *   - Part 3 (Phase N4): `SmithAlg.GaussGrowthCert` (`by cas_gauss`)
 *
 * `0` let-redexes, `0` axioms, `0 LOC` TCB delta.
 */

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolFalse,
  boolG,
  boolTrue,
  cons,
  eqG,
  fstG,
  globalRef,
  ifBool,
  inl,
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
  ForgedGaussGrowthOverrides,
  ForgedResultantLteOverrides,
  ForgedSmithDvrOverrides,
  GaussGrowthCertResult,
  ResultantLteCertResult,
  SmithDvrCertResult,
  buildGaussF3Psi1Spec,
  buildGaussF5Psi2Spec,
  buildGaussF7Psi3Spec,
  buildGaussGrowthCertWitnessTerm,
  buildResultantLteCertWitnessTerm,
  buildResultantQuadLinP3Spec,
  buildResultantQuadLinP5Spec,
  buildResultantTwoQuadsP7Spec,
  buildSmith2x2Diag4And6To2And12At2Spec,
  buildSmith2x2Torsion2And6At2Spec,
  buildSmith3x3Torsion3And15At3Spec,
  buildSmithDvrCertWitnessTerm,
  computeGaussGrowthCertData,
  computeResultantLteCertData,
  computeSmithDvrCertData,
  installSmithResultantGaussTacticsOnly,
  mkGaussWitnessDataTupleType,
  mkResultantWitnessDataTupleType,
  mkSmithWitnessDataTupleType,
} from '../../prebuilt/types/cas/smith_resultant_gauss';
import {
  getThetaStepanovKernelGlobalEnv,
  installThetaStepanovBridge,
} from './theta_stepanov_bridge';

export function installSmithResultantGaussDefsWithCallback(
  defFn: (fullName: string, ty: Term, body: Term) => void,
): void {
  const intTy = sumG(natG, natG);
  const listNatTy = listG(natG);
  const listIntTy = listG(intTy);
  const grpd0: Term = { tag: 'grpd-u', level: 0 };

  const bAndRef = globalRef('DeRhamAlg._drBoolAnd');
  const natAddRef = globalRef('DeRhamAlg._drNatAdd');
  const natMulRef = globalRef('DeRhamAlg._drNatMul');
  const natEqRef = globalRef('DeRhamAlg._drNatEq');
  const natLtRef = globalRef('DeRhamAlg._drNatLt');
  const natModRef = globalRef('DeRhamAlg._drNatMod');
  const isPrimeNatRef = globalRef('DeRhamAlg._drIsPrimeNat');
  const intAbsRef = globalRef('DeRhamAlg._drIntAbs');
  const intAddRef = globalRef('DeRhamAlg._drIntAdd');
  const intMulRef = globalRef('DeRhamAlg._drIntMul');
  const intEqExactRef = globalRef('DeRhamAlg._drIntEqExact');
  const lenIntRef = globalRef('WeilAlg._wlLenInt');
  const nthIntRef = globalRef('WeilAlg._wlNthInt');
  const fpSubRef = globalRef('WeilAlg._wlFpSub');
  const fpMulRef = globalRef('WeilAlg._wlFpMul');
  const lenNatRef = globalRef('ThetaAlg._thLenNat');
  const nthNatRef = globalRef('ThetaAlg._thNthNat');
  const intSubRef = globalRef('ThetaAlg._thIntSub');
  const intIsNonnegRef = globalRef('ThetaAlg._thIntIsNonneg');

  const bAnd = (a: Term, b: Term): Term => appG(bAndRef, a, b);
  const bAndAll = (xs: readonly Term[]): Term => {
    if (xs.length === 0) return boolTrue;
    let acc = xs[xs.length - 1]!;
    for (let i = xs.length - 2; i >= 0; i--) {
      acc = bAnd(xs[i]!, acc);
    }
    return acc;
  };

  const n1Lit = succ(zero);
  const n2Lit = succ(n1Lit);
  const n3Lit = succ(n2Lit);
  const n4Lit = succ(n3Lit);
  const n5Lit = succ(n4Lit);
  const intZero = inl(natG, natG, zero);

  defFn(
    'SmithAlg._smNatPred',
    arrG(natG, natG),
    lamG('n', natG, (n) => natElim('_smnpr', () => natG, zero, ['k', '_ih'], (k) => k, n)),
  );
  const natPredRef = globalRef('SmithAlg._smNatPred');

  defFn(
    'SmithAlg._smNatPow',
    arrG(natG, arrG(natG, natG)),
    lamG('base', natG, (base) =>
      lamG('exp', natG, (exp) =>
        natElim(
          '_smnp',
          () => natG,
          n1Lit,
          ['_k', 'ih'],
          (_k, ih) => appG(natMulRef, base, ih),
          exp,
        ),
      ),
    ),
  );
  const natPowRef = globalRef('SmithAlg._smNatPow');

  defFn(
    'SmithAlg._smSumListNat',
    arrG(listNatTy, natG),
    lamG('xs', listNatTy, (xs) =>
      listElim(
        natG,
        '_smsln',
        () => natG,
        zero,
        ['h', '_t', 'ih'],
        (h, _t, ih) => appG(natAddRef, h, ih),
        xs,
      ),
    ),
  );
  const sumListNatRef = globalRef('SmithAlg._smSumListNat');

  defFn(
    'SmithAlg._smProdListNat',
    arrG(listNatTy, natG),
    lamG('xs', listNatTy, (xs) =>
      listElim(
        natG,
        '_smpln',
        () => natG,
        n1Lit,
        ['h', '_t', 'ih'],
        (h, _t, ih) => appG(natMulRef, h, ih),
        xs,
      ),
    ),
  );
  const prodListNatRef = globalRef('SmithAlg._smProdListNat');

  defFn(
    'SmithAlg._smAllPosNat',
    arrG(listNatTy, boolG),
    lamG('xs', listNatTy, (xs) =>
      listElim(
        natG,
        '_smapn',
        () => boolG,
        boolTrue,
        ['h', '_t', 'ih'],
        (h, _t, ih) => bAnd(appG(natLtRef, zero, h), ih),
        xs,
      ),
    ),
  );
  const allPosNatRef = globalRef('SmithAlg._smAllPosNat');

  defFn(
    'SmithAlg._smMatEntry',
    arrG(natG, arrG(natG, arrG(natG, arrG(listIntTy, intTy)))),
    lamG('n', natG, (n) =>
      lamG('r', natG, (r) =>
        lamG('c', natG, (c) =>
          lamG('flat', listIntTy, (flat) =>
            appG(nthIntRef, appG(natAddRef, appG(natMulRef, r, n), c), flat),
          ),
        ),
      ),
    ),
  );
  const matEntryRef = globalRef('SmithAlg._smMatEntry');

  defFn(
    'SmithAlg._smDotRowCol',
    arrG(natG, arrG(natG, arrG(natG, arrG(listIntTy, arrG(listIntTy, arrG(natG, intTy)))))),
    lamG('n', natG, (n) =>
      lamG('r', natG, (r) =>
        lamG('c', natG, (c) =>
          lamG('a', listIntTy, (a) =>
            lamG('b', listIntTy, (b) =>
              lamG('remK', natG, (remK) =>
                natElim(
                  '_smdrc',
                  () => intTy,
                  intZero,
                  ['k', 'ih'],
                  (k, ih) =>
                    appG(
                      intAddRef,
                      appG(
                        intMulRef,
                        appG(matEntryRef, n, r, k, a),
                        appG(matEntryRef, n, k, c, b),
                      ),
                      ih,
                    ),
                  remK,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const dotRowColRef = globalRef('SmithAlg._smDotRowCol');

  defFn(
    'SmithAlg._smMatMulRow',
    arrG(
      natG,
      arrG(
        natG,
        arrG(listIntTy, arrG(listIntTy, arrG(natG, arrG(natG, arrG(listIntTy, listIntTy))))),
      ),
    ),
    lamG('n', natG, (n) =>
      lamG('r', natG, (r) =>
        lamG('a', listIntTy, (a) =>
          lamG('b', listIntTy, (b) =>
            lamG('remC', natG, (remC) =>
              natElim(
                '_smmmr',
                () => arrG(natG, arrG(listIntTy, listIntTy)),
                lamG('_c', natG, () => lamG('rest', listIntTy, (rest) => rest)),
                ['_k', 'rec'],
                (_k, rec) =>
                  lamG('c', natG, (c) =>
                    lamG('rest', listIntTy, (rest) =>
                      cons(
                        intTy,
                        appG(dotRowColRef, n, r, c, a, b, n),
                        appG(rec, succ(c), rest),
                      ),
                    ),
                  ),
                remC,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const matMulRowRef = globalRef('SmithAlg._smMatMulRow');

  defFn(
    'SmithAlg._smMatMulRows',
    arrG(natG, arrG(listIntTy, arrG(listIntTy, arrG(natG, arrG(natG, listIntTy))))),
    lamG('n', natG, (n) =>
      lamG('a', listIntTy, (a) =>
        lamG('b', listIntTy, (b) =>
          lamG('remR', natG, (remR) =>
            natElim(
              '_smmmrs',
              () => arrG(natG, listIntTy),
              lamG('_r', natG, () => nil(intTy)),
              ['_k', 'rec'],
              (_k, rec) =>
                lamG('r', natG, (r) =>
                  appG(matMulRowRef, n, r, a, b, n, zero, appG(rec, succ(r))),
                ),
              remR,
            ),
          ),
        ),
      ),
    ),
  );
  const matMulRowsRef = globalRef('SmithAlg._smMatMulRows');

  defFn(
    'SmithAlg._smCheckProdRowDiag',
    arrG(
      natG,
      arrG(natG, arrG(listIntTy, arrG(listIntTy, arrG(listNatTy, arrG(natG, boolG))))),
    ),
    lamG('n', natG, (n) =>
      lamG('r', natG, (r) =>
        lamG('a', listIntTy, (a) =>
          lamG('b', listIntTy, (b) =>
            lamG('diag', listNatTy, (diag) =>
              lamG('remC', natG, (remC) =>
                natElim(
                  '_smcprd',
                  () => boolG,
                  boolTrue,
                  ['c', 'ih'],
                  (c, ih) =>
                    bAnd(
                      appG(
                        intEqExactRef,
                        appG(dotRowColRef, n, r, c, a, b, n),
                        ifBool(
                          intTy,
                          appG(natEqRef, r, c),
                          inl(natG, natG, appG(nthNatRef, r, diag)),
                          intZero,
                        ),
                      ),
                      ih,
                    ),
                  remC,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkProdRowDiagRef = globalRef('SmithAlg._smCheckProdRowDiag');

  defFn(
    'SmithAlg._smCheckProdIsDiagNat',
    arrG(natG, arrG(listIntTy, arrG(listIntTy, arrG(listNatTy, arrG(natG, boolG))))),
    lamG('n', natG, (n) =>
      lamG('a', listIntTy, (a) =>
        lamG('b', listIntTy, (b) =>
          lamG('diag', listNatTy, (diag) =>
            lamG('remR', natG, (remR) =>
              natElim(
                '_smcpid',
                () => boolG,
                boolTrue,
                ['r', 'ih'],
                (r, ih) => bAnd(appG(checkProdRowDiagRef, n, r, a, b, diag, n), ih),
                remR,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkProdIsDiagNatRef = globalRef('SmithAlg._smCheckProdIsDiagNat');

  defFn(
    'SmithAlg._smOnesList',
    arrG(natG, listNatTy),
    lamG('n', natG, (n) =>
      natElim(
        '_smol',
        () => listNatTy,
        nil(natG),
        ['_k', 'ih'],
        (_k, ih) => cons(natG, n1Lit, ih),
        n,
      ),
    ),
  );
  const onesListRef = globalRef('SmithAlg._smOnesList');

  defFn(
    'SmithAlg._smCheckSmithDivChain',
    arrG(listNatTy, arrG(listNatTy, arrG(natG, boolG))),
    lamG('ds', listNatTy, (ds) =>
      lamG('qs', listNatTy, (qs) =>
        lamG('rem', natG, (rem) =>
          natElim(
            '_smcsdc',
            () => boolG,
            boolTrue,
            ['i', 'ih'],
            (i, ih) =>
              bAnd(
                appG(
                  natEqRef,
                  appG(nthNatRef, succ(i), ds),
                  appG(natMulRef, appG(nthNatRef, i, qs), appG(nthNatRef, i, ds)),
                ),
                ih,
              ),
            rem,
          ),
        ),
      ),
    ),
  );
  const checkSmithDivChainRef = globalRef('SmithAlg._smCheckSmithDivChain');

  defFn(
    'SmithAlg._smCheckPrimeVals',
    arrG(natG, arrG(listNatTy, arrG(listNatTy, arrG(listNatTy, arrG(natG, boolG))))),
    lamG('p', natG, (p) =>
      lamG('ds', listNatTy, (ds) =>
        lamG('es', listNatTy, (es) =>
          lamG('us', listNatTy, (us) =>
            lamG('rem', natG, (rem) =>
              natElim(
                '_smcpv',
                () => boolG,
                boolTrue,
                ['i', 'ih'],
                (i, ih) => {
                  const di = appG(nthNatRef, i, ds);
                  const ei = appG(nthNatRef, i, es);
                  const ui = appG(nthNatRef, i, us);
                  return bAnd(
                    bAnd(
                      appG(natEqRef, di, appG(natMulRef, appG(natPowRef, p, ei), ui)),
                      appG(natLtRef, zero, appG(natModRef, ui, p)),
                    ),
                    ih,
                  );
                },
                rem,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkPrimeValsRef = globalRef('SmithAlg._smCheckPrimeVals');

  const smithDataTy = mkSmithWitnessDataTupleType();
  defFn('SmithAlg._smSmithWitnessDataTy', grpd0, smithDataTy);
  const smithDataTyRef = globalRef('SmithAlg._smSmithWitnessDataTy');

  defFn(
    'SmithAlg._smVerifySmithPacked',
    arrG(
      natG,
      arrG(
        natG,
        arrG(listIntTy, arrG(listNatTy, arrG(listNatTy, arrG(smithDataTyRef, boolG)))),
      ),
    ),
    lamG('n', natG, (n) =>
      lamG('p', natG, (p) =>
        lamG('matFlat', listIntTy, (matFlat) =>
          lamG('invFactors', listNatTy, (invFactors) =>
            lamG('summary', listNatTy, (summary) =>
              lamG('w', smithDataTyRef, (w) => {
                const uFlat = fstG(w);
                const r1 = sndG(w);
                const uInvFlat = fstG(r1);
                const r2 = sndG(r1);
                const vFlat = fstG(r2);
                const r3 = sndG(r2);
                const vInvFlat = fstG(r3);
                const r4 = sndG(r3);
                const divQuots = fstG(r4);
                const r5 = sndG(r4);
                const valExps = fstG(r5);
                const r6 = sndG(r5);
                const valUnits = fstG(r6);
                const detUnit = sndG(r6);

                const nSq = appG(natMulRef, n, n);
                const onesDiag = appG(onesListRef, n);
                const uaFlat = appG(matMulRowsRef, n, uFlat, matFlat, n, zero);
                const rankClaim = appG(nthNatRef, zero, summary);
                const absDetClaim = appG(nthNatRef, n1Lit, summary);
                const cokerLenClaim = appG(nthNatRef, n2Lit, summary);

                return bAndAll([
                  appG(natLtRef, zero, n),
                  appG(isPrimeNatRef, p),
                  appG(natEqRef, appG(lenIntRef, matFlat), nSq),
                  appG(natEqRef, appG(lenNatRef, invFactors), n),
                  appG(natEqRef, appG(lenNatRef, summary), n3Lit),
                  appG(natEqRef, appG(lenIntRef, uFlat), nSq),
                  appG(natEqRef, appG(lenIntRef, uInvFlat), nSq),
                  appG(natEqRef, appG(lenIntRef, vFlat), nSq),
                  appG(natEqRef, appG(lenIntRef, vInvFlat), nSq),
                  appG(natEqRef, succ(appG(lenNatRef, divQuots)), n),
                  appG(natEqRef, appG(lenNatRef, valExps), n),
                  appG(natEqRef, appG(lenNatRef, valUnits), n),
                  appG(checkProdIsDiagNatRef, n, uFlat, uInvFlat, onesDiag, n),
                  appG(checkProdIsDiagNatRef, n, uInvFlat, uFlat, onesDiag, n),
                  appG(checkProdIsDiagNatRef, n, vFlat, vInvFlat, onesDiag, n),
                  appG(checkProdIsDiagNatRef, n, vInvFlat, vFlat, onesDiag, n),
                  appG(checkProdIsDiagNatRef, n, uaFlat, vFlat, invFactors, n),
                  appG(allPosNatRef, invFactors),
                  appG(
                    checkSmithDivChainRef,
                    invFactors,
                    divQuots,
                    appG(lenNatRef, divQuots),
                  ),
                  appG(natEqRef, rankClaim, n),
                  appG(natEqRef, absDetClaim, appG(prodListNatRef, invFactors)),
                  appG(checkPrimeValsRef, p, invFactors, valExps, valUnits, n),
                  appG(natEqRef, cokerLenClaim, appG(sumListNatRef, valExps)),
                  appG(
                    natEqRef,
                    absDetClaim,
                    appG(natMulRef, appG(natPowRef, p, cokerLenClaim), detUnit),
                  ),
                  appG(natLtRef, zero, appG(natModRef, detUnit, p)),
                ]);
              }),
            ),
          ),
        ),
      ),
    ),
  );
  const verifySmithRef = globalRef('SmithAlg._smVerifySmithPacked');

  defFn(
    'SmithAlg.SmithDvrCert',
    piG('n', natG, () =>
      piG('p', natG, () =>
        piG('matFlat', listIntTy, () =>
          piG('invFactors', listNatTy, () => piG('summary', listNatTy, () => grpd0)),
        ),
      ),
    ),
    lamG('n', natG, (n) =>
      lamG('p', natG, (p) =>
        lamG('matFlat', listIntTy, (matFlat) =>
          lamG('invFactors', listNatTy, (invFactors) =>
            lamG('summary', listNatTy, (summary) =>
              sigmaG('w', smithDataTyRef, (w) =>
                eqG(
                  boolG,
                  appG(verifySmithRef, n, p, matFlat, invFactors, summary, w),
                  boolTrue,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );

  // ==========================================================================
  // Part 2 (Phase N3): `SmithAlg.ResultantLteCert` (`by cas_resultant`)
  // ==========================================================================

  defFn(
    'SmithAlg._smShiftedPolyAt',
    arrG(listIntTy, arrG(natG, arrG(natG, intTy))),
    lamG('poly', listIntTy, (poly) =>
      lamG('startPos', natG, (startPos) =>
        lamG('c', natG, (c) =>
          appG(
            listElim(
              intTy,
              '_smspa',
              () => arrG(natG, intTy),
              lamG('_pos', natG, () => intZero),
              ['h', '_t', 'ih'],
              (h, _t, ih) =>
                lamG('pos', natG, (pos) =>
                  ifBool(intTy, appG(natEqRef, pos, c), h, appG(ih, succ(pos))),
                ),
              poly,
            ),
            startPos,
          ),
        ),
      ),
    ),
  );
  const shiftedPolyAtRef = globalRef('SmithAlg._smShiftedPolyAt');

  defFn(
    'SmithAlg._smConvCoeffAt',
    arrG(listIntTy, arrG(listIntTy, arrG(natG, arrG(natG, intTy)))),
    lamG('a', listIntTy, (a) =>
      lamG('b', listIntTy, (b) =>
        lamG('k', natG, (k) =>
          lamG('remI', natG, (remI) =>
            natElim(
              '_smcca',
              () => intTy,
              intZero,
              ['i', 'ih'],
              (i, ih) =>
                appG(
                  intAddRef,
                  appG(
                    intMulRef,
                    appG(nthIntRef, i, a),
                    appG(shiftedPolyAtRef, b, i, k),
                  ),
                  ih,
                ),
              remI,
            ),
          ),
        ),
      ),
    ),
  );
  const convCoeffAtRef = globalRef('SmithAlg._smConvCoeffAt');

  defFn(
    'SmithAlg._smCheckBezoutPoly',
    arrG(
      listIntTy,
      arrG(
        listIntTy,
        arrG(
          listIntTy,
          arrG(listIntTy, arrG(intTy, arrG(natG, arrG(natG, arrG(natG, boolG))))),
        ),
      ),
    ),
    lamG('u', listIntTy, (u) =>
      lamG('f', listIntTy, (f) =>
        lamG('v', listIntTy, (v) =>
          lamG('g', listIntTy, (g) =>
            lamG('resClaim', intTy, (resClaim) =>
              lamG('lenU', natG, (lenU) =>
                lamG('lenV', natG, (lenV) =>
                  lamG('remK', natG, (remK) =>
                    natElim(
                      '_smcbp',
                      () => boolG,
                      boolTrue,
                      ['k', 'ih'],
                      (k, ih) => {
                        const lhs = appG(
                          intAddRef,
                          appG(convCoeffAtRef, u, f, k, lenU),
                          appG(convCoeffAtRef, v, g, k, lenV),
                        );
                        const rhs = ifBool(intTy, appG(natEqRef, k, zero), resClaim, intZero);
                        return bAnd(appG(intEqExactRef, lhs, rhs), ih);
                      },
                      remK,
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
  const checkBezoutPolyRef = globalRef('SmithAlg._smCheckBezoutPoly');

  defFn(
    'SmithAlg._smBuildShiftedRow',
    arrG(listIntTy, arrG(natG, arrG(natG, arrG(natG, arrG(listIntTy, listIntTy))))),
    lamG('poly', listIntTy, (poly) =>
      lamG('shift', natG, (shift) =>
        lamG('remC', natG, (remC) =>
          natElim(
            '_smbsr',
            () => arrG(natG, arrG(listIntTy, listIntTy)),
            lamG('_c', natG, () => lamG('rest', listIntTy, (rest) => rest)),
            ['_k', 'rec'],
            (_k, rec) =>
              lamG('c', natG, (c) =>
                lamG('rest', listIntTy, (rest) =>
                  cons(
                    intTy,
                    appG(shiftedPolyAtRef, poly, shift, c),
                    appG(rec, succ(c), rest),
                  ),
                ),
              ),
            remC,
          ),
        ),
      ),
    ),
  );
  const buildShiftedRowRef = globalRef('SmithAlg._smBuildShiftedRow');

  defFn(
    'SmithAlg._smBuildShiftedBlock',
    arrG(listIntTy, arrG(natG, arrG(natG, arrG(natG, arrG(listIntTy, listIntTy))))),
    lamG('poly', listIntTy, (poly) =>
      lamG('rowWidth', natG, (rowWidth) =>
        lamG('remRows', natG, (remRows) =>
          natElim(
            '_smbsb',
            () => arrG(natG, arrG(listIntTy, listIntTy)),
            lamG('_sh', natG, () => lamG('rest', listIntTy, (rest) => rest)),
            ['_k', 'rec'],
            (_k, rec) =>
              lamG('sh', natG, (sh) =>
                lamG('rest', listIntTy, (rest) =>
                  appG(
                    buildShiftedRowRef,
                    poly,
                    sh,
                    rowWidth,
                    zero,
                    appG(rec, succ(sh), rest),
                  ),
                ),
              ),
            remRows,
          ),
        ),
      ),
    ),
  );
  const buildShiftedBlockRef = globalRef('SmithAlg._smBuildShiftedBlock');

  const resDataTy = mkResultantWitnessDataTupleType();
  defFn('SmithAlg._smResultantWitnessDataTy', grpd0, resDataTy);
  const resDataTyRef = globalRef('SmithAlg._smResultantWitnessDataTy');

  defFn(
    'SmithAlg._smVerifyResultantLtePacked',
    arrG(
      listIntTy,
      arrG(listIntTy, arrG(listNatTy, arrG(listIntTy, arrG(resDataTyRef, boolG)))),
    ),
    lamG('fCoeffs', listIntTy, (fCoeffs) =>
      lamG('gCoeffs', listIntTy, (gCoeffs) =>
        lamG('lteSpec', listNatTy, (lteSpec) =>
          lamG('summary', listIntTy, (summary) =>
            lamG('w', resDataTyRef, (w) => {
              const uCoeffs = fstG(w);
              const q1 = sndG(w);
              const vCoeffs = fstG(q1);
              const q2 = sndG(q1);
              const sU = fstG(q2);
              const q3 = sndG(q2);
              const sUInv = fstG(q3);
              const q4 = sndG(q3);
              const sV = fstG(q4);
              const q5 = sndG(q4);
              const sVInv = fstG(q5);
              const q6 = sndG(q5);
              const sDiag = fstG(q6);
              const lteUnits = sndG(q6);

              const lenF = appG(lenIntRef, fCoeffs);
              const lenG = appG(lenIntRef, gCoeffs);
              const d = appG(natPredRef, lenF);
              const e = appG(natPredRef, lenG);
              const m = appG(natAddRef, d, e);
              const mSq = appG(natMulRef, m, m);
              const onesM = appG(onesListRef, m);

              const leadF = appG(nthIntRef, d, fCoeffs);
              const leadG = appG(nthIntRef, e, gCoeffs);

              const p = appG(nthNatRef, zero, lteSpec);
              const uBase = appG(nthNatRef, n1Lit, lteSpec);
              const expI = appG(nthNatRef, n2Lit, lteSpec);

              const resClaim = appG(nthIntRef, zero, summary);
              const valResClaim = appG(nthIntRef, n1Lit, summary);
              const valLteClaim = appG(nthIntRef, n2Lit, summary);
              const absRes = appG(intAbsRef, resClaim);
              const valResNat = appG(intAbsRef, valResClaim);
              const valLteNat = appG(intAbsRef, valLteClaim);

              const resUnit = appG(nthNatRef, zero, lteUnits);
              const uMinus1Unit = appG(nthNatRef, n1Lit, lteUnits);
              const expValE = appG(nthNatRef, n2Lit, lteUnits);
              const expUnit = appG(nthNatRef, n3Lit, lteUnits);
              const powMinus1Unit = appG(nthNatRef, n4Lit, lteUnits);

              const sylvBottom = appG(buildShiftedBlockRef, gCoeffs, m, d, zero, nil(intTy));
              const sylvFlat = appG(buildShiftedBlockRef, fCoeffs, m, e, zero, sylvBottom);
              const uaFlat = appG(matMulRowsRef, m, sU, sylvFlat, m, zero);

              return bAndAll([
                appG(natLtRef, n1Lit, lenF),
                appG(natLtRef, n1Lit, lenG),
                ifBool(boolG, appG(intEqExactRef, leadF, intZero), boolFalse, boolTrue),
                ifBool(boolG, appG(intEqExactRef, leadG, intZero), boolFalse, boolTrue),
                appG(natEqRef, appG(lenNatRef, lteSpec), n3Lit),
                appG(natEqRef, appG(lenIntRef, summary), n3Lit),
                appG(natEqRef, appG(lenIntRef, uCoeffs), e),
                appG(natEqRef, appG(lenIntRef, vCoeffs), d),
                appG(natEqRef, appG(lenIntRef, sU), mSq),
                appG(natEqRef, appG(lenIntRef, sUInv), mSq),
                appG(natEqRef, appG(lenIntRef, sV), mSq),
                appG(natEqRef, appG(lenIntRef, sVInv), mSq),
                appG(natEqRef, appG(lenNatRef, sDiag), m),
                appG(natEqRef, appG(lenNatRef, lteUnits), n5Lit),
                appG(natLtRef, zero, absRes),
                appG(checkBezoutPolyRef, uCoeffs, fCoeffs, vCoeffs, gCoeffs, resClaim, e, d, m),
                appG(checkProdIsDiagNatRef, m, sU, sUInv, onesM, m),
                appG(checkProdIsDiagNatRef, m, sV, sVInv, onesM, m),
                appG(checkProdIsDiagNatRef, m, uaFlat, sV, sDiag, m),
                appG(natEqRef, absRes, appG(prodListNatRef, sDiag)),
                appG(isPrimeNatRef, p),
                appG(natLtRef, n2Lit, p),
                appG(natLtRef, n1Lit, uBase),
                appG(natLtRef, zero, expI),
                appG(intIsNonnegRef, valResClaim),
                appG(intIsNonnegRef, valLteClaim),
                appG(
                  natEqRef,
                  absRes,
                  appG(natMulRef, appG(natPowRef, p, valResNat), resUnit),
                ),
                appG(natLtRef, zero, appG(natModRef, resUnit, p)),
                appG(natEqRef, uBase, succ(appG(natMulRef, p, uMinus1Unit))),
                appG(natLtRef, zero, appG(natModRef, uMinus1Unit, p)),
                appG(
                  natEqRef,
                  expI,
                  appG(natMulRef, appG(natPowRef, p, expValE), expUnit),
                ),
                appG(natLtRef, zero, appG(natModRef, expUnit, p)),
                appG(natEqRef, valLteNat, succ(expValE)),
                appG(
                  natEqRef,
                  appG(natPowRef, uBase, expI),
                  succ(appG(natMulRef, appG(natPowRef, p, valLteNat), powMinus1Unit)),
                ),
                appG(natLtRef, zero, appG(natModRef, powMinus1Unit, p)),
              ]);
            }),
          ),
        ),
      ),
    ),
  );
  const verifyResultantRef = globalRef('SmithAlg._smVerifyResultantLtePacked');

  defFn(
    'SmithAlg.ResultantLteCert',
    piG('fCoeffs', listIntTy, () =>
      piG('gCoeffs', listIntTy, () =>
        piG('lteSpec', listNatTy, () => piG('summary', listIntTy, () => grpd0)),
      ),
    ),
    lamG('fCoeffs', listIntTy, (fCoeffs) =>
      lamG('gCoeffs', listIntTy, (gCoeffs) =>
        lamG('lteSpec', listNatTy, (lteSpec) =>
          lamG('summary', listIntTy, (summary) =>
            sigmaG('w', resDataTyRef, (w) =>
              eqG(
                boolG,
                appG(verifyResultantRef, fCoeffs, gCoeffs, lteSpec, summary, w),
                boolTrue,
              ),
            ),
          ),
        ),
      ),
    ),
  );

  // ==========================================================================
  // Part 3 (Phase N4): `SmithAlg.GaussGrowthCert` (`by cas_gauss`)
  // ==========================================================================

  defFn(
    'SmithAlg._smSumListInt',
    arrG(listIntTy, intTy),
    lamG('xs', listIntTy, (xs) =>
      listElim(
        intTy,
        '_smsli',
        () => intTy,
        intZero,
        ['h', '_t', 'ih'],
        (h, _t, ih) => appG(intAddRef, h, ih),
        xs,
      ),
    ),
  );
  const sumListIntRef = globalRef('SmithAlg._smSumListInt');

  defFn(
    'SmithAlg._smHasNonzeroInt',
    arrG(listIntTy, boolG),
    lamG('xs', listIntTy, (xs) =>
      listElim(
        intTy,
        '_smhnzi',
        () => boolG,
        boolFalse,
        ['h', '_t', 'ih'],
        (h, _t, ih) => ifBool(boolG, appG(intEqExactRef, h, intZero), ih, boolTrue),
        xs,
      ),
    ),
  );
  const hasNonzeroIntRef = globalRef('SmithAlg._smHasNonzeroInt');

  defFn(
    'SmithAlg._smCheckInvTable',
    arrG(natG, arrG(listNatTy, arrG(natG, boolG))),
    lamG('p', natG, (p) =>
      lamG('invTab', listNatTy, (invTab) =>
        lamG('remJ', natG, (remJ) =>
          natElim(
            '_smcit',
            () => boolG,
            boolTrue,
            ['j', 'ih'],
            (j, ih) => {
              const b = succ(j);
              const bInv = appG(nthNatRef, j, invTab);
              return bAnd(
                bAnd(
                  bAnd(appG(natLtRef, zero, bInv), appG(natLtRef, bInv, p)),
                  appG(natEqRef, appG(fpMulRef, p, b, bInv), n1Lit),
                ),
                ih,
              );
            },
            remJ,
          ),
        ),
      ),
    ),
  );
  const checkInvTableRef = globalRef('SmithAlg._smCheckInvTable');

  // Inner sum over `0 <= jd < remD` (`d = jd + 1`) for fixed `b = jb + 1`, `x`, `m`
  defFn(
    'SmithAlg._smGaussInnerD',
    arrG(
      natG,
      arrG(
        natG,
        arrG(
          listIntTy,
          arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(natG, intTy))))),
        ),
      ),
    ),
    lamG('p', natG, (p) =>
      lamG('psi', natG, (psi) =>
        lamG('vec', listIntTy, (vec) =>
          lamG('b', natG, (b) =>
            lamG('bInv', natG, (bInv) =>
              lamG('x', natG, (x) =>
                lamG('m', natG, (m) =>
                  lamG('remD', natG, (remD) =>
                    natElim(
                      '_smgid',
                      () => intTy,
                      intZero,
                      ['jd', 'ih'],
                      (jd, ih) => {
                        const d = succ(jd);
                        const deg = appG(fpMulRef, p, psi, appG(fpSubRef, p, b, d));
                        const y = appG(fpMulRef, p, bInv, appG(fpMulRef, p, d, x));
                        const vVal = appG(nthIntRef, appG(natPredRef, y), vec);
                        return ifBool(
                          intTy,
                          appG(natEqRef, deg, m),
                          appG(intAddRef, vVal, ih),
                          ih,
                        );
                      },
                      remD,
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
  const gaussInnerDRef = globalRef('SmithAlg._smGaussInnerD');

  // Outer sum over `0 <= jb < remB` (`b = jb + 1`), returning `[X^m]((G_psi(G_psi^* v))(x))`
  defFn(
    'SmithAlg._smGaussCompCoeff',
    arrG(
      natG,
      arrG(
        natG,
        arrG(listIntTy, arrG(listNatTy, arrG(natG, arrG(natG, arrG(natG, intTy))))),
      ),
    ),
    lamG('p', natG, (p) =>
      lamG('psi', natG, (psi) =>
        lamG('vec', listIntTy, (vec) =>
          lamG('invTab', listNatTy, (invTab) =>
            lamG('x', natG, (x) =>
              lamG('m', natG, (m) =>
                lamG('remB', natG, (remB) =>
                  natElim(
                    '_smgcc',
                    () => intTy,
                    intZero,
                    ['jb', 'ih'],
                    (jb, ih) => {
                      const b = succ(jb);
                      const bInv = appG(nthNatRef, jb, invTab);
                      return appG(
                        intAddRef,
                        appG(gaussInnerDRef, p, psi, vec, b, bInv, x, m, appG(natPredRef, p)),
                        ih,
                      );
                    },
                    remB,
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const gaussCompCoeffRef = globalRef('SmithAlg._smGaussCompCoeff');

  defFn(
    'SmithAlg._smCheckGaussNonconstM',
    arrG(
      natG,
      arrG(
        natG,
        arrG(listIntTy, arrG(listNatTy, arrG(natG, arrG(intTy, arrG(natG, boolG))))),
      ),
    ),
    lamG('p', natG, (p) =>
      lamG('psi', natG, (psi) =>
        lamG('vec', listIntTy, (vec) =>
          lamG('invTab', listNatTy, (invTab) =>
            lamG('x', natG, (x) =>
              lamG('c1', intTy, (c1) =>
                lamG('remM', natG, (remM) =>
                  natElim(
                    '_smcgncm',
                    () => boolG,
                    boolTrue,
                    ['m', 'ih'],
                    (m, ih) =>
                      ifBool(
                        boolG,
                        appG(natEqRef, m, zero),
                        ih,
                        bAnd(
                          appG(
                            intEqExactRef,
                            appG(
                              gaussCompCoeffRef,
                              p,
                              psi,
                              vec,
                              invTab,
                              x,
                              m,
                              appG(natPredRef, p),
                            ),
                            c1,
                          ),
                          ih,
                        ),
                      ),
                    remM,
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkGaussNonconstMRef = globalRef('SmithAlg._smCheckGaussNonconstM');

  defFn(
    'SmithAlg._smCheckGaussAllX',
    arrG(natG, arrG(natG, arrG(listIntTy, arrG(listNatTy, arrG(natG, boolG))))),
    lamG('p', natG, (p) =>
      lamG('psi', natG, (psi) =>
        lamG('vec', listIntTy, (vec) =>
          lamG('invTab', listNatTy, (invTab) =>
            lamG('remX', natG, (remX) =>
              natElim(
                '_smcgalx',
                () => boolG,
                boolTrue,
                ['jx', 'ih'],
                (jx, ih) => {
                  const x = succ(jx);
                  const pm1 = appG(natPredRef, p);
                  const c0 = appG(gaussCompCoeffRef, p, psi, vec, invTab, x, zero, pm1);
                  const c1 = appG(gaussCompCoeffRef, p, psi, vec, invTab, x, n1Lit, pm1);
                  const vx = appG(nthIntRef, jx, vec);
                  return bAnd(
                    bAnd(
                      appG(
                        intEqExactRef,
                        appG(intSubRef, c0, c1),
                        appG(intMulRef, inl(natG, natG, p), vx),
                      ),
                      appG(checkGaussNonconstMRef, p, psi, vec, invTab, x, c1, p),
                    ),
                    ih,
                  );
                },
                remX,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkGaussAllXRef = globalRef('SmithAlg._smCheckGaussAllX');

  const gaussDataTy = mkGaussWitnessDataTupleType();
  defFn('SmithAlg._smGaussWitnessDataTy', grpd0, gaussDataTy);
  const gaussDataTyRef = globalRef('SmithAlg._smGaussWitnessDataTy');

  defFn(
    'SmithAlg._smVerifyGaussGrowthPacked',
    arrG(
      listNatTy,
      arrG(
        listIntTy,
        arrG(listIntTy, arrG(listNatTy, arrG(listIntTy, arrG(gaussDataTyRef, boolG)))),
      ),
    ),
    lamG('gaussSpec', listNatTy, (gaussSpec) =>
      lamG('vec', listIntTy, (vec) =>
        lamG('thick', listIntTy, (thick) =>
          lamG('winSpec', listNatTy, (winSpec) =>
            lamG('summary', listIntTy, (summary) =>
              lamG('w', gaussDataTyRef, (w) => {
                const invTab = fstG(w);
                const kLowerSlack = fstG(sndG(w));
                const kUpperSlack = sndG(sndG(w));

                const p = appG(nthNatRef, zero, gaussSpec);
                const psi = appG(nthNatRef, n1Lit, gaussSpec);
                const pm1 = appG(natPredRef, p);

                const s00 = appG(nthIntRef, zero, thick);
                const s10 = appG(nthIntRef, n1Lit, thick);
                const s01 = appG(nthIntRef, n2Lit, thick);
                const s11 = appG(nthIntRef, n3Lit, thick);
                const g0 = appG(intAddRef, appG(intAddRef, s00, s10), appG(intAddRef, s01, s11));
                const gPsi = appG(intSubRef, appG(intAddRef, s00, s10), appG(intAddRef, s01, s11));
                const gChi = appG(intAddRef, appG(intSubRef, s00, s10), appG(intSubRef, s01, s11));
                const gChiPsi = appG(
                  intSubRef,
                  appG(intSubRef, s00, s10),
                  appG(intSubRef, s01, s11),
                );
                const translateCombo = appG(
                  intSubRef,
                  appG(intAddRef, g0, gPsi),
                  appG(intAddRef, gChi, gChiPsi),
                );
                const fourS10 = appG(intMulRef, inl(natG, natG, n4Lit), s10);

                const xScale = appG(nthNatRef, zero, winSpec);
                const mMult = appG(nthNatRef, n1Lit, winSpec);
                const kWin = appG(nthNatRef, n2Lit, winSpec);
                const xm = appG(natMulRef, xScale, mMult);
                const twoXm = appG(natMulRef, n2Lit, xm);

                const pTimesV0 = appG(intMulRef, inl(natG, natG, p), appG(nthIntRef, zero, vec));

                return bAndAll([
                  appG(natEqRef, appG(lenNatRef, gaussSpec), n2Lit),
                  appG(natEqRef, appG(lenIntRef, vec), pm1),
                  appG(natEqRef, appG(lenIntRef, thick), n4Lit),
                  appG(natEqRef, appG(lenNatRef, winSpec), n3Lit),
                  appG(natEqRef, appG(lenIntRef, summary), n3Lit),
                  appG(natEqRef, appG(lenNatRef, invTab), pm1),
                  appG(isPrimeNatRef, p),
                  appG(natLtRef, n2Lit, p),
                  appG(natLtRef, zero, psi),
                  appG(natLtRef, psi, p),
                  appG(hasNonzeroIntRef, vec),
                  appG(intEqExactRef, appG(sumListIntRef, vec), intZero),
                  appG(checkInvTableRef, p, invTab, pm1),
                  appG(checkGaussAllXRef, p, psi, vec, invTab, pm1),
                  appG(intEqExactRef, translateCombo, fourS10),
                  appG(natLtRef, zero, xScale),
                  appG(natLtRef, zero, mMult),
                  appG(natEqRef, kWin, appG(natAddRef, xm, kLowerSlack)),
                  appG(natEqRef, succ(appG(natAddRef, kWin, kUpperSlack)), twoXm),
                  appG(intEqExactRef, pTimesV0, appG(nthIntRef, zero, summary)),
                  appG(intEqExactRef, translateCombo, appG(nthIntRef, n1Lit, summary)),
                  appG(intEqExactRef, inl(natG, natG, xm), appG(nthIntRef, n2Lit, summary)),
                ]);
              }),
            ),
          ),
        ),
      ),
    ),
  );
  const verifyGaussRef = globalRef('SmithAlg._smVerifyGaussGrowthPacked');

  defFn(
    'SmithAlg.GaussGrowthCert',
    piG('gaussSpec', listNatTy, () =>
      piG('vec', listIntTy, () =>
        piG('thick', listIntTy, () =>
          piG('winSpec', listNatTy, () => piG('summary', listIntTy, () => grpd0)),
        ),
      ),
    ),
    lamG('gaussSpec', listNatTy, (gaussSpec) =>
      lamG('vec', listIntTy, (vec) =>
        lamG('thick', listIntTy, (thick) =>
          lamG('winSpec', listNatTy, (winSpec) =>
            lamG('summary', listIntTy, (summary) =>
              sigmaG('w', gaussDataTyRef, (w) =>
                eqG(
                  boolG,
                  appG(verifyGaussRef, gaussSpec, vec, thick, winSpec, summary, w),
                  boolTrue,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

let _cachedSmithResultantGaussGlobals: GlobalEnv | null = null;

export function getSmithResultantGaussKernelGlobalEnv(): GlobalEnv {
  if (_cachedSmithResultantGaussGlobals !== null) return _cachedSmithResultantGaussGlobals;
  let g = getThetaStepanovKernelGlobalEnv();
  installSmithResultantGaussDefsWithCallback((fullName, ty, body) => {
    if (!g.has(fullName)) {
      g = declareDef(g, fullName, ty, body);
    }
  });
  _cachedSmithResultantGaussGlobals = g;
  return g;
}

export function installSmithResultantGaussBridge(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('ThetaAlg.ThetaSeesawCert')) {
    installThetaStepanovBridge(env);
  }

  const defCore = (fullName: string, ty: Term, body: Term): void => {
    if (env.tryGetDeclExact(fullName)) return;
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
    if (env.tryGetDeclExact(fullName)) return;
    const nextG = declareTheorem(env.globals, fullName, ty, proof);
    env.commitVerifiedDecl(nextG, {
      fullName,
      kind: 'theorem',
      binders: [],
      typeTerm: ty,
      valueTerm: proof,
    });
  };

  if (
    !env.tryGetDeclExact('SmithAlg.SmithDvrCert') ||
    !env.tryGetDeclExact('SmithAlg.ResultantLteCert') ||
    !env.tryGetDeclExact('SmithAlg.GaussGrowthCert')
  ) {
    installSmithResultantGaussDefsWithCallback(defCore);
  }

  if (!env.tryGetDeclExact('SmithAlg.smith_2x2_torsion_2_6_cert')) {
    for (const [name, spec] of [
      ['SmithAlg.smith_2x2_torsion_2_6_cert', buildSmith2x2Torsion2And6At2Spec()],
      ['SmithAlg.smith_2x2_diag_4_6_to_2_12_cert', buildSmith2x2Diag4And6To2And12At2Spec()],
      ['SmithAlg.smith_3x3_torsion_3_15_cert', buildSmith3x3Torsion3And15At3Spec()],
    ] as const) {
      const s = computeSmithDvrCertData(spec.n, spec.p, spec.matFlat);
      const w = buildSmithDvrCertWitnessTerm(s);
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  if (!env.tryGetDeclExact('SmithAlg.resultant_quad_lin_p5_cert')) {
    for (const [name, spec] of [
      ['SmithAlg.resultant_quad_lin_p3_cert', buildResultantQuadLinP3Spec()],
      ['SmithAlg.resultant_quad_lin_p5_cert', buildResultantQuadLinP5Spec()],
      ['SmithAlg.resultant_two_quads_p7_cert', buildResultantTwoQuadsP7Spec()],
    ] as const) {
      const s = computeResultantLteCertData(spec.fCoeffs, spec.gCoeffs, spec.lteSpec);
      const w = buildResultantLteCertWitnessTerm(s);
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  if (!env.tryGetDeclExact('SmithAlg.gauss_f5_psi2_cert')) {
    for (const [name, spec] of [
      ['SmithAlg.gauss_f3_psi1_cert', buildGaussF3Psi1Spec()],
      ['SmithAlg.gauss_f5_psi2_cert', buildGaussF5Psi2Spec()],
      ['SmithAlg.gauss_f7_psi3_cert', buildGaussF7Psi3Spec()],
    ] as const) {
      const s = computeGaussGrowthCertData(
        spec.gaussSpec,
        spec.zeroSumVec,
        spec.thick,
        spec.winSpec,
      );
      const w = buildGaussGrowthCertWitnessTerm(s);
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  installSmithResultantGaussTacticsOnly(env);
  return env;
}

export function certifySmithDvrInKernel(
  n: number,
  p: number,
  matFlat: readonly (number | bigint)[],
  theoremName = '__cas_smith_cert',
  overrides?: ForgedSmithDvrOverrides,
): {
  readonly solved: SmithDvrCertResult;
  readonly checkedEnv: GlobalEnv;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeSmithDvrCertData(n, p, matFlat);
  const { certTypeTerm, certProofTerm } = buildSmithDvrCertWitnessTerm(solved, overrides);
  const checkedEnv = declareTheorem(
    getSmithResultantGaussKernelGlobalEnv(),
    theoremName,
    certTypeTerm,
    certProofTerm,
  );
  return { solved, checkedEnv, certTypeTerm, certProofTerm };
}

export function certifyResultantLteInKernel(
  fCoeffs: readonly (number | bigint)[],
  gCoeffs: readonly (number | bigint)[],
  lteSpec: readonly number[],
  theoremName = '__cas_resultant_cert',
  overrides?: ForgedResultantLteOverrides,
): {
  readonly solved: ResultantLteCertResult;
  readonly checkedEnv: GlobalEnv;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeResultantLteCertData(fCoeffs, gCoeffs, lteSpec);
  const { certTypeTerm, certProofTerm } = buildResultantLteCertWitnessTerm(solved, overrides);
  const checkedEnv = declareTheorem(
    getSmithResultantGaussKernelGlobalEnv(),
    theoremName,
    certTypeTerm,
    certProofTerm,
  );
  return { solved, checkedEnv, certTypeTerm, certProofTerm };
}

export function certifyGaussGrowthInKernel(
  gaussSpec: readonly number[],
  zeroSumVec: readonly (number | bigint)[],
  thickComponents: readonly (number | bigint)[],
  winSpec: readonly number[],
  theoremName = '__cas_gauss_cert',
  overrides?: ForgedGaussGrowthOverrides,
): {
  readonly solved: GaussGrowthCertResult;
  readonly checkedEnv: GlobalEnv;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeGaussGrowthCertData(gaussSpec, zeroSumVec, thickComponents, winSpec);
  const { certTypeTerm, certProofTerm } = buildGaussGrowthCertWitnessTerm(solved, overrides);
  const checkedEnv = declareTheorem(
    getSmithResultantGaussKernelGlobalEnv(),
    theoremName,
    certTypeTerm,
    certProofTerm,
  );
  return { solved, checkedEnv, certTypeTerm, certProofTerm };
}
