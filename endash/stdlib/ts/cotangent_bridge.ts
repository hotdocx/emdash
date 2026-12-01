/**
 * Phase D5 Standard Library Bridge (`Cotangent` / `${ns}.{CotangentCert,DerivationCert}` in `Cat.SpectralSeq`):
 *
 * Installs the `0`-axiom LCF trusted-kernel definitions for polynomial evaluation, formal partial
 * differentiation, Conormal-to-Kähler Jacobian differentials `cotangentDiff`, `CotangentCert`,
 * and `DerivationCert` across `F2Field`, `IntRing`, and `RatRing`, pre-certifies canonical
 * étale (`R[e]/(e^2 - e)`), smooth Laurent (`R[x,y]/(xy - 1)`), and singular (`R[x]/(x^2)`)
 * cotangent homology theorems (including `Ω^1_{Z[x]/(x^2)/Z} ≅ Z ⊕ Z/2Z` matching Wave 8 HKR!),
 * and exposes `certifyCotangentInKernel` / `certifyDerivationInKernel` (`NC-16b` Part 3).
 *
 * Kept in `src/stdlib/` so `dist/endash-browser.js` stays `< 190 KiB` gzipped while hydrating
 * via `VerifiedStdlibBundleCache` (`dist/endash-stdlib-pack.js`).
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
  prodG,
  sigmaG,
  succ,
  zero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { FiniteAlgebra, LeftFiniteModule } from '../../prebuilt/types/cas/bar_hochschild';
import {
  CotangentHomologyResult,
  CotangentPresentation,
  buildCotangentCertWitnessTerm,
  buildDerivationCertWitnessTerm,
  buildDualNumbersCotangentPresentation,
  buildEtaleIdempotentCotangentPresentation,
  buildSmoothLaurentPointCotangentPresentation,
  computeCotangentHomology,
  installCotangentTacticsOnly,
  verifyDerivationOperator,
} from '../../prebuilt/types/cas/cotangent_deformation';
import { DenseMatrix, mkMatrix } from '../../prebuilt/types/cas/matrix';
import {
  F2FieldDomain,
  F2FieldReifySpec,
  IntReifySpec,
  RatFieldReifySpec,
  ReifyRingSpec,
} from '../../prebuilt/types/cas/reify_proofs';
import { IntRing, RatField } from '../../prebuilt/types/cas/rings';
import {
  getBarHochschildKernelGlobalEnvFor,
  installBarHochschildBridge,
} from './bar_hochschild_bridge';
import { natAddFn, natMulFn, natSubTruncFn } from './presented_modules_bridge';

export function installCotangentDefsWithCallback<T>(
  ns: string,
  spec: ReifyRingSpec<T>,
  defFn: (shortName: string, ty: Term, body: Term) => void,
): void {
  const carrierRef = globalRef(`${ns}.Carrier`);
  const matR = globalRef(`${ns}.Mat`);
  const listMatTy = listG(matR);
  const rowTy = listG(carrierRef);
  const expTy = listG(natG);
  const polyExpTy = listG(expTy);
  const relExpsTy = listG(polyExpTy);
  const grpd0: Term = { tag: 'grpd-u', level: 0 };

  const matAddRef = globalRef(`${ns}.matAdd`);
  const matMulRef = globalRef(`${ns}.matMul`);
  const matIdRef = globalRef(`${ns}.matId`);
  const matZeroRef = globalRef(`${ns}.matZero`);
  const natRangeRef = globalRef(`${ns}._natRange`);
  const nthRef = globalRef(`${ns}._nth`);
  const nthRowRef = globalRef(`${ns}._bhNthRow`);
  const nthMatRef = globalRef(`${ns}._bhNthMat`);
  const scaleRowRef = globalRef(`${ns}._bhScaleRow`);
  const appendRowRef = globalRef(`${ns}._bhAppendRow`);
  const appendMatRowsRef = globalRef(`${ns}._bhAppendMatRows`);
  const rightMatsOfRef = globalRef(`${ns}._bhRightMatsOf`);
  const algLawsRef = globalRef(`${ns}.AlgAssocUnital`);
  const diagPrefixValidRef = globalRef(`${ns}._bhDiagPrefixValid`);
  const isDiagMatRef = globalRef(`${ns}._bhIsDiagonalMat`);
  const cohCertRef = globalRef(`${ns}.CohomologyCert`);

  // 1. Scalar and natural-number matrix scaling
  defFn(
    '_cotScaleMat',
    arrG(carrierRef, arrG(matR, matR)),
    lamG('c', carrierRef, (c) =>
      lamG('M', matR, (M) =>
        listElim(
          rowTy,
          '_csm',
          () => matR,
          nil(rowTy),
          ['r', '_tr', 'ih'],
          (r, _tr, ih) => cons(rowTy, appG(scaleRowRef, c, r), ih),
          M,
        ),
      ),
    ),
  );
  const scaleMatRef = globalRef(`${ns}._cotScaleMat`);

  defFn(
    '_cotNatScaleMat',
    arrG(natG, arrG(natG, arrG(matR, matR))),
    lamG('d', natG, (d) =>
      lamG('k', natG, (k) =>
        lamG('M', matR, (M) =>
          natElim('_cns', () => matR, appG(matZeroRef, d, d), ['_q', 'ih'], (_q, ih) => appG(matAddRef, M, ih), k),
        ),
      ),
    ),
  );
  const natScaleMatRef = globalRef(`${ns}._cotNatScaleMat`);

  // 2. Linear combination `∑_i v_i L_i` & square matrix power `M^e`
  defFn(
    '_cotLinCombMat',
    arrG(natG, arrG(listMatTy, arrG(rowTy, matR))),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('vecRow', rowTy, (vecRow) =>
          listElim(
            natG,
            '_clc',
            () => matR,
            appG(matZeroRef, d, d),
            ['i', '_ti', 'ih'],
            (i, _ti, ih) =>
              appG(
                matAddRef,
                appG(scaleMatRef, appG(nthRef, i, vecRow), appG(nthMatRef, d, d, i, leftMats)),
                ih,
              ),
            appG(natRangeRef, d),
          ),
        ),
      ),
    ),
  );
  const linCombMatRef = globalRef(`${ns}._cotLinCombMat`);

  defFn(
    '_cotMatPow',
    arrG(natG, arrG(matR, arrG(natG, matR))),
    lamG('d', natG, (d) =>
      lamG('M', matR, (M) =>
        lamG('e', natG, (e) =>
          natElim('_cmp', () => matR, appG(matIdRef, d), ['_q', 'ih'], (_q, ih) => appG(matMulRef, d, M, ih), e),
        ),
      ),
    ),
  );
  const matPowRef = globalRef(`${ns}._cotMatPow`);

  // 3. Exponent list indexing & decrement-at-variable helper
  defFn(
    '_cotNthNat',
    arrG(natG, arrG(expTy, natG)),
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          '_cnn',
          () => arrG(expTy, natG),
          lamG('xs', expTy, (xs) => listElim(natG, '_cnn0', () => natG, zero, ['h', '_t', '_'], (h) => h, xs)),
          ['_p', 'rec'],
          (_p, rec) =>
            lamG('xs', expTy, (xs) =>
              listElim(natG, '_cnns', () => natG, zero, ['_h', 't', '_'], (_h, t) => appG(rec, t), xs),
            ),
          idx,
        ),
      ),
    ),
  );
  const nthNatRef = globalRef(`${ns}._cotNthNat`);

  defFn(
    '_cotSetNthNat',
    arrG(natG, arrG(natG, arrG(expTy, expTy))),
    lamG('idx', natG, (idx) =>
      lamG('val', natG, (val) =>
        appG(
          natElim(
            '_csn',
            () => arrG(expTy, expTy),
            lamG('xs', expTy, (xs) =>
              listElim(natG, '_csn0', () => expTy, nil(natG), ['_h', 't', '_'], (_h, t) => cons(natG, val, t), xs),
            ),
            ['_p', 'rec'],
            (_p, rec) =>
              lamG('xs', expTy, (xs) =>
                listElim(
                  natG,
                  '_csns',
                  () => expTy,
                  nil(natG),
                  ['h', 't', '_'],
                  (h, t) => cons(natG, h, appG(rec, t)),
                  xs,
                ),
              ),
            idx,
          ),
        ),
      ),
    ),
  );
  const setNthNatRef = globalRef(`${ns}._cotSetNthNat`);

  defFn(
    '_cotNthExpList',
    arrG(natG, arrG(polyExpTy, expTy)),
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          '_cnel',
          () => arrG(polyExpTy, expTy),
          lamG('ps', polyExpTy, (ps) =>
            listElim(expTy, '_cnel0', () => expTy, nil(natG), ['h', '_t', '_'], (h) => h, ps),
          ),
          ['_p', 'rec'],
          (_p, rec) =>
            lamG('ps', polyExpTy, (ps) =>
              listElim(expTy, '_cnels', () => expTy, nil(natG), ['_h', 't', '_'], (_h, t) => appG(rec, t), ps),
            ),
          idx,
        ),
      ),
    ),
  );
  const nthExpListRef = globalRef(`${ns}._cotNthExpList`);

  defFn(
    '_cotNthRelExps',
    arrG(natG, arrG(relExpsTy, polyExpTy)),
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          '_cnre',
          () => arrG(relExpsTy, polyExpTy),
          lamG('rs', relExpsTy, (rs) =>
            listElim(polyExpTy, '_cnre0', () => polyExpTy, nil(expTy), ['h', '_t', '_'], (h) => h, rs),
          ),
          ['_p', 'rec'],
          (_p, rec) =>
            lamG('rs', relExpsTy, (rs) =>
              listElim(polyExpTy, '_cnres', () => polyExpTy, nil(expTy), ['_h', 't', '_'], (_h, t) => appG(rec, t), rs),
            ),
          idx,
        ),
      ),
    ),
  );
  const nthRelExpsRef = globalRef(`${ns}._cotNthRelExps`);

  defFn(
    '_cotLenPolyExps',
    arrG(polyExpTy, natG),
    lamG('ps', polyExpTy, (ps) =>
      listElim(expTy, '_clpe', () => natG, zero, ['_h', '_t', 'ih'], (_h, _t, ih) => succ(ih), ps),
    ),
  );
  const lenPolyExpsRef = globalRef(`${ns}._cotLenPolyExps`);

  // 4. Polynomial & formal partial derivative evaluation in `A`
  defFn(
    '_cotEvalMonomialMat',
    arrG(natG, arrG(listMatTy, arrG(natG, arrG(matR, arrG(carrierRef, arrG(expTy, matR)))))),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('nVars', natG, (nVars) =>
          lamG('genRows', matR, (genRows) =>
            lamG('coeff', carrierRef, (coeff) =>
              lamG('exps', expTy, (exps) => {
                const prod = listElim(
                  natG,
                  '_cem',
                  () => matR,
                  appG(matIdRef, d),
                  ['j', '_tj', 'ih'],
                  (j, _tj, ih) => {
                    const xjMat = appG(linCombMatRef, d, leftMats, appG(nthRowRef, j, genRows));
                    const powMat = appG(matPowRef, d, xjMat, appG(nthNatRef, j, exps));
                    return appG(matMulRef, d, powMat, ih);
                  },
                  appG(natRangeRef, nVars),
                );
                return appG(scaleMatRef, coeff, prod);
              }),
            ),
          ),
        ),
      ),
    ),
  );
  const evalMonoRef = globalRef(`${ns}._cotEvalMonomialMat`);

  defFn(
    '_cotEvalPolyMat',
    arrG(natG, arrG(listMatTy, arrG(natG, arrG(matR, arrG(polyExpTy, arrG(rowTy, matR)))))),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('nVars', natG, (nVars) =>
          lamG('genRows', matR, (genRows) =>
            lamG('expList', polyExpTy, (expList) =>
              lamG('coeffRow', rowTy, (coeffRow) =>
                listElim(
                  natG,
                  '_cep',
                  () => matR,
                  appG(matZeroRef, d, d),
                  ['t', '_tt', 'ih'],
                  (t, _tt, ih) =>
                    appG(
                      matAddRef,
                      appG(
                        evalMonoRef,
                        d,
                        leftMats,
                        nVars,
                        genRows,
                        appG(nthRef, t, coeffRow),
                        appG(nthExpListRef, t, expList),
                      ),
                      ih,
                    ),
                  appG(natRangeRef, appG(lenPolyExpsRef, expList)),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const evalPolyRef = globalRef(`${ns}._cotEvalPolyMat`);

  defFn(
    '_cotEvalPartialMat',
    arrG(natG, arrG(listMatTy, arrG(natG, arrG(matR, arrG(polyExpTy, arrG(rowTy, arrG(natG, matR))))))),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('nVars', natG, (nVars) =>
          lamG('genRows', matR, (genRows) =>
            lamG('expList', polyExpTy, (expList) =>
              lamG('coeffRow', rowTy, (coeffRow) =>
                lamG('varIdx', natG, (varIdx) =>
                  listElim(
                    natG,
                    '_cepd',
                    () => matR,
                    appG(matZeroRef, d, d),
                    ['t', '_tt', 'ih'],
                    (t, _tt, ih) => {
                      const expsT = appG(nthExpListRef, t, expList);
                      const ej = appG(nthNatRef, varIdx, expsT);
                      const termDeriv = natElim(
                        '_cedk',
                        () => matR,
                        appG(matZeroRef, d, d),
                        ['q', '_ihq'],
                        (q) =>
                          appG(
                            natScaleMatRef,
                            d,
                            succ(q),
                            appG(
                              evalMonoRef,
                              d,
                              leftMats,
                              nVars,
                              genRows,
                              appG(nthRef, t, coeffRow),
                              appG(setNthNatRef, varIdx, q, expsT),
                            ),
                          ),
                        ej,
                      );
                      return appG(matAddRef, termDeriv, ih);
                    },
                    appG(natRangeRef, appG(lenPolyExpsRef, expList)),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const evalPartialRef = globalRef(`${ns}._cotEvalPartialMat`);

  defFn(
    '_cotEvalAllRels',
    arrG(natG, arrG(listMatTy, arrG(natG, arrG(natG, arrG(matR, arrG(relExpsTy, arrG(matR, listMatTy))))))),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('nVars', natG, (nVars) =>
          lamG('mRels', natG, (mRels) =>
            lamG('genRows', matR, (genRows) =>
              lamG('relExps', relExpsTy, (relExps) =>
                lamG('relCoeffs', matR, (relCoeffs) =>
                  listElim(
                    natG,
                    '_cear',
                    () => listMatTy,
                    nil(matR),
                    ['k', '_tk', 'ih'],
                    (k, _tk, ih) =>
                      cons(
                        matR,
                        appG(
                          evalPolyRef,
                          d,
                          leftMats,
                          nVars,
                          genRows,
                          appG(nthRelExpsRef, k, relExps),
                          appG(nthRowRef, k, relCoeffs),
                        ),
                        ih,
                      ),
                    appG(natRangeRef, mRels),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const evalAllRelsRef = globalRef(`${ns}._cotEvalAllRels`);

  defFn(
    '_cotZeroMatList',
    arrG(natG, arrG(natG, listMatTy)),
    lamG('d', natG, (d) =>
      lamG('len', natG, (len) =>
        listElim(
          natG,
          '_czml',
          () => listMatTy,
          nil(matR),
          ['_k', '_tk', 'ih'],
          (_k, _tk, ih) => cons(matR, appG(matZeroRef, d, d), ih),
          appG(natRangeRef, len),
        ),
      ),
    ),
  );
  const zeroMatListRef = globalRef(`${ns}._cotZeroMatList`);

  // 5. Block-matrix assembly for `(nVars * d) x (mRels * d)` Jacobian differential `cotangentDiff`
  defFn(
    '_cotHConcatTwo',
    arrG(natG, arrG(matR, arrG(matR, matR))),
    lamG('rows', natG, (rows) =>
      lamG('A', matR, (A) =>
        lamG('B', matR, (B) =>
          listElim(
            natG,
            '_chct',
            () => matR,
            nil(rowTy),
            ['r', '_tr', 'ih'],
            (r, _tr, ih) =>
              cons(rowTy, appG(appendRowRef, appG(nthRowRef, r, A), appG(nthRowRef, r, B)), ih),
            appG(natRangeRef, rows),
          ),
        ),
      ),
    ),
  );
  const hConcatTwoRef = globalRef(`${ns}._cotHConcatTwo`);

  defFn(
    '_cotJacobianMat',
    arrG(natG, arrG(listMatTy, arrG(natG, arrG(natG, arrG(matR, arrG(relExpsTy, arrG(matR, matR))))))),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('nVars', natG, (nVars) =>
          lamG('mRels', natG, (mRels) =>
            lamG('genRows', matR, (genRows) =>
              lamG('relExps', relExpsTy, (relExps) =>
                lamG('relCoeffs', matR, (relCoeffs) =>
                  listElim(
                    natG,
                    '_cjmv',
                    () => matR,
                    nil(rowTy),
                    ['j', '_tj', 'ihJ'],
                    (j, _tj, ihJ) => {
                      const rowStrip = listElim(
                        natG,
                        '_cjmh',
                        () => matR,
                        appG(matZeroRef, d, zero),
                        ['k', '_tk', 'ihK'],
                        (k, _tk, ihK) => {
                          const blk = appG(
                            evalPartialRef,
                            d,
                            leftMats,
                            nVars,
                            genRows,
                            appG(nthRelExpsRef, k, relExps),
                            appG(nthRowRef, k, relCoeffs),
                            j,
                          );
                          return appG(hConcatTwoRef, d, blk, ihK);
                        },
                        appG(natRangeRef, mRels),
                      );
                      return appG(appendMatRowsRef, rowStrip, ihJ);
                    },
                    appG(natRangeRef, nVars),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const jacMatRef = globalRef(`${ns}._cotJacobianMat`);

  defFn(
    'cotangentDiff',
    piG('d', natG, () =>
      piG('leftMats', listMatTy, () =>
        piG('nVars', natG, () =>
          piG('mRels', natG, () =>
            piG('genRows', matR, () =>
              piG('relExps', relExpsTy, () =>
                piG('relCoeffs', matR, () => piG('deg', natG, () => matR)),
              ),
            ),
          ),
        ),
      ),
    ),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('nVars', natG, (nVars) =>
          lamG('mRels', natG, (mRels) =>
            lamG('genRows', matR, (genRows) =>
              lamG('relExps', relExpsTy, (relExps) =>
                lamG('relCoeffs', matR, (relCoeffs) =>
                  lamG('deg', natG, (deg) =>
                    natElim(
                      '_ctd0',
                      () => matR,
                      appG(matZeroRef, zero, appG(natMulFn, nVars, d)),
                      ['q', '_ih0'],
                      (q) =>
                        natElim(
                          '_ctd1',
                          () => matR,
                          appG(jacMatRef, d, leftMats, nVars, mRels, genRows, relExps, relCoeffs),
                          ['_r', '_ih1'],
                          () => appG(matZeroRef, appG(natMulFn, mRels, d), zero),
                          q,
                        ),
                      deg,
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
  const cotDiffRef = globalRef(`${ns}.cotangentDiff`);

  const matConcreteMatBarrier = (guardMat: Term, valMat: Term): Term =>
    natElim(
      '_ctmb',
      () => matR,
      valMat,
      ['_', '__'],
      () => nil(rowTy),
      listElim(rowTy, '_ctml', () => natG, zero, ['_', '__', '___'], () => zero, guardMat),
    );

  // 6. `CotangentCert`
  defFn(
    'CotangentCert',
    piG('d', natG, () =>
      piG('leftMats', listMatTy, () =>
        piG('nVars', natG, () =>
          piG('mRels', natG, () =>
            piG('genRows', matR, () =>
              piG('relExps', relExpsTy, () =>
                piG('relCoeffs', matR, () =>
                  piG('deg', natG, () =>
                    piG('zCols', natG, () =>
                      piG('dOutDiag', matR, () => piG('dHDiag', matR, () => grpd0)),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('nVars', natG, (nVars) =>
          lamG('mRels', natG, (mRels) =>
            lamG('genRows', matR, (genRows) =>
              lamG('relExps', relExpsTy, (relExps) =>
                lamG('relCoeffs', matR, (relCoeffs) =>
                  lamG('deg', natG, (deg) =>
                    lamG('zCols', natG, (zCols) =>
                      lamG('dOutDiag', matR, (dOutDiag) =>
                        lamG('dHDiag', matR, (dHDiag) => {
                          const nd = appG(natMulFn, nVars, d);
                          const md = appG(natMulFn, mRels, d);
                          const pRows = natElim('_ctp', () => natG, zero, ['_', '__'], () => nd, deg);
                          const mMid = natElim('_ctm', () => natG, nd, ['_', '__'], () => md, deg);
                          const kCols = natElim('_ctk', () => natG, md, ['_', '__'], () => zero, deg);
                          const rRank = appG(natSubTruncFn, mMid, zCols);
                          const dOut = appG(
                            cotDiffRef,
                            d,
                            leftMats,
                            nVars,
                            mRels,
                            genRows,
                            relExps,
                            relCoeffs,
                            deg,
                          );
                          const dIn = appG(
                            cotDiffRef,
                            d,
                            leftMats,
                            nVars,
                            mRels,
                            genRows,
                            relExps,
                            relCoeffs,
                            succ(deg),
                          );
                          return prodG(
                            appG(algLawsRef, d, leftMats),
                            prodG(
                              eqG(listMatTy, appG(rightMatsOfRef, d, leftMats), leftMats),
                              prodG(
                                eqG(
                                  listMatTy,
                                  appG(evalAllRelsRef, d, leftMats, nVars, mRels, genRows, relExps, relCoeffs),
                                  appG(zeroMatListRef, d, mRels),
                                ),
                                prodG(
                                  eqG(natG, appG(natAddFn, rRank, zCols), mMid),
                                  prodG(
                                    eqG(boolG, appG(diagPrefixValidRef, rRank, dOutDiag), boolTrue),
                                    prodG(
                                      eqG(boolG, appG(isDiagMatRef, zCols, kCols, dHDiag), boolTrue),
                                      sigmaG('ZLeft', matR, (ZLeft) =>
                                        sigmaG(
                                          'coh',
                                          appG(cohCertRef, pRows, mMid, kCols, zCols, dOut, dIn, dOutDiag, dHDiag),
                                          (coh) => {
                                            const Z = fstG(coh);
                                            return eqG(
                                              matR,
                                              appG(matMulRef, zCols, matConcreteMatBarrier(ZLeft, ZLeft), Z),
                                              appG(matIdRef, zCols),
                                            );
                                          },
                                        ),
                                      ),
                                    ),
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
      ),
    ),
  );

  // 7. `DerivationCert`: kernel-verified Leibniz derivation & module laws
  const appendMatList = (xs: Term, ys: Term): Term =>
    listElim(matR, '_caml', () => listMatTy, ys, ['h', '_t', 'ih'], (h, _t, ih) => cons(matR, h, ih), xs);

  defFn(
    '_cotGetCol',
    arrG(natG, arrG(matR, matR)),
    lamG('colIdx', natG, (colIdx) =>
      lamG('M', matR, (M) =>
        listElim(
          rowTy,
          '_cgc',
          () => matR,
          nil(rowTy),
          ['r', '_tr', 'ih'],
          (r, _tr, ih) => cons(rowTy, cons(carrierRef, appG(nthRef, colIdx, r), nil(carrierRef)), ih),
          M,
        ),
      ),
    ),
  );
  const getColRef = globalRef(`${ns}._cotGetCol`);

  defFn(
    '_cotModAssocLhs',
    arrG(natG, arrG(natG, arrG(listMatTy, listMatTy))),
    lamG('d', natG, (d) =>
      lamG('rM', natG, (rM) =>
        lamG('actMats', listMatTy, (actMats) => {
          const idxD = appG(natRangeRef, d);
          return listElim(
            natG,
            '_cmal1',
            () => listMatTy,
            nil(matR),
            ['a', '_ta', 'ihA'],
            (a, _ta, ihA) => {
              const Aa = appG(nthMatRef, rM, rM, a, actMats);
              const rowList = listElim(
                natG,
                '_cmal2',
                () => listMatTy,
                nil(matR),
                ['b', '_tb', 'ihB'],
                (b, _tb, ihB) =>
                  cons(matR, appG(matMulRef, rM, Aa, appG(nthMatRef, rM, rM, b, actMats)), ihB),
                idxD,
              );
              return appendMatList(rowList, ihA);
            },
            idxD,
          );
        }),
      ),
    ),
  );
  const modAssocLhsRef = globalRef(`${ns}._cotModAssocLhs`);

  defFn(
    '_cotModAssocRhs',
    arrG(natG, arrG(listMatTy, arrG(natG, arrG(listMatTy, listMatTy)))),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('rM', natG, (rM) =>
          lamG('actMats', listMatTy, (actMats) => {
            const idxD = appG(natRangeRef, d);
            return listElim(
              natG,
              '_cmar1',
              () => listMatTy,
              nil(matR),
              ['a', '_ta', 'ihA'],
              (a, _ta, ihA) => {
                const La = appG(nthMatRef, d, d, a, leftMats);
                const rowList = listElim(
                  natG,
                  '_cmar2',
                  () => listMatTy,
                  nil(matR),
                  ['b', '_tb', 'ihB'],
                  (b, _tb, ihB) => {
                    const sumC = listElim(
                      natG,
                      '_cmar3',
                      () => matR,
                      appG(matZeroRef, rM, rM),
                      ['c', '_tc', 'ihC'],
                      (c, _tc, ihC) => {
                        const coeff = appG(nthRef, b, appG(nthRowRef, c, La));
                        return appG(
                          matAddRef,
                          appG(scaleMatRef, coeff, appG(nthMatRef, rM, rM, c, actMats)),
                          ihC,
                        );
                      },
                      idxD,
                    );
                    return cons(matR, sumC, ihB);
                  },
                  idxD,
                );
                return appendMatList(rowList, ihA);
              },
              idxD,
            );
          }),
        ),
      ),
    ),
  );
  const modAssocRhsRef = globalRef(`${ns}._cotModAssocRhs`);

  defFn(
    '_cotLeibnizLhs',
    arrG(natG, arrG(listMatTy, arrG(matR, listMatTy))),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('derMat', matR, (derMat) =>
          listElim(
            natG,
            '_cllh',
            () => listMatTy,
            nil(matR),
            ['a', '_ta', 'ih'],
            (a, _ta, ih) => cons(matR, appG(matMulRef, d, derMat, appG(nthMatRef, d, d, a, leftMats)), ih),
            appG(natRangeRef, d),
          ),
        ),
      ),
    ),
  );
  const leibnizLhsRef = globalRef(`${ns}._cotLeibnizLhs`);

  defFn(
    '_cotLeibnizRhs',
    arrG(natG, arrG(natG, arrG(listMatTy, arrG(matR, listMatTy)))),
    lamG('d', natG, (d) =>
      lamG('rM', natG, (rM) =>
        lamG('actMats', listMatTy, (actMats) =>
          lamG('derMat', matR, (derMat) => {
            const idxD = appG(natRangeRef, d);
            return listElim(
              natG,
              '_clrh1',
              () => listMatTy,
              nil(matR),
              ['a', '_ta', 'ihA'],
              (a, _ta, ihA) => {
                const term1 = appG(matMulRef, d, appG(nthMatRef, rM, rM, a, actMats), derMat);
                const colA = appG(getColRef, a, derMat);
                const term2 = listElim(
                  natG,
                  '_clrh2',
                  () => matR,
                  appG(matZeroRef, rM, zero),
                  ['b', '_tb', 'ihB'],
                  (b, _tb, ihB) => {
                    const colOut = appG(matMulRef, succ(zero), appG(nthMatRef, rM, rM, b, actMats), colA);
                    return appG(hConcatTwoRef, rM, colOut, ihB);
                  },
                  idxD,
                );
                return cons(matR, appG(matAddRef, term1, term2), ihA);
              },
              idxD,
            );
          }),
        ),
      ),
    ),
  );
  const leibnizRhsRef = globalRef(`${ns}._cotLeibnizRhs`);

  defFn(
    'DerivationCert',
    piG('d', natG, () =>
      piG('leftMats', listMatTy, () =>
        piG('rM', natG, () => piG('actMats', listMatTy, () => piG('derMat', matR, () => grpd0))),
      ),
    ),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('rM', natG, (rM) =>
          lamG('actMats', listMatTy, (actMats) =>
            lamG('derMat', matR, (derMat) =>
              prodG(
                appG(algLawsRef, d, leftMats),
                prodG(
                  eqG(listMatTy, appG(rightMatsOfRef, d, leftMats), leftMats),
                  prodG(
                    eqG(matR, appG(globalRef(`${ns}._bhHeadMat`), rM, actMats), appG(matIdRef, rM)),
                    prodG(
                      eqG(
                        listMatTy,
                        appG(modAssocLhsRef, d, rM, actMats),
                        appG(modAssocRhsRef, d, leftMats, rM, actMats),
                      ),
                      prodG(
                        eqG(matR, appG(getColRef, zero, derMat), appG(matZeroRef, rM, succ(zero))),
                        eqG(
                          listMatTy,
                          appG(leibnizLhsRef, d, leftMats, derMat),
                          appG(leibnizRhsRef, d, rM, actMats, derMat),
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

  void spec;
}

const cachedCotangentKernelEnvByNs = new Map<string, GlobalEnv>();

export function getCotangentKernelGlobalEnvFor<T>(spec: ReifyRingSpec<T>): GlobalEnv {
  const hit = cachedCotangentKernelEnvByNs.get(spec.ns);
  if (hit !== undefined) return hit;
  let g = getBarHochschildKernelGlobalEnvFor(spec);
  installCotangentDefsWithCallback(spec.ns, spec, (shortName, ty, body) => {
    g = declareDef(g, `${spec.ns}.${shortName}`, ty, body);
  });
  cachedCotangentKernelEnvByNs.set(spec.ns, g);
  return g;
}

export function certifyCotangentInKernel<T>(
  spec: ReifyRingSpec<T>,
  pres: CotangentPresentation<T>,
  degree: 0 | 1,
  forgedOverrides?: {
    readonly skipCasLawCheck?: boolean;
    readonly baseValidPres?: CotangentPresentation<T>;
    readonly leftMats?: readonly DenseMatrix<T>[];
    readonly genRows?: DenseMatrix<T>;
    readonly relExps?: readonly (readonly (readonly number[])[])[];
    readonly relCoeffs?: readonly (readonly T[])[];
    readonly zCols?: number;
    readonly zBasis?: DenseMatrix<T>;
    readonly zLeftInv?: DenseMatrix<T>;
    readonly rhMat?: DenseMatrix<T>;
    readonly dOutDiag?: DenseMatrix<T>;
    readonly dHDiag?: DenseMatrix<T>;
  },
): {
  readonly solved: CotangentHomologyResult<T>;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeCotangentHomology(forgedOverrides?.baseValidPres ?? pres, degree, {
    skipLawCheck: forgedOverrides?.skipCasLawCheck ?? false,
  });
  const { certTypeTerm, certProofTerm } = buildCotangentCertWitnessTerm(spec, solved, {
    ...(forgedOverrides?.leftMats ? { leftMats: forgedOverrides.leftMats } : {}),
    ...(forgedOverrides?.genRows ? { genRows: forgedOverrides.genRows } : {}),
    ...(forgedOverrides?.relExps ? { relExps: forgedOverrides.relExps } : {}),
    ...(forgedOverrides?.relCoeffs ? { relCoeffs: forgedOverrides.relCoeffs } : {}),
    ...(forgedOverrides?.zCols !== undefined ? { zCols: forgedOverrides.zCols } : {}),
    ...(forgedOverrides?.zBasis ? { zBasis: forgedOverrides.zBasis } : {}),
    ...(forgedOverrides?.zLeftInv ? { zLeftInv: forgedOverrides.zLeftInv } : {}),
    ...(forgedOverrides?.rhMat ? { rhMat: forgedOverrides.rhMat } : {}),
    ...(forgedOverrides?.dOutDiag ? { dOutDiag: forgedOverrides.dOutDiag } : {}),
    ...(forgedOverrides?.dHDiag ? { dHDiag: forgedOverrides.dHDiag } : {}),
  });
  const verifiedEnv = declareTheorem(
    getCotangentKernelGlobalEnvFor(spec),
    '__cas_cotangent_verified',
    certTypeTerm,
    certProofTerm,
  );
  if (verifiedEnv.lookup('__cas_cotangent_verified').axiomsUsed.size !== 0) {
    throw new Error('Unexpected axiom dependency in CotangentCert');
  }
  return { solved, certTypeTerm, certProofTerm };
}

export function certifyDerivationInKernel<T>(
  spec: ReifyRingSpec<T>,
  alg: FiniteAlgebra<T>,
  modM: LeftFiniteModule<T>,
  derMat: DenseMatrix<T>,
  opts?: { readonly skipCasLawCheck?: boolean },
): { readonly certTypeTerm: Term; readonly certProofTerm: Term } {
  if (!opts?.skipCasLawCheck) {
    verifyDerivationOperator(alg, modM, derMat);
  }
  const { certTypeTerm, certProofTerm } = buildDerivationCertWitnessTerm(spec, alg, modM, derMat);
  const verifiedEnv = declareTheorem(
    getCotangentKernelGlobalEnvFor(spec),
    '__cas_derivation_verified',
    certTypeTerm,
    certProofTerm,
  );
  if (verifiedEnv.lookup('__cas_derivation_verified').axiomsUsed.size !== 0) {
    throw new Error('Unexpected axiom dependency in DerivationCert');
  }
  return { certTypeTerm, certProofTerm };
}

export function installCotangentBridge(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('F2Field.HochschildCert')) {
    installBarHochschildBridge(env);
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

  for (const spec of [
    F2FieldReifySpec as ReifyRingSpec<unknown>,
    IntReifySpec as ReifyRingSpec<unknown>,
    RatFieldReifySpec as ReifyRingSpec<unknown>,
  ]) {
    if (!env.tryGetDeclExact(`${spec.ns}.CotangentCert`)) {
      installCotangentDefsWithCallback(spec.ns, spec, (shortName, ty, body) => {
        defCore(`${spec.ns}.${shortName}`, ty, body);
      });
    }
  }

  if (!env.tryGetDeclExact('Cotangent.f2_etale_h0_zero_cert')) {
    const f2Etale = buildEtaleIdempotentCotangentPresentation(F2FieldDomain);
    for (const [deg, name] of [
      [0, 'Cotangent.f2_etale_h0_zero_cert'],
      [1, 'Cotangent.f2_etale_h1_zero_cert'],
    ] as const) {
      const h = computeCotangentHomology(f2Etale, deg);
      const cert = buildCotangentCertWitnessTerm(F2FieldReifySpec, h);
      thmCore(name, cert.certTypeTerm, cert.certProofTerm);
    }

    const zEtale = buildEtaleIdempotentCotangentPresentation(IntRing);
    for (const [deg, name] of [
      [0, 'Cotangent.z_etale_h0_zero_cert'],
      [1, 'Cotangent.z_etale_h1_zero_cert'],
    ] as const) {
      const h = computeCotangentHomology(zEtale, deg);
      const cert = buildCotangentCertWitnessTerm(IntReifySpec, h);
      thmCore(name, cert.certTypeTerm, cert.certProofTerm);
    }

    const qSmooth = buildSmoothLaurentPointCotangentPresentation(RatField);
    for (const [deg, name] of [
      [0, 'Cotangent.q_smooth_laurent_h0_rank1_cert'],
      [1, 'Cotangent.q_smooth_laurent_h1_zero_cert'],
    ] as const) {
      const h = computeCotangentHomology(qSmooth, deg);
      const cert = buildCotangentCertWitnessTerm(RatFieldReifySpec, h);
      thmCore(name, cert.certTypeTerm, cert.certProofTerm);
    }

    const zDual = buildDualNumbersCotangentPresentation(IntRing);
    const zDualH0 = computeCotangentHomology(zDual, 0);
    const zDualCert0 = buildCotangentCertWitnessTerm(IntReifySpec, zDualH0);
    thmCore('Cotangent.z_dual_omega1_two_torsion_cert', zDualCert0.certTypeTerm, zDualCert0.certProofTerm);

    const zDualH1 = computeCotangentHomology(zDual, 1);
    const zDualCert1 = buildCotangentCertWitnessTerm(IntReifySpec, zDualH1);
    thmCore('Cotangent.z_dual_h1_rank1_nonzero_cert', zDualCert1.certTypeTerm, zDualCert1.certProofTerm);

    const f2Dual = buildDualNumbersCotangentPresentation(F2FieldDomain);
    const regMod: LeftFiniteModule<bigint> = {
      domain: F2FieldDomain,
      algDim: 2,
      rank: 2,
      actLeft: f2Dual.alg.leftMats,
    };
    // Partial derivative `∂/∂x` on `F_2[x]/(x^2)`: `1 -> 0`, `x -> 1`
    const dDx = mkMatrix(F2FieldDomain, 2, 2, [
      [0n, 1n],
      [0n, 0n],
    ]);
    const derCert = buildDerivationCertWitnessTerm(F2FieldReifySpec, f2Dual.alg, regMod, dDx);
    thmCore('Cotangent.f2_dual_dx_derivation_cert', derCert.certTypeTerm, derCert.certProofTerm);
  }

  installCotangentTacticsOnly(env);
  return env;
}
