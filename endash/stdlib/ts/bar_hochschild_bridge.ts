/**
 * Phase M5 Standard Library Bridge (`BarHH` / `${ns}.{HochschildCert,BarTorCert}` in `Cat.SpectralSeq`):
 *
 * Installs the `0`-axiom LCF trusted-kernel definitions for `AlgAssocUnital`, `BarModuleLaws`,
 * `hochschildDiff`, `barDiff`, `HochschildCert`, and `BarTorCert` across `F2Field`, `IntRing`,
 * and `RatRing`, pre-certifies canonical étale vs. singular Hochschild & two-sided Bar theorems,
 * and exposes `certifyHochschildInKernel` / `certifyBarTorInKernel` (`NC-15b` Part 3).
 *
 * Kept in `src/stdlib/` so `dist/endash-browser.js` stays `< 190 KiB` gzipped while hydrating
 * `${ns}.{HochschildCert,BarTorCert}` via `VerifiedStdlibBundleCache` (`dist/endash-stdlib-pack.js`).
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
 */

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolElim,
  boolFalse,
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
import {
  BarTorResult,
  FiniteAlgebra,
  HochschildHomologyResult,
  LeftFiniteModule,
  RightFiniteModule,
  buildBarTorCertWitnessTerm,
  buildCyclic2GroupAlgebra,
  buildDualNumbersAlgebra,
  buildEtaleProductAlgebra,
  buildHochschildCertWitnessTerm,
  buildRank1ModulePair,
  computeBarTor,
  computeHochschildHomology,
  installBarHochschildTacticsOnly,
} from '../../prebuilt/types/cas/bar_hochschild';
import { DenseMatrix } from '../../prebuilt/types/cas/matrix';
import {
  F2FieldDomain,
  F2FieldReifySpec,
  IntReifySpec,
  RatFieldReifySpec,
  ReifyRingSpec,
  ratBoxCarrierG,
} from '../../prebuilt/types/cas/reify_proofs';
import { getCohomologyKernelGlobalEnvFor } from '../../prebuilt/types/cas/resolutions_spectral_seq';
import { IntRing, RatField } from '../../prebuilt/types/cas/rings';
import {
  intCarrierG,
  intIsZeroBoolFn,
  intNegFn,
  natAddFn,
  natEqBoolFn,
  natMulFn,
  natSubTruncFn,
} from './presented_modules_bridge';
import { installSpectralSequences } from './spectral_sequences';

function ringAuxOps(ns: string): { readonly isZeroFn: Term; readonly negFn: Term } {
  if (ns === 'F2Field') {
    return {
      isZeroFn: lamG('b', boolG, (b) => boolElim('_zb', () => boolG, boolTrue, boolFalse, b)),
      negFn: lamG('b', boolG, (b) => b),
    };
  }
  if (ns === 'IntRing') {
    return {
      isZeroFn: intIsZeroBoolFn,
      negFn: intNegFn,
    };
  }
  if (ns === 'RatRing') {
    return {
      isZeroFn: globalRef('RatRing._ratBoxIsZeroBool'),
      negFn: lamG('r', ratBoxCarrierG, (r) =>
        listElim(
          intCarrierG,
          '_rn',
          () => ratBoxCarrierG,
          nil(intCarrierG),
          ['num', 'tl', '_'],
          (num, tl) => cons(intCarrierG, appG(intNegFn, num), tl),
          r,
        ),
      ),
    };
  }
  throw new Error(`Unsupported Bar/Hochschild ring namespace '${ns}'`);
}

function boolAndTerm(a: Term, b: Term): Term {
  return boolElim('_ba', () => boolG, boolFalse, b, a);
}

function boolNotTerm(a: Term): Term {
  return boolElim('_bn', () => boolG, boolTrue, boolFalse, a);
}

export function installBarHochschildDefsWithCallback<T>(
  ns: string,
  spec: ReifyRingSpec<T>,
  defFn: (shortName: string, ty: Term, body: Term) => void,
): void {
  const carrierRef = globalRef(`${ns}.Carrier`);
  const matR = globalRef(`${ns}.Mat`);
  const listMatTy = listG(matR);
  const rowTy = listG(carrierRef);
  const mulRef = globalRef(`${ns}.mul`);
  const matAddRef = globalRef(`${ns}.matAdd`);
  const matMulRef = globalRef(`${ns}.matMul`);
  const matIdRef = globalRef(`${ns}.matId`);
  const matZeroRef = globalRef(`${ns}.matZero`);
  const natRangeRef = globalRef(`${ns}._natRange`);
  const nthRef = globalRef(`${ns}._nth`);
  const cohCertRef = globalRef(`${ns}.CohomologyCert`);
  const grpd0: Term = { tag: 'grpd-u', level: 0 };

  const { isZeroFn, negFn } = ringAuxOps(ns);
  defFn('_bhIsZero', arrG(carrierRef, boolG), isZeroFn);
  defFn('_bhNeg', arrG(carrierRef, carrierRef), negFn);
  const isZeroRef = globalRef(`${ns}._bhIsZero`);
  const negRef = globalRef(`${ns}._bhNeg`);

  defFn(
    '_bhDropHeadR',
    arrG(rowTy, rowTy),
    lamG('xs', rowTy, (xs) =>
      listElim(carrierRef, '_dhr', () => rowTy, nil(carrierRef), ['_h', 't', '_'], (_h, t) => t, xs),
    ),
  );
  const dropHeadRRef = globalRef(`${ns}._bhDropHeadR`);

  defFn(
    '_bhDropHeadMat',
    arrG(matR, matR),
    lamG('M', matR, (M) =>
      listElim(rowTy, '_dhm', () => matR, nil(rowTy), ['_h', 't', '_'], (_h, t) => t, M),
    ),
  );
  const dropHeadMatRef = globalRef(`${ns}._bhDropHeadMat`);

  defFn(
    '_bhDropFirstCol',
    arrG(matR, matR),
    lamG('M', matR, (M) =>
      listElim(
        rowTy,
        '_dfc',
        () => matR,
        nil(rowTy),
        ['r', '_t', 'ih'],
        (r, _t, ih) => cons(rowTy, appG(dropHeadRRef, r), ih),
        M,
      ),
    ),
  );
  const dropFirstColRef = globalRef(`${ns}._bhDropFirstCol`);

  defFn(
    '_bhDropHeadMatList',
    arrG(listMatTy, listMatTy),
    lamG('ms', listMatTy, (ms) =>
      listElim(matR, '_dhml', () => listMatTy, nil(matR), ['_h', 't', '_'], (_h, t) => t, ms),
    ),
  );
  const dropHeadMatListRef = globalRef(`${ns}._bhDropHeadMatList`);

  defFn(
    '_bhHeadMat',
    arrG(natG, arrG(listMatTy, matR)),
    lamG('d', natG, (d) =>
      lamG('ms', listMatTy, (ms) =>
        listElim(matR, '_hm', () => matR, appG(matZeroRef, d, d), ['h', '_t', '_'], (h) => h, ms),
      ),
    ),
  );
  const headMatRef = globalRef(`${ns}._bhHeadMat`);

  defFn(
    '_bhNthRow',
    arrG(natG, arrG(matR, rowTy)),
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          '_nr',
          () => arrG(matR, rowTy),
          lamG('M', matR, (M) =>
            listElim(rowTy, '_nr0', () => rowTy, nil(carrierRef), ['h', '_t', '_'], (h) => h, M),
          ),
          ['_p', 'rec'],
          (_p, rec) =>
            lamG('M', matR, (M) =>
              listElim(rowTy, '_nrs', () => rowTy, nil(carrierRef), ['_h', 't', '_'], (_h, t) => appG(rec, t), M),
            ),
          idx,
        ),
      ),
    ),
  );
  const nthRowRef = globalRef(`${ns}._bhNthRow`);

  defFn(
    '_bhNthMat',
    arrG(natG, arrG(natG, arrG(natG, arrG(listMatTy, matR)))),
    lamG('rows', natG, (rows) =>
      lamG('cols', natG, (cols) =>
        lamG('idx', natG, (idx) =>
          appG(
            natElim(
              '_nm',
              () => arrG(listMatTy, matR),
              lamG('ms', listMatTy, (ms) =>
                listElim(matR, '_nm0', () => matR, appG(matZeroRef, rows, cols), ['h', '_t', '_'], (h) => h, ms),
              ),
              ['_p', 'rec'],
              (_p, rec) =>
                lamG('ms', listMatTy, (ms) =>
                  listElim(
                    matR,
                    '_nms',
                    () => matR,
                    appG(matZeroRef, rows, cols),
                    ['_h', 't', '_'],
                    (_h, t) => appG(rec, t),
                    ms,
                  ),
                ),
              idx,
            ),
          ),
        ),
      ),
    ),
  );
  const nthMatRef = globalRef(`${ns}._bhNthMat`);

  defFn(
    '_bhRightMatsOf',
    arrG(natG, arrG(listMatTy, listMatTy)),
    lamG('d', natG, (d) =>
      lamG('ms', listMatTy, (ms) => {
        const idxD = appG(natRangeRef, d);
        return listElim(
          natG,
          '_rmb',
          () => listMatTy,
          nil(matR),
          ['b', '_tb', 'ihB'],
          (b, _tb, ihB) => {
            const rb = listElim(
              natG,
              '_rmk',
              () => matR,
              nil(rowTy),
              ['k', '_tk', 'ihK'],
              (k, _tk, ihK) => {
                const rowK = listElim(
                  matR,
                  '_rma',
                  () => rowTy,
                  nil(carrierRef),
                  ['La', '_tL', 'ihA'],
                  (La, _tL, ihA) => cons(carrierRef, appG(nthRef, b, appG(nthRowRef, k, La)), ihA),
                  ms,
                );
                return cons(rowTy, rowK, ihK);
              },
              idxD,
            );
            return cons(matR, rb, ihB);
          },
          idxD,
        );
      }),
    ),
  );
  const rightMatsOfRef = globalRef(`${ns}._bhRightMatsOf`);

  const appendMatList = (xs: Term, ys: Term): Term =>
    listElim(matR, '_aml', () => listMatTy, ys, ['h', '_t', 'ih'], (h, _t, ih) => cons(matR, h, ih), xs);

  defFn(
    '_bhCommLhs',
    arrG(natG, arrG(listMatTy, arrG(listMatTy, listMatTy))),
    lamG('d', natG, (d) =>
      lamG('ls', listMatTy, (ls) =>
        lamG('rs', listMatTy, (rs) =>
          listElim(
            matR,
            '_cl1',
            () => listMatTy,
            nil(matR),
            ['La', '_tl', 'ihL'],
            (La, _tl, ihL) =>
              appendMatList(
                listElim(
                  matR,
                  '_cl2',
                  () => listMatTy,
                  nil(matR),
                  ['Rc', '_tr', 'ihR'],
                  (Rc, _tr, ihR) => cons(matR, appG(matMulRef, d, Rc, La), ihR),
                  rs,
                ),
                ihL,
              ),
            ls,
          ),
        ),
      ),
    ),
  );
  const commLhsRef = globalRef(`${ns}._bhCommLhs`);

  defFn(
    '_bhCommRhs',
    arrG(natG, arrG(listMatTy, arrG(listMatTy, listMatTy))),
    lamG('d', natG, (d) =>
      lamG('ls', listMatTy, (ls) =>
        lamG('rs', listMatTy, (rs) =>
          listElim(
            matR,
            '_cr1',
            () => listMatTy,
            nil(matR),
            ['La', '_tl', 'ihL'],
            (La, _tl, ihL) =>
              appendMatList(
                listElim(
                  matR,
                  '_cr2',
                  () => listMatTy,
                  nil(matR),
                  ['Rc', '_tr', 'ihR'],
                  (Rc, _tr, ihR) => cons(matR, appG(matMulRef, d, La, Rc), ihR),
                  rs,
                ),
                ihL,
              ),
            ls,
          ),
        ),
      ),
    ),
  );
  const commRhsRef = globalRef(`${ns}._bhCommRhs`);

  defFn(
    'AlgAssocUnital',
    piG('d', natG, () => piG('leftMats', listMatTy, () => grpd0)),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) => {
        const rightMats = appG(rightMatsOfRef, d, leftMats);
        const idD = appG(matIdRef, d);
        return prodG(
          eqG(listMatTy, appG(rightMatsOfRef, d, rightMats), leftMats),
          prodG(
            eqG(matR, appG(headMatRef, d, leftMats), idD),
            prodG(
              eqG(matR, appG(headMatRef, d, rightMats), idD),
              eqG(listMatTy, appG(commLhsRef, d, leftMats, rightMats), appG(commRhsRef, d, leftMats, rightMats)),
            ),
          ),
        );
      }),
    ),
  );
  const algLawsRef = globalRef(`${ns}.AlgAssocUnital`);

  defFn(
    '_bhScaleRow',
    arrG(carrierRef, arrG(rowTy, rowTy)),
    lamG('c', carrierRef, (c) =>
      lamG('row', rowTy, (row) =>
        listElim(
          carrierRef,
          '_sr',
          () => rowTy,
          nil(carrierRef),
          ['x', '_t', 'ih'],
          (x, _t, ih) => cons(carrierRef, appG(mulRef, c, x), ih),
          row,
        ),
      ),
    ),
  );
  const scaleRowRef = globalRef(`${ns}._bhScaleRow`);

  defFn(
    '_bhAppendRow',
    arrG(rowTy, arrG(rowTy, rowTy)),
    lamG('xs', rowTy, (xs) =>
      lamG('ys', rowTy, (ys) =>
        listElim(carrierRef, '_ar', () => rowTy, ys, ['h', '_t', 'ih'], (h, _t, ih) => cons(carrierRef, h, ih), xs),
      ),
    ),
  );
  const appendRowRef = globalRef(`${ns}._bhAppendRow`);

  defFn(
    '_bhAppendMatRows',
    arrG(matR, arrG(matR, matR)),
    lamG('A', matR, (A) =>
      lamG('B', matR, (B) =>
        listElim(rowTy, '_amr', () => matR, B, ['h', '_t', 'ih'], (h, _t, ih) => cons(rowTy, h, ih), A),
      ),
    ),
  );
  const appendMatRowsRef = globalRef(`${ns}._bhAppendMatRows`);

  defFn(
    '_bhKron',
    arrG(matR, arrG(matR, matR)),
    lamG('A', matR, (A) =>
      lamG('B', matR, (B) =>
        listElim(
          rowTy,
          '_krA',
          () => matR,
          nil(rowTy),
          ['rowA', '_tA', 'ihA'],
          (rowA, _tA, ihA) => {
            const block = listElim(
              rowTy,
              '_krB',
              () => matR,
              nil(rowTy),
              ['rowB', '_tB', 'ihB'],
              (rowB, _tB, ihB) => {
                const flat = listElim(
                  carrierRef,
                  '_krE',
                  () => rowTy,
                  nil(carrierRef),
                  ['a', '_ta', 'ihE'],
                  (a, _ta, ihE) => appG(appendRowRef, appG(scaleRowRef, a, rowB), ihE),
                  rowA,
                );
                return cons(rowTy, flat, ihB);
              },
              B,
            );
            return appG(appendMatRowsRef, block, ihA);
          },
          A,
        ),
      ),
    ),
  );
  const kronRef = globalRef(`${ns}._bhKron`);

  defFn(
    '_bhMatNeg',
    arrG(matR, matR),
    lamG('M', matR, (M) =>
      listElim(
        rowTy,
        '_mnM',
        () => matR,
        nil(rowTy),
        ['row', '_tr', 'ihM'],
        (row, _tr, ihM) =>
          cons(
            rowTy,
            listElim(
              carrierRef,
              '_mnR',
              () => rowTy,
              nil(carrierRef),
              ['x', '_tx', 'ihR'],
              (x, _tx, ihR) => cons(carrierRef, appG(negRef, x), ihR),
              row,
            ),
            ihM,
          ),
        M,
      ),
    ),
  );
  const matNegRef = globalRef(`${ns}._bhMatNeg`);

  defFn(
    '_bhSignedMat',
    arrG(natG, arrG(matR, matR)),
    lamG('n', natG, (n) =>
      lamG('M', matR, (M) => {
        const isOdd = natElim('_odd', () => boolG, boolFalse, ['_k', 'ih'], (_k, ih) => boolNotTerm(ih), n);
        return boolElim('_sm', () => matR, M, appG(matNegRef, M), isOdd);
      }),
    ),
  );
  const signedMatRef = globalRef(`${ns}._bhSignedMat`);

  defFn(
    '_bhNatPow',
    arrG(natG, arrG(natG, natG)),
    lamG('b', natG, (b) =>
      lamG('e', natG, (e) =>
        natElim('_np', () => natG, succ(zero), ['_k', 'ih'], (_k, ih) => appG(natMulFn, b, ih), e),
      ),
    ),
  );
  const natPowRef = globalRef(`${ns}._bhNatPow`);

  defFn(
    '_bhUnitRowVec',
    arrG(natG, arrG(natG, matR)),
    lamG('len', natG, (len) =>
      lamG('idx', natG, (idx) => cons(rowTy, appG(nthRowRef, idx, appG(matIdRef, len)), nil(rowTy))),
    ),
  );
  const unitRowVecRef = globalRef(`${ns}._bhUnitRowVec`);

  defFn(
    '_bhContractRight',
    arrG(natG, arrG(natG, arrG(natG, arrG(listMatTy, matR)))),
    lamG('rows', natG, (rows) =>
      lamG('c', natG, (c) =>
        lamG('len', natG, (len) =>
          lamG('ms', listMatTy, (ms) =>
            listElim(
              natG,
              '_crj',
              () => matR,
              appG(matZeroRef, rows, appG(natMulFn, c, len)),
              ['j', '_tj', 'ih'],
              (j, _tj, ih) =>
                appG(
                  matAddRef,
                  appG(kronRef, appG(nthMatRef, rows, c, j, ms), appG(unitRowVecRef, len, j)),
                  ih,
                ),
              appG(natRangeRef, len),
            ),
          ),
        ),
      ),
    ),
  );
  const contractRightRef = globalRef(`${ns}._bhContractRight`);

  defFn(
    '_bhContractLeft',
    arrG(natG, arrG(natG, arrG(natG, arrG(listMatTy, matR)))),
    lamG('rows', natG, (rows) =>
      lamG('c', natG, (c) =>
        lamG('len', natG, (len) =>
          lamG('ms', listMatTy, (ms) =>
            listElim(
              natG,
              '_clj',
              () => matR,
              appG(matZeroRef, rows, appG(natMulFn, len, c)),
              ['j', '_tj', 'ih'],
              (j, _tj, ih) =>
                appG(
                  matAddRef,
                  appG(kronRef, appG(unitRowVecRef, len, j), appG(nthMatRef, rows, c, j, ms)),
                  ih,
                ),
              appG(natRangeRef, len),
            ),
          ),
        ),
      ),
    ),
  );
  const contractLeftRef = globalRef(`${ns}._bhContractLeft`);

  defFn(
    '_bhReducedBarMu',
    arrG(natG, arrG(listMatTy, matR)),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) => {
        const dBar = appG(natSubTruncFn, d, succ(zero));
        const rTail = appG(dropHeadMatListRef, appG(rightMatsOfRef, d, leftMats));
        const rBars = listElim(
          matR,
          '_rbm',
          () => listMatTy,
          nil(matR),
          ['Rj', '_t', 'ih'],
          (Rj, _t, ih) => cons(matR, appG(dropHeadMatRef, appG(dropFirstColRef, Rj)), ih),
          rTail,
        );
        return appG(contractRightRef, dBar, dBar, dBar, rBars);
      }),
    ),
  );
  const reducedBarMuRef = globalRef(`${ns}._bhReducedBarMu`);

  defFn(
    'hochschildDiff',
    piG('d', natG, () => piG('deg', natG, () => piG('leftMats', listMatTy, () => matR))),
    lamG('d', natG, (d) =>
      lamG('deg', natG, (deg) =>
        lamG('leftMats', listMatTy, (leftMats) =>
          natElim(
            '_hd',
            () => matR,
            appG(matZeroRef, zero, d),
            ['m', '_ih'],
            (m) => {
              const dBar = appG(natSubTruncFn, d, succ(zero));
              const powM = appG(natPowRef, dBar, m);
              const rTail = appG(dropHeadMatListRef, appG(rightMatsOfRef, d, leftMats));
              const muABar = appG(contractRightRef, d, d, dBar, rTail);
              const muBar = appG(reducedBarMuRef, d, leftMats);
              const d0 = appG(kronRef, muABar, appG(matIdRef, powM));

              const interior = listElim(
                natG,
                '_hdi',
                () => matR,
                d0,
                ['k', '_tk', 'ihK'],
                (k, _tk, ihK) => {
                  const leftDim = appG(natMulFn, d, appG(natPowRef, dBar, k));
                  const rightExp = appG(natSubTruncFn, appG(natSubTruncFn, m, succ(zero)), k);
                  const rightDim = appG(natPowRef, dBar, rightExp);
                  const di = appG(
                    signedMatRef,
                    succ(k),
                    appG(
                      kronRef,
                      appG(kronRef, appG(matIdRef, leftDim), muBar),
                      appG(matIdRef, rightDim),
                    ),
                  );
                  return appG(matAddRef, ihK, di);
                },
                appG(natRangeRef, m),
              );

              const idPowM = appG(matIdRef, powM);
              const lTail = appG(dropHeadMatListRef, leftMats);
              const cycBlocks = listElim(
                matR,
                '_hdc',
                () => listMatTy,
                nil(matR),
                ['Lj', '_tl', 'ihL'],
                (Lj, _tl, ihL) => cons(matR, appG(kronRef, Lj, idPowM), ihL),
                lTail,
              );
              const dPowM = appG(natMulFn, d, powM);
              const dn = appG(
                signedMatRef,
                succ(m),
                appG(contractRightRef, dPowM, dPowM, dBar, cycBlocks),
              );
              return appG(matAddRef, interior, dn);
            },
            deg,
          ),
        ),
      ),
    ),
  );
  const hhDiffRef = globalRef(`${ns}.hochschildDiff`);

  defFn(
    'barDiff',
    piG('d', natG, () =>
      piG('leftMats', listMatTy, () =>
        piG('rM', natG, () =>
          piG('actRight', listMatTy, () =>
            piG('rN', natG, () =>
              piG('actLeft', listMatTy, () => piG('deg', natG, () => matR)),
            ),
          ),
        ),
      ),
    ),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('rM', natG, (rM) =>
          lamG('actRight', listMatTy, (actRight) =>
            lamG('rN', natG, (rN) =>
              lamG('actLeft', listMatTy, (actLeft) =>
                lamG('deg', natG, (deg) =>
                  natElim(
                    '_bd',
                    () => matR,
                    appG(matZeroRef, zero, appG(natMulFn, rM, rN)),
                    ['m', '_ih'],
                    (m) => {
                      const dBar = appG(natSubTruncFn, d, succ(zero));
                      const powM = appG(natPowRef, dBar, m);
                      const rhoBar = appG(
                        contractRightRef,
                        rM,
                        rM,
                        dBar,
                        appG(dropHeadMatListRef, actRight),
                      );
                      const lamBar = appG(
                        contractLeftRef,
                        rN,
                        rN,
                        dBar,
                        appG(dropHeadMatListRef, actLeft),
                      );
                      const muBar = appG(reducedBarMuRef, d, leftMats);
                      const d0 = appG(
                        kronRef,
                        rhoBar,
                        appG(matIdRef, appG(natMulFn, powM, rN)),
                      );
                      const interior = listElim(
                        natG,
                        '_bdi',
                        () => matR,
                        d0,
                        ['k', '_tk', 'ihK'],
                        (k, _tk, ihK) => {
                          const leftDim = appG(natMulFn, rM, appG(natPowRef, dBar, k));
                          const rightExp = appG(natSubTruncFn, appG(natSubTruncFn, m, succ(zero)), k);
                          const rightDim = appG(natMulFn, appG(natPowRef, dBar, rightExp), rN);
                          const di = appG(
                            signedMatRef,
                            succ(k),
                            appG(
                              kronRef,
                              appG(kronRef, appG(matIdRef, leftDim), muBar),
                              appG(matIdRef, rightDim),
                            ),
                          );
                          return appG(matAddRef, ihK, di);
                        },
                        appG(natRangeRef, m),
                      );
                      const dn = appG(
                        signedMatRef,
                        succ(m),
                        appG(kronRef, appG(matIdRef, appG(natMulFn, rM, powM)), lamBar),
                      );
                      return appG(matAddRef, interior, dn);
                    },
                    deg,
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const barDiffRef = globalRef(`${ns}.barDiff`);

  defFn(
    'BarModuleLaws',
    piG('d', natG, () =>
      piG('leftMats', listMatTy, () =>
        piG('rM', natG, () =>
          piG('actRight', listMatTy, () =>
            piG('rN', natG, () => piG('actLeft', listMatTy, () => grpd0)),
          ),
        ),
      ),
    ),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('rM', natG, (rM) =>
          lamG('actRight', listMatTy, (actRight) =>
            lamG('rN', natG, (rN) =>
              lamG('actLeft', listMatTy, (actLeft) => {
                const rightMats = appG(rightMatsOfRef, d, leftMats);
                const muFull = appG(contractRightRef, d, d, d, rightMats);
                const rhoFull = appG(contractRightRef, rM, rM, d, actRight);
                const lamFull = appG(contractLeftRef, rN, rN, d, actLeft);
                const dSq = appG(natMulFn, d, d);
                const rMdSq = appG(natMulFn, rM, dSq);
                const dSqrN = appG(natMulFn, dSq, rN);
                return prodG(
                  eqG(matR, appG(headMatRef, rM, actRight), appG(matIdRef, rM)),
                  prodG(
                    eqG(matR, appG(headMatRef, rN, actLeft), appG(matIdRef, rN)),
                    prodG(
                      eqG(
                        matR,
                        appG(matMulRef, rMdSq, rhoFull, appG(kronRef, rhoFull, appG(matIdRef, d))),
                        appG(matMulRef, rMdSq, rhoFull, appG(kronRef, appG(matIdRef, rM), muFull)),
                      ),
                      eqG(
                        matR,
                        appG(matMulRef, dSqrN, lamFull, appG(kronRef, appG(matIdRef, d), lamFull)),
                        appG(matMulRef, dSqrN, lamFull, appG(kronRef, muFull, appG(matIdRef, rN))),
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
  );
  const barModLawsRef = globalRef(`${ns}.BarModuleLaws`);

  defFn(
    '_bhDiagPrefixValid',
    arrG(natG, arrG(matR, boolG)),
    lamG('rRank', natG, (rRank) =>
      lamG('D', matR, (D) => {
        const idxR = appG(natRangeRef, rRank);
        return listElim(
          natG,
          '_dpv1',
          () => boolG,
          boolTrue,
          ['i', '_ti', 'ihI'],
          (i, _ti, ihI) => {
            const rowI = appG(nthRowRef, i, D);
            const rowOk = listElim(
              natG,
              '_dpv2',
              () => boolG,
              boolTrue,
              ['j', '_tj', 'ihJ'],
              (j, _tj, ihJ) => {
                const entry = appG(nthRef, j, rowI);
                const cellOk = boolElim(
                  '_dpeq',
                  () => boolG,
                  appG(isZeroRef, entry),
                  boolNotTerm(appG(isZeroRef, entry)),
                  appG(natEqBoolFn, i, j),
                );
                return boolAndTerm(cellOk, ihJ);
              },
              idxR,
            );
            return boolAndTerm(rowOk, ihI);
          },
          idxR,
        );
      }),
    ),
  );
  const diagPrefixValidRef = globalRef(`${ns}._bhDiagPrefixValid`);

  defFn(
    '_bhIsDiagonalMat',
    arrG(natG, arrG(natG, arrG(matR, boolG))),
    lamG('rows', natG, (rows) =>
      lamG('cols', natG, (cols) =>
        lamG('D', matR, (D) =>
          listElim(
            natG,
            '_idm1',
            () => boolG,
            boolTrue,
            ['i', '_ti', 'ihI'],
            (i, _ti, ihI) => {
              const rowI = appG(nthRowRef, i, D);
              const rowOk = listElim(
                natG,
                '_idm2',
                () => boolG,
                boolTrue,
                ['j', '_tj', 'ihJ'],
                (j, _tj, ihJ) => {
                  const entry = appG(nthRef, j, rowI);
                  const cellOk = boolElim(
                    '_ideq',
                    () => boolG,
                    appG(isZeroRef, entry),
                    boolTrue,
                    appG(natEqBoolFn, i, j),
                  );
                  return boolAndTerm(cellOk, ihJ);
                },
                appG(natRangeRef, cols),
              );
              return boolAndTerm(rowOk, ihI);
            },
            appG(natRangeRef, rows),
          ),
        ),
      ),
    ),
  );
  const isDiagMatRef = globalRef(`${ns}._bhIsDiagonalMat`);

  const matConcreteMatBarrier = (guardMat: Term, valMat: Term): Term =>
    natElim(
      '_bhmb',
      () => matR,
      valMat,
      ['_', '__'],
      () => nil(rowTy),
      listElim(rowTy, '_bhml', () => natG, zero, ['_', '__', '___'], () => zero, guardMat),
    );

  defFn(
    'HochschildCert',
    piG('d', natG, () =>
      piG('leftMats', listMatTy, () =>
        piG('deg', natG, () =>
          piG('zCols', natG, () =>
            piG('dOutDiag', matR, () => piG('dHDiag', matR, () => grpd0)),
          ),
        ),
      ),
    ),
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('deg', natG, (deg) =>
          lamG('zCols', natG, (zCols) =>
            lamG('dOutDiag', matR, (dOutDiag) =>
              lamG('dHDiag', matR, (dHDiag) => {
                const dBar = appG(natSubTruncFn, d, succ(zero));
                const pRows = natElim(
                  '_hp',
                  () => natG,
                  zero,
                  ['m', '_'],
                  (m) => appG(natMulFn, d, appG(natPowRef, dBar, m)),
                  deg,
                );
                const mMid = appG(natMulFn, d, appG(natPowRef, dBar, deg));
                const kCols = appG(natMulFn, d, appG(natPowRef, dBar, succ(deg)));
                const rRank = appG(natSubTruncFn, mMid, zCols);
                const dOut = appG(hhDiffRef, d, deg, leftMats);
                const dIn = appG(hhDiffRef, d, succ(deg), leftMats);
                return prodG(
                  appG(algLawsRef, d, leftMats),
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
                );
              }),
            ),
          ),
        ),
      ),
    ),
  );

  defFn(
    'BarTorCert',
    piG('d', natG, () =>
      piG('leftMats', listMatTy, () =>
        piG('rM', natG, () =>
          piG('actRight', listMatTy, () =>
            piG('rN', natG, () =>
              piG('actLeft', listMatTy, () =>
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
    lamG('d', natG, (d) =>
      lamG('leftMats', listMatTy, (leftMats) =>
        lamG('rM', natG, (rM) =>
          lamG('actRight', listMatTy, (actRight) =>
            lamG('rN', natG, (rN) =>
              lamG('actLeft', listMatTy, (actLeft) =>
                lamG('deg', natG, (deg) =>
                  lamG('zCols', natG, (zCols) =>
                    lamG('dOutDiag', matR, (dOutDiag) =>
                      lamG('dHDiag', matR, (dHDiag) => {
                        const dBar = appG(natSubTruncFn, d, succ(zero));
                        const rMrN = appG(natMulFn, rM, rN);
                        const pRows = natElim(
                          '_bp',
                          () => natG,
                          zero,
                          ['m', '_'],
                          (m) => appG(natMulFn, rMrN, appG(natPowRef, dBar, m)),
                          deg,
                        );
                        const mMid = appG(natMulFn, rMrN, appG(natPowRef, dBar, deg));
                        const kCols = appG(natMulFn, rMrN, appG(natPowRef, dBar, succ(deg)));
                        const rRank = appG(natSubTruncFn, mMid, zCols);
                        const dOut = appG(barDiffRef, d, leftMats, rM, actRight, rN, actLeft, deg);
                        const dIn = appG(
                          barDiffRef,
                          d,
                          leftMats,
                          rM,
                          actRight,
                          rN,
                          actLeft,
                          succ(deg),
                        );
                        return prodG(
                          appG(algLawsRef, d, leftMats),
                          prodG(
                            appG(barModLawsRef, d, leftMats, rM, actRight, rN, actLeft),
                            prodG(
                              eqG(natG, appG(natAddFn, rRank, zCols), mMid),
                              prodG(
                                eqG(boolG, appG(diagPrefixValidRef, rRank, dOutDiag), boolTrue),
                                prodG(
                                  eqG(boolG, appG(isDiagMatRef, zCols, kCols, dHDiag), boolTrue),
                                  sigmaG('ZLeft', matR, (ZLeft) =>
                                    sigmaG(
                                      'coh',
                                      appG(
                                        cohCertRef,
                                        pRows,
                                        mMid,
                                        kCols,
                                        zCols,
                                        dOut,
                                        dIn,
                                        dOutDiag,
                                        dHDiag,
                                      ),
                                      (coh) => {
                                        const Z = fstG(coh);
                                        return eqG(
                                          matR,
                                          appG(
                                            matMulRef,
                                            zCols,
                                            matConcreteMatBarrier(ZLeft, ZLeft),
                                            Z,
                                          ),
                                          appG(matIdRef, zCols),
                                        );
                                      },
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
  );
  void spec;
}

const cachedBarHhKernelEnvByNs = new Map<string, GlobalEnv>();

export function getBarHochschildKernelGlobalEnvFor<T>(spec: ReifyRingSpec<T>): GlobalEnv {
  const hit = cachedBarHhKernelEnvByNs.get(spec.ns);
  if (hit !== undefined) return hit;
  let g = getCohomologyKernelGlobalEnvFor(spec);
  installBarHochschildDefsWithCallback(spec.ns, spec, (shortName, ty, body) => {
    g = declareDef(g, `${spec.ns}.${shortName}`, ty, body);
  });
  cachedBarHhKernelEnvByNs.set(spec.ns, g);
  return g;
}

export function certifyHochschildInKernel<T>(
  spec: ReifyRingSpec<T>,
  alg: FiniteAlgebra<T>,
  degree: number,
  forgedOverrides?: {
    readonly skipCasLawCheck?: boolean;
    readonly baseValidAlg?: FiniteAlgebra<T>;
    readonly leftMats?: readonly DenseMatrix<T>[];
    readonly zCols?: number;
    readonly zBasis?: DenseMatrix<T>;
    readonly zLeftInv?: DenseMatrix<T>;
    readonly rhMat?: DenseMatrix<T>;
    readonly dOutDiag?: DenseMatrix<T>;
    readonly dHDiag?: DenseMatrix<T>;
  },
): {
  readonly solved: HochschildHomologyResult<T>;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeHochschildHomology(forgedOverrides?.baseValidAlg ?? alg, degree, {
    skipLawCheck: forgedOverrides?.skipCasLawCheck ?? false,
  });
  const { certTypeTerm, certProofTerm } = buildHochschildCertWitnessTerm(spec, solved, {
    ...(forgedOverrides?.leftMats ? { leftMats: forgedOverrides.leftMats } : {}),
    ...(forgedOverrides?.zCols !== undefined ? { zCols: forgedOverrides.zCols } : {}),
    ...(forgedOverrides?.zBasis ? { zBasis: forgedOverrides.zBasis } : {}),
    ...(forgedOverrides?.zLeftInv ? { zLeftInv: forgedOverrides.zLeftInv } : {}),
    ...(forgedOverrides?.rhMat ? { rhMat: forgedOverrides.rhMat } : {}),
    ...(forgedOverrides?.dOutDiag ? { dOutDiag: forgedOverrides.dOutDiag } : {}),
    ...(forgedOverrides?.dHDiag ? { dHDiag: forgedOverrides.dHDiag } : {}),
  });
  const verifiedEnv = declareTheorem(
    getBarHochschildKernelGlobalEnvFor(spec),
    '__cas_hochschild_verified',
    certTypeTerm,
    certProofTerm,
  );
  if (verifiedEnv.lookup('__cas_hochschild_verified').axiomsUsed.size !== 0) {
    throw new Error('Unexpected axiom dependency in HochschildCert');
  }
  return { solved, certTypeTerm, certProofTerm };
}

export function certifyBarTorInKernel<T>(
  spec: ReifyRingSpec<T>,
  alg: FiniteAlgebra<T>,
  M: RightFiniteModule<T>,
  N: LeftFiniteModule<T>,
  degree: number,
  forgedOverrides?: {
    readonly skipCasLawCheck?: boolean;
    readonly baseValidAlg?: FiniteAlgebra<T>;
    readonly leftMats?: readonly DenseMatrix<T>[];
    readonly actRight?: readonly DenseMatrix<T>[];
    readonly actLeft?: readonly DenseMatrix<T>[];
    readonly zCols?: number;
    readonly zBasis?: DenseMatrix<T>;
    readonly zLeftInv?: DenseMatrix<T>;
    readonly rhMat?: DenseMatrix<T>;
    readonly dOutDiag?: DenseMatrix<T>;
    readonly dHDiag?: DenseMatrix<T>;
  },
): {
  readonly solved: BarTorResult<T>;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeBarTor(forgedOverrides?.baseValidAlg ?? alg, M, N, degree, {
    skipLawCheck: forgedOverrides?.skipCasLawCheck ?? false,
  });
  const { certTypeTerm, certProofTerm } = buildBarTorCertWitnessTerm(spec, solved, {
    ...(forgedOverrides?.leftMats ? { leftMats: forgedOverrides.leftMats } : {}),
    ...(forgedOverrides?.actRight ? { actRight: forgedOverrides.actRight } : {}),
    ...(forgedOverrides?.actLeft ? { actLeft: forgedOverrides.actLeft } : {}),
    ...(forgedOverrides?.zCols !== undefined ? { zCols: forgedOverrides.zCols } : {}),
    ...(forgedOverrides?.zBasis ? { zBasis: forgedOverrides.zBasis } : {}),
    ...(forgedOverrides?.zLeftInv ? { zLeftInv: forgedOverrides.zLeftInv } : {}),
    ...(forgedOverrides?.rhMat ? { rhMat: forgedOverrides.rhMat } : {}),
    ...(forgedOverrides?.dOutDiag ? { dOutDiag: forgedOverrides.dOutDiag } : {}),
    ...(forgedOverrides?.dHDiag ? { dHDiag: forgedOverrides.dHDiag } : {}),
  });
  const verifiedEnv = declareTheorem(
    getBarHochschildKernelGlobalEnvFor(spec),
    '__cas_bar_tor_verified',
    certTypeTerm,
    certProofTerm,
  );
  if (verifiedEnv.lookup('__cas_bar_tor_verified').axiomsUsed.size !== 0) {
    throw new Error('Unexpected axiom dependency in BarTorCert');
  }
  return { solved, certTypeTerm, certProofTerm };
}

export function installBarHochschildBridge(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('IntRing.CohomologyCert')) {
    installSpectralSequences(env);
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
    if (!env.tryGetDeclExact(`${spec.ns}.HochschildCert`)) {
      installBarHochschildDefsWithCallback(spec.ns, spec, (shortName, ty, body) => {
        defCore(`${spec.ns}.${shortName}`, ty, body);
      });
    }
  }

  if (!env.tryGetDeclExact('BarHH.f2_etale_hh1_zero_cert')) {
    const f2Etale = buildEtaleProductAlgebra(F2FieldDomain);
    for (const [deg, tag] of [
      [0, 'BarHH.f2_etale_hh0_rank2_cert'],
      [1, 'BarHH.f2_etale_hh1_zero_cert'],
      [2, 'BarHH.f2_etale_hh2_zero_cert'],
    ] as const) {
      const hh = computeHochschildHomology(f2Etale, deg);
      const cert = buildHochschildCertWitnessTerm(F2FieldReifySpec, hh);
      thmCore(tag, cert.certTypeTerm, cert.certProofTerm);
    }

    const f2Dual = buildDualNumbersAlgebra(F2FieldDomain);
    for (const deg of [1, 2, 3] as const) {
      const hh = computeHochschildHomology(f2Dual, deg);
      const cert = buildHochschildCertWitnessTerm(F2FieldReifySpec, hh);
      thmCore(`BarHH.f2_dual_hh${deg}_rank2_cert`, cert.certTypeTerm, cert.certProofTerm);
    }

    const qDual = buildDualNumbersAlgebra(RatField);
    for (const deg of [1] as const) {
      const hh = computeHochschildHomology(qDual, deg);
      const cert = buildHochschildCertWitnessTerm(RatFieldReifySpec, hh);
      thmCore(`BarHH.q_dual_hh${deg}_rank1_cert`, cert.certTypeTerm, cert.certProofTerm);
    }

    const zDual = buildDualNumbersAlgebra(IntRing);
    const zDualHH1 = computeHochschildHomology(zDual, 1);
    const zDualCert1 = buildHochschildCertWitnessTerm(IntReifySpec, zDualHH1);
    thmCore('BarHH.z_dual_hh1_two_torsion_cert', zDualCert1.certTypeTerm, zDualCert1.certProofTerm);

    const zC2 = buildCyclic2GroupAlgebra(IntRing);
    const trivZ = buildRank1ModulePair(IntRing, 1n);
    const tor1C2 = computeBarTor(zC2, trivZ.right, trivZ.left, 1);
    const tor1C2Cert = buildBarTorCertWitnessTerm(IntReifySpec, tor1C2);
    thmCore('BarHH.z_c2_bar_tor1_torsion_cert', tor1C2Cert.certTypeTerm, tor1C2Cert.certProofTerm);

    const augF2 = buildRank1ModulePair(F2FieldDomain, 0n);
    const tor2Dual = computeBarTor(f2Dual, augF2.right, augF2.left, 2);
    const tor2DualCert = buildBarTorCertWitnessTerm(F2FieldReifySpec, tor2Dual);
    thmCore('BarHH.f2_dual_bar_tor2_rank1_cert', tor2DualCert.certTypeTerm, tor2DualCert.certProofTerm);
  }

  installBarHochschildTacticsOnly(env);
  return env;
}
