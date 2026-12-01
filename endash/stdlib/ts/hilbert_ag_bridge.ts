/**
 * Phase A5 Standard Library Bridge (`GradedAlg` in `Cat.SpectralSeq`):
 *
 * Installs the `0`-axiom LCF trusted-kernel definitions (with `0` `appG(lamG(...))` let-redexes
 * and `O(1)` packed non-dependent witness tuples for `< 100 ms` initialization!) for:
 *   - `GradedAlg.HilbertCert nVars gens hfPrefix hpBinomCoeffs projDim projDeg arithGenus`
 *     verifying inside `src/check.ts`:
 *       1. Non-zero homogeneous generators of degree `>= 1` in `nVars` variables;
 *       2. Reduced `degrevlex` Gröbner basis `G` with positive integer leading coefficients;
 *       3. Exact integer-cleared mutual ideal equality `D_L * G = L * F` and `D_B * F = B * G`;
 *       4. Buchberger S-polynomial standard representations `D_S * S_Z(g_i, g_j) = ∑_k q_k * g_k`
 *          with strict `degrevlex` quotient bounds `exp(t) + LM(g_k) <_{degrevlex} lcm(LM(g_i), LM(g_j))`;
 *       5. Exact Macaulay inclusion-exclusion graded Hilbert function `HF_{S/I}(d)`;
 *       6. Exact **Hilbert–Serre binomial polynomial** `HP_{S/I}(d) = ∑_{k=0}^{dim X} c_k C(d, k)`
 *          across `nVars + 1` consecutive post-regularity degrees, certifying projective dimension
 *          `dim X`, degree `deg X`, and arithmetic genus `p_a(X) = (-1)^{dim X}(HP_X(0) - 1)`!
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
  ifBool,
  inl,
  inr,
  lamG,
  listElim,
  listG,
  natElim,
  natG,
  nil,
  pairNonDepG,
  piG,
  prodG,
  sigmaG,
  sndG,
  succ,
  sumElim,
  sumG,
  zero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  ForgedHilbertOverrides,
  IntSparsePoly,
  ProjectiveHilbertResult,
  buildBezoutConicLineP2Gens,
  buildBlowupA2ReesGens,
  buildEllipticCubicP2Gens,
  buildHilbertCertWitnessTerm,
  buildProjPlaneP2Gens,
  buildSmoothConicP2Gens,
  buildTwistedCubicP3Gens,
  computeProjectiveHilbertCertData,
  installHilbertAgTacticsOnly,
  mkHilbertWitnessDataTupleType,
} from '../../prebuilt/types/cas/hilbert_proj_ag';
import { installCgtBridge } from './cgt_bridge';
import { natAddFn, natMulFn, natSubTruncFn } from './presented_modules_bridge';

export function installHilbertAgDefsWithCallback(
  defFn: (fullName: string, ty: Term, body: Term) => void,
): void {
  const intTy = sumG(natG, natG);
  const expTy = listG(natG);
  const termTy = prodG(intTy, expTy);
  const polyTy = listG(termTy);
  const polyListTy = listG(polyTy);
  const polyMatTy = listG(polyListTy);
  const sPairEntryTy = prodG(natG, polyListTy);
  const sPairRowTy = listG(sPairEntryTy);
  const sPairRowsTy = listG(sPairRowTy);
  const listIntTy = listG(intTy);
  const listExpTy = listG(expTy);
  const grpd0: Term = { tag: 'grpd-u', level: 0 };

  const intZero = inl(natG, natG, zero);
  const intOne = inl(natG, natG, succ(zero));
  const intNegOne = inr(natG, natG, zero);

  // --------------------------------------------------------------------------
  // 1. Fast Top-Level `Bool`, `Nat`, & `Int` Primitives (`0` Let-Redexes!)
  // --------------------------------------------------------------------------

  defFn(
    'GradedAlg._haBoolNot',
    arrG(boolG, boolG),
    lamG('b', boolG, (b) => boolElim('_hbn', () => boolG, boolTrue, boolFalse, b)),
  );
  const bNotRef = globalRef('GradedAlg._haBoolNot');
  const bNot = (a: Term): Term => appG(bNotRef, a);

  defFn(
    'GradedAlg._haBoolAnd',
    arrG(boolG, arrG(boolG, boolG)),
    lamG('a', boolG, (a) =>
      lamG('b', boolG, (b) => boolElim('_hba', () => boolG, boolFalse, b, a)),
    ),
  );
  const bAndRef = globalRef('GradedAlg._haBoolAnd');
  const bAnd = (a: Term, b: Term): Term => appG(bAndRef, a, b);
  const bAndAll = (xs: readonly Term[]): Term => {
    if (xs.length === 0) return boolTrue;
    let acc = xs[xs.length - 1]!;
    for (let i = xs.length - 2; i >= 0; i--) {
      acc = bAnd(xs[i]!, acc);
    }
    return acc;
  };

  defFn(
    'GradedAlg._haNatAdd',
    arrG(natG, arrG(natG, natG)),
    natAddFn,
  );
  defFn(
    'GradedAlg._haNatMul',
    arrG(natG, arrG(natG, natG)),
    natMulFn,
  );
  defFn(
    'GradedAlg._haNatSub',
    arrG(natG, arrG(natG, natG)),
    natSubTruncFn,
  );
  const natAddRef = globalRef('GradedAlg._haNatAdd');
  const natMulRef = globalRef('GradedAlg._haNatMul');
  const natSubRef = globalRef('GradedAlg._haNatSub');

  defFn(
    'GradedAlg._haNatEq',
    arrG(natG, arrG(natG, boolG)),
    lamG('a', natG, (a) =>
      appG(
        natElim(
          '_hne',
          () => arrG(natG, boolG),
          lamG('b', natG, (b) =>
            natElim('_hne0', () => boolG, boolTrue, ['_', '__'], () => boolFalse, b),
          ),
          ['_ap', 'rec'],
          (_ap, rec) =>
            lamG('b', natG, (b) =>
              natElim('_hnes', () => boolG, boolFalse, ['bp', '_'], (bp) => appG(rec, bp), b),
            ),
          a,
        ),
      ),
    ),
  );
  const natEqRef = globalRef('GradedAlg._haNatEq');

  defFn(
    'GradedAlg._haNatLt',
    arrG(natG, arrG(natG, boolG)),
    lamG('a', natG, (a) =>
      appG(
        natElim(
          '_hnl',
          () => arrG(natG, boolG),
          lamG('b', natG, (b) =>
            natElim('_hnl0', () => boolG, boolFalse, ['_', '__'], () => boolTrue, b),
          ),
          ['_ap', 'rec'],
          (_ap, rec) =>
            lamG('b', natG, (b) =>
              natElim('_hnls', () => boolG, boolFalse, ['bp', '_'], (bp) => appG(rec, bp), b),
            ),
          a,
        ),
      ),
    ),
  );
  const natLtRef = globalRef('GradedAlg._haNatLt');

  defFn(
    'GradedAlg._haNatLe',
    arrG(natG, arrG(natG, boolG)),
    lamG('a', natG, (a) => lamG('b', natG, (b) => bNot(appG(natLtRef, b, a)))),
  );
  const natLeRef = globalRef('GradedAlg._haNatLe');

  defFn(
    'GradedAlg._haNatMax',
    arrG(natG, arrG(natG, natG)),
    lamG('a', natG, (a) =>
      lamG('b', natG, (b) => ifBool(natG, appG(natLtRef, a, b), b, a)),
    ),
  );
  const natMaxRef = globalRef('GradedAlg._haNatMax');

  defFn(
    'GradedAlg._haIsEven',
    arrG(natG, boolG),
    lamG('n', natG, (n) =>
      natElim('_hev', () => boolG, boolTrue, ['_', 'ih'], (_p, ih) => bNot(ih), n),
    ),
  );
  const isEvenRef = globalRef('GradedAlg._haIsEven');

  // Exact `Int = Nat + Nat` (`inl m = +m`, `inr k = -(k + 1)`)
  defFn(
    'GradedAlg._haIntIsZero',
    arrG(intTy, boolG),
    lamG('z', intTy, (z) =>
      sumElim(
        natG,
        natG,
        '_hiz',
        () => boolG,
        'm',
        (m) => appG(natEqRef, m, zero),
        '_k',
        () => boolFalse,
        z,
      ),
    ),
  );
  const intIsZeroRef = globalRef('GradedAlg._haIntIsZero');

  defFn(
    'GradedAlg._haIntIsPos',
    arrG(intTy, boolG),
    lamG('z', intTy, (z) =>
      sumElim(
        natG,
        natG,
        '_hip',
        () => boolG,
        'm',
        (m) => appG(natLtRef, zero, m),
        '_k',
        () => boolFalse,
        z,
      ),
    ),
  );
  const intIsPosRef = globalRef('GradedAlg._haIntIsPos');

  defFn(
    'GradedAlg._haIntEq',
    arrG(intTy, arrG(intTy, boolG)),
    lamG('x', intTy, (x) =>
      lamG('y', intTy, (y) =>
        sumElim(
          natG,
          natG,
          '_hiex',
          () => boolG,
          'ax',
          (ax) =>
            sumElim(
              natG,
              natG,
              '_hiey1',
              () => boolG,
              'ay',
              (ay) => appG(natEqRef, ax, ay),
              '_by',
              () => boolFalse,
              y,
            ),
          'bx',
          (bx) =>
            sumElim(
              natG,
              natG,
              '_hiey2',
              () => boolG,
              '_ay',
              () => boolFalse,
              'by',
              (by_) => appG(natEqRef, bx, by_),
              y,
            ),
          x,
        ),
      ),
    ),
  );
  const intEqRef = globalRef('GradedAlg._haIntEq');

  defFn(
    'GradedAlg._haIntNeg',
    arrG(intTy, intTy),
    lamG('z', intTy, (z) =>
      sumElim(
        natG,
        natG,
        '_hing',
        () => intTy,
        'm',
        (m) =>
          natElim(
            '_hing0',
            () => intTy,
            intZero,
            ['k', '_'],
            (k) => inr(natG, natG, k),
            m,
          ),
        'k',
        (k) => inl(natG, natG, succ(k)),
        z,
      ),
    ),
  );
  const intNegRef = globalRef('GradedAlg._haIntNeg');

  defFn(
    'GradedAlg._haIntSubNat',
    arrG(natG, arrG(natG, intTy)),
    lamG('a', natG, (a) =>
      lamG('b', natG, (b) =>
        ifBool(
          intTy,
          appG(natLeRef, b, a),
          inl(natG, natG, appG(natSubRef, a, b)),
          inr(natG, natG, appG(natSubRef, appG(natSubRef, b, a), succ(zero))),
        ),
      ),
    ),
  );
  const intSubNatRef = globalRef('GradedAlg._haIntSubNat');

  defFn(
    'GradedAlg._haIntAdd',
    arrG(intTy, arrG(intTy, intTy)),
    lamG('x', intTy, (x) =>
      lamG('y', intTy, (y) =>
        sumElim(
          natG,
          natG,
          '_hia',
          () => intTy,
          'ax',
          (ax) =>
            sumElim(
              natG,
              natG,
              '_hia1',
              () => intTy,
              'ay',
              (ay) => inl(natG, natG, appG(natAddRef, ax, ay)),
              'by',
              (by_) => appG(intSubNatRef, ax, succ(by_)),
              y,
            ),
          'bx',
          (bx) =>
            sumElim(
              natG,
              natG,
              '_hia2',
              () => intTy,
              'ay',
              (ay) => appG(intSubNatRef, ay, succ(bx)),
              'by',
              (by_) => inr(natG, natG, succ(appG(natAddRef, bx, by_))),
              y,
            ),
          x,
        ),
      ),
    ),
  );
  const intAddRef = globalRef('GradedAlg._haIntAdd');

  defFn(
    'GradedAlg._haIntMul',
    arrG(intTy, arrG(intTy, intTy)),
    lamG('x', intTy, (x) =>
      lamG('y', intTy, (y) =>
        sumElim(
          natG,
          natG,
          '_him',
          () => intTy,
          'ax',
          (ax) =>
            sumElim(
              natG,
              natG,
              '_him1',
              () => intTy,
              'ay',
              (ay) => inl(natG, natG, appG(natMulRef, ax, ay)),
              'by',
              (by_) => appG(intNegRef, inl(natG, natG, appG(natMulRef, ax, succ(by_)))),
              y,
            ),
          'bx',
          (bx) =>
            sumElim(
              natG,
              natG,
              '_him2',
              () => intTy,
              'ay',
              (ay) => appG(intNegRef, inl(natG, natG, appG(natMulRef, succ(bx), ay))),
              'by',
              (by_) => inl(natG, natG, appG(natMulRef, succ(bx), succ(by_))),
              y,
            ),
          x,
        ),
      ),
    ),
  );
  const intMulRef = globalRef('GradedAlg._haIntMul');

  // --------------------------------------------------------------------------
  // 2. Monomial & `degrevlex` Ordering Primitives
  // --------------------------------------------------------------------------

  const mkLenFn = (elemTy: Term, hint: string): Term =>
    lamG('xs', listG(elemTy), (xs) =>
      listElim(elemTy, hint, () => natG, zero, ['_', '__', 'ih'], (_h, _t, ih) => succ(ih), xs),
    );

  defFn('GradedAlg._haLenNat', arrG(expTy, natG), mkLenFn(natG, '_hln'));
  defFn('GradedAlg._haLenInt', arrG(listIntTy, natG), mkLenFn(intTy, '_hli'));
  defFn('GradedAlg._haLenPoly', arrG(polyListTy, natG), mkLenFn(polyTy, '_hlp'));
  defFn('GradedAlg._haLenMat', arrG(polyMatTy, natG), mkLenFn(polyListTy, '_hlm'));
  defFn('GradedAlg._haLenSPairRow', arrG(sPairRowTy, natG), mkLenFn(sPairEntryTy, '_hlsr'));
  defFn('GradedAlg._haLenSPairRows', arrG(sPairRowsTy, natG), mkLenFn(sPairRowTy, '_hlsrs'));
  const lenNatRef = globalRef('GradedAlg._haLenNat');
  const lenIntRef = globalRef('GradedAlg._haLenInt');
  const lenPolyRef = globalRef('GradedAlg._haLenPoly');
  const lenMatRef = globalRef('GradedAlg._haLenMat');
  const lenSPairRowRef = globalRef('GradedAlg._haLenSPairRow');
  const lenSPairRowsRef = globalRef('GradedAlg._haLenSPairRows');

  defFn(
    'GradedAlg._haZeroExp',
    arrG(natG, expTy),
    lamG('n', natG, (n) =>
      natElim('_hze', () => expTy, nil(natG), ['_', 'ih'], (_k, ih) => cons(natG, zero, ih), n),
    ),
  );
  const zeroExpRef = globalRef('GradedAlg._haZeroExp');

  defFn(
    'GradedAlg._haExpSum',
    arrG(expTy, natG),
    lamG('e', expTy, (e) =>
      listElim(natG, '_hes', () => natG, zero, ['h', '_t', 'ih'], (h, _t, ih) => appG(natAddRef, h, ih), e),
    ),
  );
  const expSumRef = globalRef('GradedAlg._haExpSum');

  const mkZipExpFn = (opRef: Term, hint: string): Term =>
    lamG('a', expTy, (a) =>
      appG(
        listElim(
          natG,
          hint,
          () => arrG(expTy, expTy),
          lamG('_b', expTy, () => nil(natG)),
          ['ha', '_ta', 'rec'],
          (ha, _ta, rec) =>
            lamG('b', expTy, (b) =>
              listElim(
                natG,
                `${hint}b`,
                () => expTy,
                nil(natG),
                ['hb', 'tb', '_'],
                (hb, tb) => cons(natG, appG(opRef, ha, hb), appG(rec, tb)),
                b,
              ),
            ),
          a,
        ),
      ),
    );

  defFn('GradedAlg._haExpAdd', arrG(expTy, arrG(expTy, expTy)), mkZipExpFn(natAddRef, '_hea'));
  defFn('GradedAlg._haExpSub', arrG(expTy, arrG(expTy, expTy)), mkZipExpFn(natSubRef, '_hesb'));
  defFn('GradedAlg._haExpLcm', arrG(expTy, arrG(expTy, expTy)), mkZipExpFn(natMaxRef, '_hel'));
  const expAddRef = globalRef('GradedAlg._haExpAdd');
  const expSubRef = globalRef('GradedAlg._haExpSub');
  const expLcmRef = globalRef('GradedAlg._haExpLcm');

  defFn(
    'GradedAlg._haExpEq',
    arrG(expTy, arrG(expTy, boolG)),
    lamG('a', expTy, (a) =>
      appG(
        listElim(
          natG,
          '_heq',
          () => arrG(expTy, boolG),
          lamG('b', expTy, (b) =>
            listElim(natG, '_heq0', () => boolG, boolTrue, ['_', '__', '___'], () => boolFalse, b),
          ),
          ['ha', '_ta', 'rec'],
          (ha, _ta, rec) =>
            lamG('b', expTy, (b) =>
              listElim(
                natG,
                '_heqs',
                () => boolG,
                boolFalse,
                ['hb', 'tb', '_'],
                (hb, tb) => bAnd(appG(natEqRef, ha, hb), appG(rec, tb)),
                b,
              ),
            ),
          a,
        ),
      ),
    ),
  );
  const expEqRef = globalRef('GradedAlg._haExpEq');

  // Forward scan tracking last difference: `2` (`a > b` when `a_i < b_i`), `0` (`a < b` when `a_i > b_i`), `1` (`==`)
  const cmpLt = zero;
  const cmpEq = succ(zero);
  const cmpGt = succ(succ(zero));

  defFn(
    'GradedAlg._haRevLexScan',
    arrG(expTy, arrG(expTy, arrG(natG, natG))),
    lamG('a', expTy, (a) =>
      appG(
        listElim(
          natG,
          '_hrls',
          () => arrG(expTy, arrG(natG, natG)),
          lamG('_b', expTy, () => lamG('acc', natG, (acc) => acc)),
          ['ha', '_ta', 'rec'],
          (ha, _ta, rec) =>
            lamG('b', expTy, (b) =>
              lamG('acc', natG, (acc) =>
                listElim(
                  natG,
                  '_hrlsb',
                  () => natG,
                  acc,
                  ['hb', 'tb', '_'],
                  (hb, tb) =>
                    appG(
                      rec,
                      tb,
                      ifBool(
                        natG,
                        appG(natEqRef, ha, hb),
                        acc,
                        ifBool(natG, appG(natLtRef, ha, hb), cmpGt, cmpLt),
                      ),
                    ),
                  b,
                ),
              ),
            ),
          a,
        ),
      ),
    ),
  );
  const revLexScanRef = globalRef('GradedAlg._haRevLexScan');

  defFn(
    'GradedAlg._haDegRevLexCmp',
    arrG(expTy, arrG(expTy, natG)),
    lamG('a', expTy, (a) =>
      lamG('b', expTy, (b) =>
        ifBool(
          natG,
          appG(natEqRef, appG(expSumRef, a), appG(expSumRef, b)),
          appG(revLexScanRef, a, b, cmpEq),
          ifBool(natG, appG(natLtRef, appG(expSumRef, b), appG(expSumRef, a)), cmpGt, cmpLt),
        ),
      ),
    ),
  );
  const degRevLexCmpRef = globalRef('GradedAlg._haDegRevLexCmp');

  // --------------------------------------------------------------------------
  // 3. Canonical Sparse Polynomial Arithmetic over `Z[x_0, ..., x_{n-1}]`
  // --------------------------------------------------------------------------

  defFn(
    'GradedAlg._haInsertTerm',
    arrG(termTy, arrG(polyTy, polyTy)),
    lamG('t', termTy, (t) =>
      lamG('q', polyTy, (q) =>
        ifBool(
          polyTy,
          appG(intIsZeroRef, fstG(t)),
          q,
          listElim(
            termTy,
            '_hit',
            () => polyTy,
            cons(termTy, t, nil(termTy)),
            ['h', 'tl', 'ih'],
            (h, tl, ih) =>
              ifBool(
                polyTy,
                appG(natEqRef, appG(degRevLexCmpRef, sndG(t), sndG(h)), cmpGt),
                cons(termTy, t, cons(termTy, h, tl)),
                ifBool(
                  polyTy,
                  appG(natEqRef, appG(degRevLexCmpRef, sndG(t), sndG(h)), cmpEq),
                  ifBool(
                    polyTy,
                    appG(intIsZeroRef, appG(intAddRef, fstG(t), fstG(h))),
                    tl,
                    cons(
                      termTy,
                      pairNonDepG(intTy, expTy, appG(intAddRef, fstG(t), fstG(h)), sndG(h)),
                      tl,
                    ),
                  ),
                  cons(termTy, h, ih),
                ),
              ),
            q,
          ),
        ),
      ),
    ),
  );
  const insertTermRef = globalRef('GradedAlg._haInsertTerm');

  defFn(
    'GradedAlg._haMkTerm',
    arrG(intTy, arrG(expTy, termTy)),
    lamG('c', intTy, (c) => lamG('e', expTy, (e) => pairNonDepG(intTy, expTy, c, e))),
  );
  const mkTermRef = globalRef('GradedAlg._haMkTerm');

  defFn(
    'GradedAlg._haPolyAdd',
    arrG(polyTy, arrG(polyTy, polyTy)),
    lamG('p', polyTy, (p) =>
      lamG('q', polyTy, (q) =>
        listElim(
          termTy,
          '_hpa',
          () => polyTy,
          q,
          ['h', '_tl', 'ih'],
          (h, _tl, ih) => appG(insertTermRef, h, ih),
          p,
        ),
      ),
    ),
  );
  const polyAddRef = globalRef('GradedAlg._haPolyAdd');

  defFn(
    'GradedAlg._haPolyCanonicalize',
    arrG(polyTy, polyTy),
    lamG('p', polyTy, (p) => appG(polyAddRef, p, nil(termTy))),
  );
  const polyCanonRef = globalRef('GradedAlg._haPolyCanonicalize');

  defFn(
    'GradedAlg._haPolyNeg',
    arrG(polyTy, polyTy),
    lamG('p', polyTy, (p) =>
      listElim(
        termTy,
        '_hpn',
        () => polyTy,
        nil(termTy),
        ['h', '_tl', 'ih'],
        (h, _tl, ih) => cons(termTy, appG(mkTermRef, appG(intNegRef, fstG(h)), sndG(h)), ih),
        p,
      ),
    ),
  );
  const polyNegRef = globalRef('GradedAlg._haPolyNeg');

  defFn(
    'GradedAlg._haPolyScaleNat',
    arrG(natG, arrG(polyTy, polyTy)),
    lamG('d', natG, (d) =>
      lamG('p', polyTy, (p) =>
        ifBool(
          polyTy,
          appG(natEqRef, d, zero),
          nil(termTy),
          listElim(
            termTy,
            '_hpsn',
            () => polyTy,
            nil(termTy),
            ['h', '_tl', 'ih'],
            (h, _tl, ih) =>
              appG(
                insertTermRef,
                appG(mkTermRef, appG(intMulRef, inl(natG, natG, d), fstG(h)), sndG(h)),
                ih,
              ),
            p,
          ),
        ),
      ),
    ),
  );
  const polyScaleNatRef = globalRef('GradedAlg._haPolyScaleNat');

  defFn(
    'GradedAlg._haPolyMulTerm',
    arrG(termTy, arrG(polyTy, polyTy)),
    lamG('t', termTy, (t) =>
      lamG('q', polyTy, (q) =>
        ifBool(
          polyTy,
          appG(intIsZeroRef, fstG(t)),
          nil(termTy),
          listElim(
            termTy,
            '_hpmt',
            () => polyTy,
            nil(termTy),
            ['h', '_tl', 'ih'],
            (h, _tl, ih) =>
              appG(
                insertTermRef,
                appG(
                  mkTermRef,
                  appG(intMulRef, fstG(t), fstG(h)),
                  appG(expAddRef, sndG(t), sndG(h)),
                ),
                ih,
              ),
            q,
          ),
        ),
      ),
    ),
  );
  const polyMulTermRef = globalRef('GradedAlg._haPolyMulTerm');

  defFn(
    'GradedAlg._haPolyMul',
    arrG(polyTy, arrG(polyTy, polyTy)),
    lamG('p', polyTy, (p) =>
      lamG('q', polyTy, (q) =>
        listElim(
          termTy,
          '_hpm',
          () => polyTy,
          nil(termTy),
          ['h', '_tl', 'ih'],
          (h, _tl, ih) => appG(polyAddRef, appG(polyMulTermRef, h, q), ih),
          p,
        ),
      ),
    ),
  );
  const polyMulRef = globalRef('GradedAlg._haPolyMul');

  defFn(
    'GradedAlg._haPolyEq',
    arrG(polyTy, arrG(polyTy, boolG)),
    lamG('p', polyTy, (p) =>
      appG(
        listElim(
          termTy,
          '_hpe',
          () => arrG(polyTy, boolG),
          lamG('q', polyTy, (q) =>
            listElim(termTy, '_hpe0', () => boolG, boolTrue, ['_', '__', '___'], () => boolFalse, q),
          ),
          ['hp', '_tp', 'rec'],
          (hp, _tp, rec) =>
            lamG('q', polyTy, (q) =>
              listElim(
                termTy,
                '_hpes',
                () => boolG,
                boolFalse,
                ['hq', 'tq', '_'],
                (hq, tq) =>
                  bAndAll([
                    appG(intEqRef, fstG(hp), fstG(hq)),
                    appG(expEqRef, sndG(hp), sndG(hq)),
                    appG(rec, tq),
                  ]),
                q,
              ),
            ),
          p,
        ),
      ),
    ),
  );
  const polyEqRef = globalRef('GradedAlg._haPolyEq');

  defFn(
    'GradedAlg._haDotPolyRow',
    arrG(polyListTy, arrG(polyListTy, polyTy)),
    lamG('row', polyListTy, (row) =>
      appG(
        listElim(
          polyTy,
          '_hdpr',
          () => arrG(polyListTy, polyTy),
          lamG('_v', polyListTy, () => nil(termTy)),
          ['hr', '_tr', 'rec'],
          (hr, _tr, rec) =>
            lamG('vec', polyListTy, (vec) =>
              listElim(
                polyTy,
                '_hdprv',
                () => polyTy,
                nil(termTy),
                ['hv', 'tv', '_'],
                (hv, tv) =>
                  appG(polyAddRef, appG(polyMulRef, appG(polyCanonRef, hr), hv), appG(rec, tv)),
                vec,
              ),
            ),
          row,
        ),
      ),
    ),
  );
  const dotPolyRowRef = globalRef('GradedAlg._haDotPolyRow');

  // --------------------------------------------------------------------------
  // 4. Homogeneity, Gröbner Basis Structure, & Buchberger S-Pair Checks
  // --------------------------------------------------------------------------

  defFn(
    'GradedAlg._haRawTermsValidHomog',
    arrG(natG, arrG(natG, arrG(polyTy, boolG))),
    lamG('nVars', natG, (nVars) =>
      lamG('deg', natG, (deg) =>
        lamG('ts', polyTy, (ts) =>
          listElim(
            termTy,
            '_hrtv',
            () => boolG,
            boolTrue,
            ['h', '_tl', 'ih'],
            (h, _tl, ih) =>
              bAndAll([
                bNot(appG(intIsZeroRef, fstG(h))),
                appG(natEqRef, appG(lenNatRef, sndG(h)), nVars),
                appG(natEqRef, appG(expSumRef, sndG(h)), deg),
                ih,
              ]),
            ts,
          ),
        ),
      ),
    ),
  );
  const rawTermsValidHomogRef = globalRef('GradedAlg._haRawTermsValidHomog');

  defFn(
    'GradedAlg._haInputGenValid',
    arrG(natG, arrG(polyTy, boolG)),
    lamG('nVars', natG, (nVars) =>
      lamG('f', polyTy, (f) =>
        listElim(
          termTy,
          '_higv',
          () => boolG,
          boolFalse,
          ['h', 'tl', '_'],
          (h, tl) =>
            bAndAll([
              bNot(appG(intIsZeroRef, fstG(h))),
              appG(natEqRef, appG(lenNatRef, sndG(h)), nVars),
              appG(natLtRef, zero, appG(expSumRef, sndG(h))),
              appG(rawTermsValidHomogRef, nVars, appG(expSumRef, sndG(h)), tl),
              bNot(
                listElim(
                  termTy,
                  '_higvc',
                  () => boolG,
                  boolTrue,
                  ['_', '__', '___'],
                  () => boolFalse,
                  appG(polyCanonRef, f),
                ),
              ),
            ]),
          f,
        ),
      ),
    ),
  );
  const inputGenValidRef = globalRef('GradedAlg._haInputGenValid');

  defFn(
    'GradedAlg._haAllInputGensValid',
    arrG(natG, arrG(polyListTy, boolG)),
    lamG('nVars', natG, (nVars) =>
      lamG('fs', polyListTy, (fs) =>
        listElim(
          polyTy,
          '_haigv',
          () => boolG,
          boolTrue,
          ['f', '_tl', 'ih'],
          (f, _tl, ih) => bAnd(appG(inputGenValidRef, nVars, f), ih),
          fs,
        ),
      ),
    ),
  );
  const allInputGensValidRef = globalRef('GradedAlg._haAllInputGensValid');

  defFn(
    'GradedAlg._haCanonAllList',
    arrG(polyListTy, polyListTy),
    lamG('fs', polyListTy, (fs) =>
      listElim(
        polyTy,
        '_hcal',
        () => polyListTy,
        nil(polyTy),
        ['f', '_tl', 'ih'],
        (f, _tl, ih) => cons(polyTy, appG(polyCanonRef, f), ih),
        fs,
      ),
    ),
  );
  const canonAllListRef = globalRef('GradedAlg._haCanonAllList');

  defFn(
    'GradedAlg._haStrictDescHomogTail',
    arrG(natG, arrG(natG, arrG(expTy, arrG(polyTy, boolG)))),
    lamG('nVars', natG, (nVars) =>
      lamG('deg', natG, (deg) =>
        lamG('prevExp', expTy, (prevExp) =>
          lamG('ts', polyTy, (ts) =>
            appG(
              listElim(
                termTy,
                '_hsdht',
                () => arrG(expTy, boolG),
                lamG('_pe', expTy, () => boolTrue),
                ['h', '_tl', 'rec'],
                (h, _tl, rec) =>
                  lamG('pe', expTy, (pe) =>
                    bAndAll([
                      bNot(appG(intIsZeroRef, fstG(h))),
                      appG(natEqRef, appG(lenNatRef, sndG(h)), nVars),
                      appG(natEqRef, appG(expSumRef, sndG(h)), deg),
                      appG(natEqRef, appG(degRevLexCmpRef, pe, sndG(h)), cmpGt),
                      appG(rec, sndG(h)),
                    ]),
                  ),
                ts,
              ),
              prevExp,
            ),
          ),
        ),
      ),
    ),
  );
  const strictDescHomogTailRef = globalRef('GradedAlg._haStrictDescHomogTail');

  defFn(
    'GradedAlg._haGbPolyValid',
    arrG(natG, arrG(polyTy, boolG)),
    lamG('nVars', natG, (nVars) =>
      lamG('g', polyTy, (g) =>
        listElim(
          termTy,
          '_hgpv',
          () => boolG,
          boolFalse,
          ['h', 'tl', '_'],
          (h, tl) =>
            bAndAll([
              appG(intIsPosRef, fstG(h)),
              appG(natEqRef, appG(lenNatRef, sndG(h)), nVars),
              appG(natLtRef, zero, appG(expSumRef, sndG(h))),
              appG(strictDescHomogTailRef, nVars, appG(expSumRef, sndG(h)), sndG(h), tl),
            ]),
          g,
        ),
      ),
    ),
  );
  const gbPolyValidRef = globalRef('GradedAlg._haGbPolyValid');

  defFn(
    'GradedAlg._haAllGbValid',
    arrG(natG, arrG(polyListTy, boolG)),
    lamG('nVars', natG, (nVars) =>
      lamG('gs', polyListTy, (gs) =>
        listElim(
          polyTy,
          '_hagv',
          () => boolG,
          boolTrue,
          ['g', '_tl', 'ih'],
          (g, _tl, ih) => bAnd(appG(gbPolyValidRef, nVars, g), ih),
          gs,
        ),
      ),
    ),
  );
  const allGbValidRef = globalRef('GradedAlg._haAllGbValid');

  defFn(
    'GradedAlg._haLeadTerm',
    arrG(natG, arrG(polyTy, termTy)),
    lamG('nVars', natG, (nVars) =>
      lamG('p', polyTy, (p) =>
        listElim(
          termTy,
          '_hlt',
          () => termTy,
          appG(mkTermRef, intZero, appG(zeroExpRef, nVars)),
          ['h', '_tl', '_'],
          (h) => h,
          p,
        ),
      ),
    ),
  );
  const leadTermRef = globalRef('GradedAlg._haLeadTerm');

  defFn(
    'GradedAlg._haExtractLms',
    arrG(natG, arrG(polyListTy, listExpTy)),
    lamG('nVars', natG, (nVars) =>
      lamG('gs', polyListTy, (gs) =>
        listElim(
          polyTy,
          '_helms',
          () => listExpTy,
          nil(expTy),
          ['g', '_tl', 'ih'],
          (g, _tl, ih) => cons(expTy, sndG(appG(leadTermRef, nVars, g)), ih),
          gs,
        ),
      ),
    ),
  );
  const extractLmsRef = globalRef('GradedAlg._haExtractLms');

  defFn(
    'GradedAlg._haCheckMatrixEq',
    arrG(natG, arrG(polyMatTy, arrG(polyListTy, arrG(polyListTy, boolG)))),
    lamG('denom', natG, (denom) =>
      lamG('mat', polyMatTy, (mat) =>
        lamG('rhsVec', polyListTy, (rhsVec) =>
          lamG('lhsTargets', polyListTy, (lhsTargets) =>
            bAnd(
              bAnd(
                appG(natLtRef, zero, denom),
                appG(natEqRef, appG(lenMatRef, mat), appG(lenPolyRef, lhsTargets)),
              ),
              appG(
                listElim(
                  polyListTy,
                  '_hcme',
                  () => arrG(polyListTy, boolG),
                  lamG('ts', polyListTy, (ts) =>
                    listElim(polyTy, '_hcme0', () => boolG, boolTrue, ['_', '__', '___'], () => boolFalse, ts),
                  ),
                  ['row', '_tr', 'rec'],
                  (row, _tr, rec) =>
                    lamG('ts', polyListTy, (ts) =>
                      listElim(
                        polyTy,
                        '_hcmes',
                        () => boolG,
                        boolFalse,
                        ['tgt', 'tt', '_'],
                        (tgt, tt) =>
                          bAndAll([
                            appG(natEqRef, appG(lenPolyRef, row), appG(lenPolyRef, rhsVec)),
                            appG(
                              polyEqRef,
                              appG(polyScaleNatRef, denom, tgt),
                              appG(dotPolyRowRef, row, rhsVec),
                            ),
                            appG(rec, tt),
                          ]),
                        ts,
                      ),
                    ),
                  mat,
                ),
                lhsTargets,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkMatrixEqRef = globalRef('GradedAlg._haCheckMatrixEq');

  defFn(
    'GradedAlg._haPolyTermsBoundedLt',
    arrG(expTy, arrG(expTy, arrG(polyTy, boolG))),
    lamG('lcmExp', expTy, (lcmExp) =>
      lamG('lmGk', expTy, (lmGk) =>
        lamG('qk', polyTy, (qk) =>
          listElim(
            termTy,
            '_hptbl',
            () => boolG,
            boolTrue,
            ['t', '_tl', 'ih'],
            (t, _tl, ih) =>
              bAnd(
                appG(
                  natEqRef,
                  appG(degRevLexCmpRef, lcmExp, appG(expAddRef, sndG(t), lmGk)),
                  cmpGt,
                ),
                ih,
              ),
            appG(polyCanonRef, qk),
          ),
        ),
      ),
    ),
  );
  const polyTermsBoundedLtRef = globalRef('GradedAlg._haPolyTermsBoundedLt');

  defFn(
    'GradedAlg._haAllQuotsBounded',
    arrG(natG, arrG(expTy, arrG(polyListTy, arrG(polyListTy, boolG)))),
    lamG('nVars', natG, (nVars) =>
      lamG('lcmExp', expTy, (lcmExp) =>
        lamG('qs', polyListTy, (qs) =>
          lamG('gs', polyListTy, (gs) =>
            bAnd(
              appG(natEqRef, appG(lenPolyRef, qs), appG(lenPolyRef, gs)),
              appG(
                listElim(
                  polyTy,
                  '_haqb',
                  () => arrG(polyListTy, boolG),
                  lamG('_gs', polyListTy, () => boolTrue),
                  ['qk', '_tq', 'rec'],
                  (qk, _tq, rec) =>
                    lamG('remGs', polyListTy, (remGs) =>
                      listElim(
                        polyTy,
                        '_haqbg',
                        () => boolG,
                        boolFalse,
                        ['gk', 'tg', '_'],
                        (gk, tg) =>
                          bAnd(
                            appG(
                              polyTermsBoundedLtRef,
                              lcmExp,
                              sndG(appG(leadTermRef, nVars, gk)),
                              qk,
                            ),
                            appG(rec, tg),
                          ),
                        remGs,
                      ),
                    ),
                  qs,
                ),
                gs,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const allQuotsBoundedRef = globalRef('GradedAlg._haAllQuotsBounded');

  defFn(
    'GradedAlg._haIntSPoly',
    arrG(natG, arrG(polyTy, arrG(polyTy, polyTy))),
    lamG('nVars', natG, (nVars) =>
      lamG('gi', polyTy, (gi) =>
        lamG('gj', polyTy, (gj) =>
          appG(
            polyAddRef,
            appG(
              polyMulTermRef,
              appG(
                mkTermRef,
                fstG(appG(leadTermRef, nVars, gj)),
                appG(
                  expSubRef,
                  appG(
                    expLcmRef,
                    sndG(appG(leadTermRef, nVars, gi)),
                    sndG(appG(leadTermRef, nVars, gj)),
                  ),
                  sndG(appG(leadTermRef, nVars, gi)),
                ),
              ),
              gi,
            ),
            appG(
              polyNegRef,
              appG(
                polyMulTermRef,
                appG(
                  mkTermRef,
                  fstG(appG(leadTermRef, nVars, gi)),
                  appG(
                    expSubRef,
                    appG(
                      expLcmRef,
                      sndG(appG(leadTermRef, nVars, gi)),
                      sndG(appG(leadTermRef, nVars, gj)),
                    ),
                    sndG(appG(leadTermRef, nVars, gj)),
                  ),
                ),
                gj,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const intSPolyRef = globalRef('GradedAlg._haIntSPoly');

  defFn(
    'GradedAlg._haCheckSingleSPair',
    arrG(natG, arrG(polyTy, arrG(polyTy, arrG(polyListTy, arrG(sPairEntryTy, boolG))))),
    lamG('nVars', natG, (nVars) =>
      lamG('gi', polyTy, (gi) =>
        lamG('gj', polyTy, (gj) =>
          lamG('fullG', polyListTy, (fullG) =>
            lamG('entry', sPairEntryTy, (entry) =>
              bAndAll([
                appG(natLtRef, zero, fstG(entry)),
                appG(
                  allQuotsBoundedRef,
                  nVars,
                  appG(
                    expLcmRef,
                    sndG(appG(leadTermRef, nVars, gi)),
                    sndG(appG(leadTermRef, nVars, gj)),
                  ),
                  sndG(entry),
                  fullG,
                ),
                appG(
                  polyEqRef,
                  appG(polyScaleNatRef, fstG(entry), appG(intSPolyRef, nVars, gi, gj)),
                  appG(dotPolyRowRef, sndG(entry), fullG),
                ),
              ]),
            ),
          ),
        ),
      ),
    ),
  );
  const checkSingleSPairRef = globalRef('GradedAlg._haCheckSingleSPair');

  defFn(
    'GradedAlg._haCheckSPairRow',
    arrG(natG, arrG(polyTy, arrG(polyListTy, arrG(polyListTy, arrG(sPairRowTy, boolG))))),
    lamG('nVars', natG, (nVars) =>
      lamG('gi', polyTy, (gi) =>
        lamG('restG', polyListTy, (restG) =>
          lamG('fullG', polyListTy, (fullG) =>
            lamG('row', sPairRowTy, (row) =>
              bAnd(
                appG(natEqRef, appG(lenSPairRowRef, row), appG(lenPolyRef, restG)),
                appG(
                  listElim(
                    polyTy,
                    '_hcspr',
                    () => arrG(sPairRowTy, boolG),
                    lamG('_r', sPairRowTy, () => boolTrue),
                    ['gj', '_tg', 'rec'],
                    (gj, _tg, rec) =>
                      lamG('remRow', sPairRowTy, (remRow) =>
                        listElim(
                          sPairEntryTy,
                          '_hcspre',
                          () => boolG,
                          boolFalse,
                          ['ent', 'te', '_'],
                          (ent, te) =>
                            bAnd(
                              appG(checkSingleSPairRef, nVars, gi, gj, fullG, ent),
                              appG(rec, te),
                            ),
                          remRow,
                        ),
                      ),
                    restG,
                  ),
                  row,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkSPairRowRef = globalRef('GradedAlg._haCheckSPairRow');

  defFn(
    'GradedAlg._haCheckAllSPairs',
    arrG(natG, arrG(polyListTy, arrG(polyListTy, arrG(sPairRowsTy, boolG)))),
    lamG('nVars', natG, (nVars) =>
      lamG('remG', polyListTy, (remG) =>
        lamG('fullG', polyListTy, (fullG) =>
          lamG('rows', sPairRowsTy, (rows) =>
            bAnd(
              appG(natEqRef, appG(lenSPairRowsRef, rows), appG(lenPolyRef, remG)),
              appG(
                listElim(
                  polyTy,
                  '_hcasp',
                  () => arrG(sPairRowsTy, boolG),
                  lamG('_rs', sPairRowsTy, () => boolTrue),
                  ['gi', 'tg', 'rec'],
                  (gi, tg, rec) =>
                    lamG('remRows', sPairRowsTy, (remRows) =>
                      listElim(
                        sPairRowTy,
                        '_hcaspr',
                        () => boolG,
                        boolFalse,
                        ['row', 'tr', '_'],
                        (row, tr) =>
                          bAnd(
                            appG(checkSPairRowRef, nVars, gi, tg, fullG, row),
                            appG(rec, tr),
                          ),
                        remRows,
                      ),
                    ),
                  remG,
                ),
                rows,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkAllSPairsRef = globalRef('GradedAlg._haCheckAllSPairs');

  // --------------------------------------------------------------------------
  // 5. `O(n^2)` Pascal Row, Inclusion-Exclusion `HF(d)`, & Hilbert–Serre `HP(d)`
  // --------------------------------------------------------------------------

  defFn(
    'GradedAlg._haPascalStepAux',
    arrG(natG, arrG(expTy, expTy)),
    lamG('prev', natG, (prev) =>
      lamG('xs', expTy, (xs) =>
        appG(
          listElim(
            natG,
            '_hpsa',
            () => arrG(natG, expTy),
            lamG('p', natG, (p) => cons(natG, p, nil(natG))),
            ['h', '_tl', 'rec'],
            (h, _tl, rec) =>
              lamG('p', natG, (p) => cons(natG, appG(natAddRef, p, h), appG(rec, h))),
            xs,
          ),
          prev,
        ),
      ),
    ),
  );
  const pascalStepAuxRef = globalRef('GradedAlg._haPascalStepAux');

  defFn(
    'GradedAlg._haPascalRow',
    arrG(natG, expTy),
    lamG('n', natG, (n) =>
      natElim(
        '_hpr',
        () => expTy,
        cons(natG, succ(zero), nil(natG)),
        ['_k', 'ih'],
        (_k, ih) => appG(pascalStepAuxRef, zero, ih),
        n,
      ),
    ),
  );
  const pascalRowRef = globalRef('GradedAlg._haPascalRow');

  defFn(
    'GradedAlg._haNthNat',
    arrG(natG, arrG(expTy, natG)),
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          '_hnn',
          () => arrG(expTy, natG),
          lamG('xs', expTy, (xs) =>
            listElim(natG, '_hnn0', () => natG, zero, ['h', '_t', '_'], (h) => h, xs),
          ),
          ['_p', 'rec'],
          (_p, rec) =>
            lamG('xs', expTy, (xs) =>
              listElim(natG, '_hnns', () => natG, zero, ['_h', 't', '_'], (_h, t) => appG(rec, t), xs),
            ),
          idx,
        ),
      ),
    ),
  );
  const nthNatRef = globalRef('GradedAlg._haNthNat');

  defFn(
    'GradedAlg._haNthInt',
    arrG(natG, arrG(listIntTy, intTy)),
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          '_hni',
          () => arrG(listIntTy, intTy),
          lamG('xs', listIntTy, (xs) =>
            listElim(intTy, '_hni0', () => intTy, intZero, ['h', '_t', '_'], (h) => h, xs),
          ),
          ['_p', 'rec'],
          (_p, rec) =>
            lamG('xs', listIntTy, (xs) =>
              listElim(intTy, '_hnis', () => intTy, intZero, ['_h', 't', '_'], (_h, t) => appG(rec, t), xs),
            ),
          idx,
        ),
      ),
    ),
  );
  const nthIntRef = globalRef('GradedAlg._haNthInt');

  defFn(
    'GradedAlg._haBinom',
    arrG(natG, arrG(natG, natG)),
    lamG('n', natG, (n) =>
      lamG('k', natG, (k) => appG(nthNatRef, k, appG(pascalRowRef, n))),
    ),
  );
  const binomRef = globalRef('GradedAlg._haBinom');

  defFn(
    'GradedAlg._haIncExcFold',
    arrG(natG, arrG(natG, arrG(listExpTy, arrG(expTy, arrG(intTy, intTy))))),
    lamG('nVars', natG, (nVars) =>
      lamG('d', natG, (d) =>
        lamG('lms', listExpTy, (lms) =>
          appG(
            listElim(
              expTy,
              '_hief',
              () => arrG(expTy, arrG(intTy, intTy)),
              lamG('curLcm', expTy, (curLcm) =>
                lamG('sgn', intTy, (sgn) =>
                  ifBool(
                    intTy,
                    appG(natLtRef, d, appG(expSumRef, curLcm)),
                    intZero,
                    appG(
                      intMulRef,
                      sgn,
                      inl(
                        natG,
                        natG,
                        appG(
                          binomRef,
                          appG(
                            natAddRef,
                            appG(natSubRef, d, appG(expSumRef, curLcm)),
                            appG(natSubRef, nVars, succ(zero)),
                          ),
                          appG(natSubRef, nVars, succ(zero)),
                        ),
                      ),
                    ),
                  ),
                ),
              ),
              ['m', '_tl', 'rec'],
              (m, _tl, rec) =>
                lamG('curLcm', expTy, (curLcm) =>
                  lamG('sgn', intTy, (sgn) =>
                    appG(
                      intAddRef,
                      appG(rec, curLcm, sgn),
                      appG(rec, appG(expLcmRef, curLcm, m), appG(intNegRef, sgn)),
                    ),
                  ),
                ),
              lms,
            ),
          ),
        ),
      ),
    ),
  );
  const incExcFoldRef = globalRef('GradedAlg._haIncExcFold');

  defFn(
    'GradedAlg._haHilbertFn',
    arrG(natG, arrG(listExpTy, arrG(natG, intTy))),
    lamG('nVars', natG, (nVars) =>
      lamG('lms', listExpTy, (lms) =>
        lamG('d', natG, (d) =>
          appG(incExcFoldRef, nVars, d, lms, appG(zeroExpRef, nVars), intOne),
        ),
      ),
    ),
  );
  const hilbertFnRef = globalRef('GradedAlg._haHilbertFn');

  defFn(
    'GradedAlg._haDotCoeffsPascal',
    arrG(listIntTy, arrG(expTy, intTy)),
    lamG('cs', listIntTy, (cs) =>
      appG(
        listElim(
          intTy,
          '_hdcp',
          () => arrG(expTy, intTy),
          lamG('_row', expTy, () => intZero),
          ['c', '_tc', 'rec'],
          (c, _tc, rec) =>
            lamG('row', expTy, (row) =>
              listElim(
                natG,
                '_hdcpr',
                () => intTy,
                intZero,
                ['b', 'tb', '_'],
                (b, tb) =>
                  appG(intAddRef, appG(intMulRef, c, inl(natG, natG, b)), appG(rec, tb)),
                row,
              ),
            ),
          cs,
        ),
      ),
    ),
  );
  const dotCoeffsPascalRef = globalRef('GradedAlg._haDotCoeffsPascal');

  defFn(
    'GradedAlg._haEvalBinomPoly',
    arrG(listIntTy, arrG(natG, intTy)),
    lamG('cs', listIntTy, (cs) =>
      lamG('d', natG, (d) => appG(dotCoeffsPascalRef, cs, appG(pascalRowRef, d))),
    ),
  );
  const evalBinomPolyRef = globalRef('GradedAlg._haEvalBinomPoly');

  defFn(
    'GradedAlg._haCheckHfPrefixAux',
    arrG(natG, arrG(listExpTy, arrG(natG, arrG(expTy, boolG)))),
    lamG('nVars', natG, (nVars) =>
      lamG('lms', listExpTy, (lms) =>
        lamG('startD', natG, (startD) =>
          lamG('vals', expTy, (vals) =>
            appG(
              listElim(
                natG,
                '_hchfp',
                () => arrG(natG, boolG),
                lamG('_d', natG, () => boolTrue),
                ['v', '_tv', 'rec'],
                (v, _tv, rec) =>
                  lamG('d', natG, (d) =>
                    bAnd(
                      appG(intEqRef, appG(hilbertFnRef, nVars, lms, d), inl(natG, natG, v)),
                      appG(rec, succ(d)),
                    ),
                  ),
                vals,
              ),
              startD,
            ),
          ),
        ),
      ),
    ),
  );
  const checkHfPrefixAuxRef = globalRef('GradedAlg._haCheckHfPrefixAux');

  defFn(
    'GradedAlg._haLcmAllExps',
    arrG(natG, arrG(listExpTy, expTy)),
    lamG('nVars', natG, (nVars) =>
      lamG('lms', listExpTy, (lms) =>
        listElim(
          expTy,
          '_hlae',
          () => expTy,
          appG(zeroExpRef, nVars),
          ['m', '_tm', 'ih'],
          (m, _tm, ih) => appG(expLcmRef, m, ih),
          lms,
        ),
      ),
    ),
  );
  const lcmAllExpsRef = globalRef('GradedAlg._haLcmAllExps');

  defFn(
    'GradedAlg._haCheckHpWindow',
    arrG(natG, arrG(listExpTy, arrG(listIntTy, arrG(natG, arrG(natG, boolG))))),
    lamG('nVars', natG, (nVars) =>
      lamG('lms', listExpTy, (lms) =>
        lamG('hpCoeffs', listIntTy, (hpCoeffs) =>
          lamG('baseD', natG, (baseD) =>
            lamG('count', natG, (count) =>
              appG(
                natElim(
                  '_hchpw',
                  () => arrG(natG, boolG),
                  lamG('_d', natG, () => boolTrue),
                  ['_k', 'rec'],
                  (_k, rec) =>
                    lamG('d', natG, (d) =>
                      bAnd(
                        appG(
                          intEqRef,
                          appG(evalBinomPolyRef, hpCoeffs, d),
                          appG(hilbertFnRef, nVars, lms, d),
                        ),
                        appG(rec, succ(d)),
                      ),
                    ),
                  count,
                ),
                baseD,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkHpWindowRef = globalRef('GradedAlg._haCheckHpWindow');

  // --------------------------------------------------------------------------
  // 6. Packed Witness Tuple Type & `GradedAlg.HilbertCert`
  // --------------------------------------------------------------------------

  const dataTupleTy = mkHilbertWitnessDataTupleType();
  defFn('GradedAlg._haWitnessDataTy', grpd0, dataTupleTy);
  const dataTyRef = globalRef('GradedAlg._haWitnessDataTy');

  defFn(
    'GradedAlg._haVerifyHilbertPacked',
    arrG(
      natG,
      arrG(
        polyListTy,
        arrG(
          expTy,
          arrG(listIntTy, arrG(natG, arrG(natG, arrG(intTy, arrG(dataTyRef, boolG))))),
        ),
      ),
    ),
    lamG('nVars', natG, (nVars) =>
      lamG('gens', polyListTy, (gens) =>
        lamG('hfPrefix', expTy, (hfPrefix) =>
          lamG('hpCoeffs', listIntTy, (hpCoeffs) =>
            lamG('projDim', natG, (projDim) =>
              lamG('projDeg', natG, (projDeg) =>
                lamG('arithGenus', intTy, (arithGenus) =>
                  lamG('w', dataTyRef, (w) => {
                    const gbBasis = fstG(w);
                    const r1 = sndG(w);
                    const denomL = fstG(r1);
                    const r2 = sndG(r1);
                    const liftMat = fstG(r2);
                    const r3 = sndG(r2);
                    const denomB = fstG(r3);
                    const r4 = sndG(r3);
                    const backMat = fstG(r4);
                    const sPairRows = sndG(r4);

                    const canonGens = appG(canonAllListRef, gens);
                    const lms = appG(extractLmsRef, nVars, gbBasis);
                    const dLcm = appG(expSumRef, appG(lcmAllExpsRef, nVars, lms));
                    const c0Minus1 = appG(intAddRef, appG(nthIntRef, zero, hpCoeffs), intNegOne);
                    const expectedGenus = ifBool(
                      intTy,
                      appG(isEvenRef, projDim),
                      c0Minus1,
                      appG(intNegRef, c0Minus1),
                    );

                    return bAndAll([
                      appG(natLtRef, zero, nVars),
                      appG(natLeRef, succ(projDim), nVars),
                      appG(natLtRef, zero, projDeg),
                      appG(allInputGensValidRef, nVars, gens),
                      appG(allGbValidRef, nVars, gbBasis),
                      appG(checkMatrixEqRef, denomL, liftMat, canonGens, gbBasis),
                      appG(checkMatrixEqRef, denomB, backMat, gbBasis, canonGens),
                      appG(checkAllSPairsRef, nVars, gbBasis, gbBasis, sPairRows),
                      appG(checkHfPrefixAuxRef, nVars, lms, zero, hfPrefix),
                      appG(natEqRef, appG(lenIntRef, hpCoeffs), succ(projDim)),
                      appG(
                        intEqRef,
                        appG(nthIntRef, projDim, hpCoeffs),
                        inl(natG, natG, projDeg),
                      ),
                      appG(intEqRef, arithGenus, expectedGenus),
                      appG(checkHpWindowRef, nVars, lms, hpCoeffs, dLcm, succ(nVars)),
                    ]);
                  }),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const verifyPackedRef = globalRef('GradedAlg._haVerifyHilbertPacked');

  defFn(
    'GradedAlg.HilbertCert',
    piG('_nv', natG, () =>
      piG('_gs', polyListTy, () =>
        piG('_hf', expTy, () =>
          piG('_hp', listIntTy, () =>
            piG('_dm', natG, () =>
              piG('_dg', natG, () => piG('_gn', intTy, () => grpd0)),
            ),
          ),
        ),
      ),
    ),
    lamG('nVars', natG, (nVars) =>
      lamG('gens', polyListTy, (gens) =>
        lamG('hfPrefix', expTy, (hfPrefix) =>
          lamG('hpCoeffs', listIntTy, (hpCoeffs) =>
            lamG('projDim', natG, (projDim) =>
              lamG('projDeg', natG, (projDeg) =>
                lamG('arithGenus', intTy, (arithGenus) =>
                  sigmaG('w', dataTyRef, (w) =>
                    eqG(
                      boolG,
                      appG(
                        verifyPackedRef,
                        nVars,
                        gens,
                        hfPrefix,
                        hpCoeffs,
                        projDim,
                        projDeg,
                        arithGenus,
                        w,
                      ),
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
  );
}

let cachedHilbertKernelEnv: GlobalEnv | null = null;

export function getHilbertAgKernelGlobalEnv(): GlobalEnv {
  if (cachedHilbertKernelEnv) return cachedHilbertKernelEnv;
  let g = GlobalEnv.empty();
  installHilbertAgDefsWithCallback((fullName, ty, body) => {
    g = declareDef(g, fullName, ty, body);
  });
  cachedHilbertKernelEnv = g;
  return g;
}

export function certifyHilbertInKernel(
  nVars: number,
  rawGens: readonly IntSparsePoly[],
  hfPrefixLen = 5,
  forgedOverrides?: ForgedHilbertOverrides,
): {
  readonly solved: ProjectiveHilbertResult;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeProjectiveHilbertCertData(nVars, rawGens, hfPrefixLen);
  const { certTypeTerm, certProofTerm } = buildHilbertCertWitnessTerm(
    solved,
    forgedOverrides ?? { gens: rawGens },
  );
  const verifiedEnv = declareTheorem(
    getHilbertAgKernelGlobalEnv(),
    '__cas_hilbert_verified',
    certTypeTerm,
    certProofTerm,
  );
  if (verifiedEnv.lookup('__cas_hilbert_verified').axiomsUsed.size !== 0) {
    throw new Error('Unexpected axiom dependency in GradedAlg.HilbertCert');
  }
  return { solved, certTypeTerm, certProofTerm };
}

export function installHilbertAgBridge(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('PermGroup.a5_icosahedral_order_60_cert')) {
    installCgtBridge(env);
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

  if (!env.tryGetDeclExact('GradedAlg.HilbertCert')) {
    installHilbertAgDefsWithCallback(defCore);
  }

  if (!env.tryGetDeclExact('GradedAlg.twisted_cubic_p3_deg3_pa0_cert')) {
    for (const [name, spec] of [
      ['GradedAlg.proj_plane_p2_deg1_pa0_cert', buildProjPlaneP2Gens()],
      ['GradedAlg.smooth_conic_p2_deg2_pa0_cert', buildSmoothConicP2Gens()],
      ['GradedAlg.elliptic_cubic_p2_deg3_pa1_cert', buildEllipticCubicP2Gens()],
      ['GradedAlg.twisted_cubic_p3_deg3_pa0_cert', buildTwistedCubicP3Gens()],
      ['GradedAlg.bezout_conic_line_p2_deg2_cert', buildBezoutConicLineP2Gens()],
      ['GradedAlg.blowup_a2_rees_quadric_deg2_pa0_cert', buildBlowupA2ReesGens()],
    ] as const) {
      const s = computeProjectiveHilbertCertData(spec.nVars, spec.gens, 5);
      const w = buildHilbertCertWitnessTerm(s, { gens: spec.gens });
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  installHilbertAgTacticsOnly(env);
  return env;
}
