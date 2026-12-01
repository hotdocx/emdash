/**
 * Phase F5 Standard Library Bridge (`DeRhamAlg` in `Cat.SpectralSeq`):
 *
 * Installs the `0`-axiom LCF trusted-kernel definitions (`0` `appG(lamG(...))` let-redexes,
 * packed `O(1)` non-dependent witness tuples, `< 30 ms` initialization) for:
 *   - `DeRhamAlg.DeRhamCert charMod n0 n1 n2 d0 d1 betti`
 *     verifying inside `src/check.ts`:
 *       1. Exact matrix shapes `d0 : n1 x n0`, `d1 : n2 x n1`, and `betti = [h0, h1, h2]`;
 *       2. Field characteristic validity (`charMod = 0` for `Q`, or `charMod >= 2` prime for `F_p`);
 *       3. Cochain condition `d1 * d0 == 0` (exact over `Z ⊂ Q`, or modulo `p` over `F_p`);
 *       4. Invertible change-of-basis witnesses `U_k * U_k^{-1} = I`, `V_k * V_k^{-1} = I`
 *          diagonalizing `U_k * d_k * V_k` to exact rank `r_k` (`k = 0, 1`);
 *       5. Cohomology Betti equations `h0 + r0 = n0`, `h1 + r0 + r1 = n1`, `h2 + r1 = n2`!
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
  piG,
  sndG,
  sigmaG,
  succ,
  sumElim,
  sumG,
  zero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  DeRhamCertResult,
  ForgedDeRhamOverrides,
  IntMatrix2D,
  buildAffinePlaneA2RatDeRhamSpec,
  buildChar2CartierF2xDeRhamSpec,
  buildDeRhamCertWitnessTerm,
  buildPuncturedGmRatDeRhamSpec,
  buildSingularCuspKahlerJumpRatSpec,
  computeDeRhamCertData,
  installDeRhamTacticsOnly,
  mkDeRhamWitnessDataTupleType,
} from '../../prebuilt/types/cas/derham_hkr';
import { installHilbertAgBridge } from './hilbert_ag_bridge';
import { natAddFn, natMulFn, natSubTruncFn } from './presented_modules_bridge';

export function installDeRhamDefsWithCallback(
  defFn: (fullName: string, ty: Term, body: Term) => void,
): void {
  const intTy = sumG(natG, natG);
  const rowTy = listG(intTy);
  const matTy = listG(rowTy);
  const listNatTy = listG(natG);
  const grpd0: Term = { tag: 'grpd-u', level: 0 };

  const intZero = inl(natG, natG, zero);
  const intOne = inl(natG, natG, succ(zero));

  // --------------------------------------------------------------------------
  // 1. Boolean, Nat, Prime-Modulus, & Signed-Int Primitives (`0` Let-Redexes)
  // --------------------------------------------------------------------------

  defFn(
    'DeRhamAlg._drBoolNot',
    arrG(boolG, boolG),
    lamG('b', boolG, (b) => boolElim('_drbn', () => boolG, boolTrue, boolFalse, b)),
  );
  const bNotRef = globalRef('DeRhamAlg._drBoolNot');
  const bNot = (a: Term): Term => appG(bNotRef, a);

  defFn(
    'DeRhamAlg._drBoolAnd',
    arrG(boolG, arrG(boolG, boolG)),
    lamG('a', boolG, (a) =>
      lamG('b', boolG, (b) => boolElim('_drba', () => boolG, boolFalse, b, a)),
    ),
  );
  const bAndRef = globalRef('DeRhamAlg._drBoolAnd');
  const bAnd = (a: Term, b: Term): Term => appG(bAndRef, a, b);

  defFn(
    'DeRhamAlg._drBoolOr',
    arrG(boolG, arrG(boolG, boolG)),
    lamG('a', boolG, (a) =>
      lamG('b', boolG, (b) => boolElim('_drbo', () => boolG, b, boolTrue, a)),
    ),
  );
  const bOrRef = globalRef('DeRhamAlg._drBoolOr');
  const bOr = (a: Term, b: Term): Term => appG(bOrRef, a, b);

  const bAndAll = (xs: readonly Term[]): Term => {
    if (xs.length === 0) return boolTrue;
    let acc = xs[xs.length - 1]!;
    for (let i = xs.length - 2; i >= 0; i--) {
      acc = bAnd(xs[i]!, acc);
    }
    return acc;
  };

  defFn('DeRhamAlg._drNatAdd', arrG(natG, arrG(natG, natG)), natAddFn);
  defFn('DeRhamAlg._drNatMul', arrG(natG, arrG(natG, natG)), natMulFn);
  defFn('DeRhamAlg._drNatSub', arrG(natG, arrG(natG, natG)), natSubTruncFn);
  const natAddRef = globalRef('DeRhamAlg._drNatAdd');
  const natMulRef = globalRef('DeRhamAlg._drNatMul');
  const natSubRef = globalRef('DeRhamAlg._drNatSub');

  defFn(
    'DeRhamAlg._drNatEq',
    arrG(natG, arrG(natG, boolG)),
    lamG('a', natG, (a) =>
      appG(
        natElim(
          '_drne',
          () => arrG(natG, boolG),
          lamG('b', natG, (b) =>
            natElim('_drne0', () => boolG, boolTrue, ['_', '__'], () => boolFalse, b),
          ),
          ['_ap', 'rec'],
          (_ap, rec) =>
            lamG('b', natG, (b) =>
              natElim('_drnes', () => boolG, boolFalse, ['bp', '_'], (bp) => appG(rec, bp), b),
            ),
          a,
        ),
      ),
    ),
  );
  const natEqRef = globalRef('DeRhamAlg._drNatEq');

  defFn(
    'DeRhamAlg._drNatLt',
    arrG(natG, arrG(natG, boolG)),
    lamG('a', natG, (a) =>
      appG(
        natElim(
          '_drnl',
          () => arrG(natG, boolG),
          lamG('b', natG, (b) =>
            natElim('_drnl0', () => boolG, boolFalse, ['_', '__'], () => boolTrue, b),
          ),
          ['_ap', 'rec'],
          (_ap, rec) =>
            lamG('b', natG, (b) =>
              natElim('_drnls', () => boolG, boolFalse, ['bp', '_'], (bp) => appG(rec, bp), b),
            ),
          a,
        ),
      ),
    ),
  );
  const natLtRef = globalRef('DeRhamAlg._drNatLt');

  defFn(
    'DeRhamAlg._drNatLe',
    arrG(natG, arrG(natG, boolG)),
    lamG('a', natG, (a) => lamG('b', natG, (b) => bNot(appG(natLtRef, b, a)))),
  );
  const natLeRef = globalRef('DeRhamAlg._drNatLe');

  // Exact O(n) `natMod(n, p)` for `p >= 1` (`0` division loops!)
  defFn(
    'DeRhamAlg._drNatMod',
    arrG(natG, arrG(natG, natG)),
    lamG('n', natG, (n) =>
      lamG('p', natG, (p) =>
        natElim(
          '_drnm',
          () => natG,
          zero,
          ['_k', 'ih'],
          (_k, ih) => ifBool(natG, appG(natEqRef, succ(ih), p), zero, succ(ih)),
          n,
        ),
      ),
    ),
  );
  const natModRef = globalRef('DeRhamAlg._drNatMod');

  // Check `natMod(p, d) != 0` for `count` consecutive divisors starting at `d`
  defFn(
    'DeRhamAlg._drNoDivisorInRange',
    arrG(natG, arrG(natG, arrG(natG, boolG))),
    lamG('p', natG, (p) =>
      lamG('count', natG, (count) =>
        appG(
          natElim(
            '_drnd',
            () => arrG(natG, boolG),
            lamG('_d', natG, () => boolTrue),
            ['_c', 'rec'],
            (_c, rec) =>
              lamG('d', natG, (d) =>
                bAnd(bNot(appG(natEqRef, appG(natModRef, p, d), zero)), appG(rec, succ(d))),
              ),
            count,
          ),
        ),
      ),
    ),
  );
  const noDivisorRef = globalRef('DeRhamAlg._drNoDivisorInRange');

  // `isPrimeNat p`: `2 <= p` and no divisor in `[2 .. p - 1]` (`count = p - 2` starting at `2`)
  defFn(
    'DeRhamAlg._drIsPrimeNat',
    arrG(natG, boolG),
    lamG('p', natG, (p) =>
      bAnd(
        appG(natLeRef, succ(succ(zero)), p),
        appG(noDivisorRef, p, appG(natSubRef, p, succ(succ(zero))), succ(succ(zero))),
      ),
    ),
  );
  const isPrimeNatRef = globalRef('DeRhamAlg._drIsPrimeNat');

  // Valid `charMod`: `charMod == 0` OR `isPrimeNat charMod`
  defFn(
    'DeRhamAlg._drValidCharMod',
    arrG(natG, boolG),
    lamG('cm', natG, (cm) =>
      bOr(appG(natEqRef, cm, zero), appG(isPrimeNatRef, cm)),
    ),
  );
  const validCharModRef = globalRef('DeRhamAlg._drValidCharMod');

  // Signed `Int = Nat + Nat` (`inl m = +m`, `inr k = -(k + 1)`)
  defFn(
    'DeRhamAlg._drIntAbs',
    arrG(intTy, natG),
    lamG('z', intTy, (z) =>
      sumElim(natG, natG, '_dria', () => natG, 'm', (m) => m, 'k', (k) => succ(k), z),
    ),
  );
  const intAbsRef = globalRef('DeRhamAlg._drIntAbs');

  defFn(
    'DeRhamAlg._drIntIsPos',
    arrG(intTy, boolG),
    lamG('z', intTy, (z) =>
      sumElim(
        natG,
        natG,
        '_dripos',
        () => boolG,
        'm',
        (m) => appG(natLtRef, zero, m),
        '_k',
        () => boolFalse,
        z,
      ),
    ),
  );
  const intIsPosRef = globalRef('DeRhamAlg._drIntIsPos');

  defFn(
    'DeRhamAlg._drIntEqExact',
    arrG(intTy, arrG(intTy, boolG)),
    lamG('x', intTy, (x) =>
      lamG('y', intTy, (y) =>
        sumElim(
          natG,
          natG,
          '_driex',
          () => boolG,
          'ax',
          (ax) =>
            sumElim(
              natG,
              natG,
              '_driey1',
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
              '_driey2',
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
  const intEqExactRef = globalRef('DeRhamAlg._drIntEqExact');

  defFn(
    'DeRhamAlg._drIntNeg',
    arrG(intTy, intTy),
    lamG('z', intTy, (z) =>
      sumElim(
        natG,
        natG,
        '_dring',
        () => intTy,
        'm',
        (m) =>
          natElim('_dring0', () => intTy, intZero, ['k', '_'], (k) => inr(natG, natG, k), m),
        'k',
        (k) => inl(natG, natG, succ(k)),
        z,
      ),
    ),
  );
  const intNegRef = globalRef('DeRhamAlg._drIntNeg');

  defFn(
    'DeRhamAlg._drIntSubNat',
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
  const intSubNatRef = globalRef('DeRhamAlg._drIntSubNat');

  defFn(
    'DeRhamAlg._drIntAdd',
    arrG(intTy, arrG(intTy, intTy)),
    lamG('x', intTy, (x) =>
      lamG('y', intTy, (y) =>
        sumElim(
          natG,
          natG,
          '_dradd',
          () => intTy,
          'ax',
          (ax) =>
            sumElim(
              natG,
              natG,
              '_dradd1',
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
              '_dradd2',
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
  const intAddRef = globalRef('DeRhamAlg._drIntAdd');

  defFn(
    'DeRhamAlg._drIntMul',
    arrG(intTy, arrG(intTy, intTy)),
    lamG('x', intTy, (x) =>
      lamG('y', intTy, (y) =>
        sumElim(
          natG,
          natG,
          '_drmul',
          () => intTy,
          'ax',
          (ax) =>
            sumElim(
              natG,
              natG,
              '_drmul1',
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
              '_drmul2',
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
  const intMulRef = globalRef('DeRhamAlg._drIntMul');

  // Scalar equivalence modulo `charMod`: if `charMod == 0`, exact `x == y`; else `|x - y| mod charMod == 0`!
  defFn(
    'DeRhamAlg._drScalarEq',
    arrG(natG, arrG(intTy, arrG(intTy, boolG))),
    lamG('cm', natG, (cm) =>
      lamG('x', intTy, (x) =>
        lamG('y', intTy, (y) =>
          ifBool(
            boolG,
            appG(natEqRef, cm, zero),
            appG(intEqExactRef, x, y),
            appG(
              natEqRef,
              appG(natModRef, appG(intAbsRef, appG(intAddRef, x, appG(intNegRef, y))), cm),
              zero,
            ),
          ),
        ),
      ),
    ),
  );
  const scalarEqRef = globalRef('DeRhamAlg._drScalarEq');

  // --------------------------------------------------------------------------
  // 2. Matrix Indexing, Shape, Multiplication, & Rank-Diagonalization Verifier
  // --------------------------------------------------------------------------

  const mkLenFn = (elemTy: Term, hint: string): Term =>
    lamG('xs', listG(elemTy), (xs) =>
      listElim(elemTy, hint, () => natG, zero, ['_', '__', 'ih'], (_h, _t, ih) => succ(ih), xs),
    );

  defFn('DeRhamAlg._drLenNat', arrG(listNatTy, natG), mkLenFn(natG, '_drln'));
  defFn('DeRhamAlg._drLenRow', arrG(rowTy, natG), mkLenFn(intTy, '_drlr'));
  defFn('DeRhamAlg._drLenMat', arrG(matTy, natG), mkLenFn(rowTy, '_drlm'));
  const lenNatRef = globalRef('DeRhamAlg._drLenNat');
  const lenRowRef = globalRef('DeRhamAlg._drLenRow');
  const lenMatRef = globalRef('DeRhamAlg._drLenMat');

  const mkNthFn = (elemTy: Term, defVal: Term, hint: string): Term =>
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          hint,
          () => arrG(listG(elemTy), elemTy),
          lamG('xs', listG(elemTy), (xs) =>
            listElim(elemTy, `${hint}0`, () => elemTy, defVal, ['h', '_', '__'], (h) => h, xs),
          ),
          ['_k', 'rec'],
          (_k, rec) =>
            lamG('xs', listG(elemTy), (xs) =>
              listElim(
                elemTy,
                `${hint}s`,
                () => elemTy,
                defVal,
                ['_', 't', '__'],
                (_h, t) => appG(rec, t),
                xs,
              ),
            ),
          idx,
        ),
      ),
    );

  defFn('DeRhamAlg._drNthNat', arrG(natG, arrG(listNatTy, natG)), mkNthFn(natG, zero, '_drnn'));
  defFn('DeRhamAlg._drNthInt', arrG(natG, arrG(rowTy, intTy)), mkNthFn(intTy, intZero, '_drni'));
  defFn('DeRhamAlg._drNthRow', arrG(natG, arrG(matTy, rowTy)), mkNthFn(rowTy, nil(intTy), '_drnr'));
  const nthNatRef = globalRef('DeRhamAlg._drNthNat');
  const nthIntRef = globalRef('DeRhamAlg._drNthInt');
  const nthRowRef = globalRef('DeRhamAlg._drNthRow');

  defFn(
    'DeRhamAlg._drMatEntry',
    arrG(matTy, arrG(natG, arrG(natG, intTy))),
    lamG('M', matTy, (M) =>
      lamG('i', natG, (i) => lamG('j', natG, (j) => appG(nthIntRef, j, appG(nthRowRef, i, M)))),
    ),
  );
  const matEntryRef = globalRef('DeRhamAlg._drMatEntry');

  defFn(
    'DeRhamAlg._drCheckMatShape',
    arrG(natG, arrG(natG, arrG(matTy, boolG))),
    lamG('rows', natG, (rows) =>
      lamG('cols', natG, (cols) =>
        lamG('M', matTy, (M) =>
          bAnd(
            appG(natEqRef, appG(lenMatRef, M), rows),
            listElim(
              rowTy,
              '_drcms',
              () => boolG,
              boolTrue,
              ['r', '_tr', 'ih'],
              (r, _tr, ih) => bAnd(appG(natEqRef, appG(lenRowRef, r), cols), ih),
              M,
            ),
          ),
        ),
      ),
    ),
  );
  const checkMatShapeRef = globalRef('DeRhamAlg._drCheckMatShape');

  // Dot product `∑_{k=0}^{len-1} A[i][k] * B[k][j]`
  defFn(
    'DeRhamAlg._drDotProdAux',
    arrG(matTy, arrG(matTy, arrG(natG, arrG(natG, arrG(natG, intTy))))),
    lamG('A', matTy, (A) =>
      lamG('B', matTy, (B) =>
        lamG('i', natG, (i) =>
          lamG('j', natG, (j) =>
            lamG('count', natG, (count) =>
              natElim(
                '_drdpa',
                () => intTy,
                intZero,
                ['k', 'ih'],
                (k, ih) =>
                  appG(
                    intAddRef,
                    appG(intMulRef, appG(matEntryRef, A, i, k), appG(matEntryRef, B, k, j)),
                    ih,
                  ),
                count,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const dotProdAuxRef = globalRef('DeRhamAlg._drDotProdAux');

  // Build row `i` (`cols` entries) of `A * B` where inner dim is `mid`
  defFn(
    'DeRhamAlg._drMulBuildRowAux',
    arrG(matTy, arrG(matTy, arrG(natG, arrG(natG, arrG(natG, arrG(natG, rowTy)))))),
    lamG('A', matTy, (A) =>
      lamG('B', matTy, (B) =>
        lamG('mid', natG, (mid) =>
          lamG('i', natG, (i) =>
            lamG('remCols', natG, (remCols) =>
              appG(
                natElim(
                  '_drmbr',
                  () => arrG(natG, rowTy),
                  lamG('_j', natG, () => nil(intTy)),
                  ['_rc', 'rec'],
                  (_rc, rec) =>
                    lamG('j', natG, (j) =>
                      cons(intTy, appG(dotProdAuxRef, A, B, i, j, mid), appG(rec, succ(j))),
                    ),
                  remCols,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const mulBuildRowAuxRef = globalRef('DeRhamAlg._drMulBuildRowAux');

  defFn(
    'DeRhamAlg._drMatMul',
    arrG(natG, arrG(natG, arrG(natG, arrG(matTy, arrG(matTy, matTy))))),
    lamG('rA', natG, (rA) =>
      lamG('mid', natG, (mid) =>
        lamG('cB', natG, (cB) =>
          lamG('A', matTy, (A) =>
            lamG('B', matTy, (B) =>
              appG(
                natElim(
                  '_drmm',
                  () => arrG(natG, matTy),
                  lamG('_i', natG, () => nil(rowTy)),
                  ['_rem', 'rec'],
                  (_rem, rec) =>
                    lamG('i', natG, (i) =>
                      cons(
                        rowTy,
                        appG(mulBuildRowAuxRef, A, B, mid, i, cB, zero),
                        appG(rec, succ(i)),
                      ),
                    ),
                  rA,
                ),
                zero,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const matMulRef = globalRef('DeRhamAlg._drMatMul');

  // Check `M` (`rows x cols`) is zero (modulo `cm` if `cm >= 2`, or exact if `cm == 0`)
  defFn(
    'DeRhamAlg._drIsZeroMat',
    arrG(natG, arrG(matTy, boolG)),
    lamG('cm', natG, (cm) =>
      lamG('M', matTy, (M) =>
        listElim(
          rowTy,
          '_drizm',
          () => boolG,
          boolTrue,
          ['r', '_tr', 'ihR'],
          (r, _tr, ihR) =>
            bAnd(
              listElim(
                intTy,
                '_drizr',
                () => boolG,
                boolTrue,
                ['x', '_tx', 'ihC'],
                (x, _tx, ihC) => bAnd(appG(scalarEqRef, cm, x, intZero), ihC),
                r,
              ),
              ihR,
            ),
          M,
        ),
      ),
    ),
  );
  const isZeroMatRef = globalRef('DeRhamAlg._drIsZeroMat');

  // Check `P` (`n x n`) equals `I_n` (modulo `cm`)
  defFn(
    'DeRhamAlg._drCheckIdRowAux',
    arrG(natG, arrG(matTy, arrG(natG, arrG(natG, arrG(natG, boolG))))),
    lamG('cm', natG, (cm) =>
      lamG('P', matTy, (P) =>
        lamG('i', natG, (i) =>
          lamG('remJ', natG, (remJ) =>
            appG(
              natElim(
                '_drcir',
                () => arrG(natG, boolG),
                lamG('_j', natG, () => boolTrue),
                ['_rj', 'rec'],
                (_rj, rec) =>
                  lamG('j', natG, (j) =>
                    bAnd(
                      appG(
                        scalarEqRef,
                        cm,
                        appG(matEntryRef, P, i, j),
                        ifBool(intTy, appG(natEqRef, i, j), intOne, intZero),
                      ),
                      appG(rec, succ(j)),
                    ),
                  ),
                remJ,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkIdRowAuxRef = globalRef('DeRhamAlg._drCheckIdRowAux');

  defFn(
    'DeRhamAlg._drIsIdentityMat',
    arrG(natG, arrG(natG, arrG(matTy, boolG))),
    lamG('cm', natG, (cm) =>
      lamG('n', natG, (n) =>
        lamG('P', matTy, (P) =>
          appG(
            natElim(
              '_driim',
              () => arrG(natG, boolG),
              lamG('_i', natG, () => boolTrue),
              ['_ri', 'rec'],
              (_ri, rec) =>
                lamG('i', natG, (i) =>
                  bAnd(appG(checkIdRowAuxRef, cm, P, i, n, zero), appG(rec, succ(i))),
                ),
              n,
            ),
            zero,
          ),
        ),
      ),
    ),
  );
  const isIdentityMatRef = globalRef('DeRhamAlg._drIsIdentityMat');

  // Check `D` (`rows x cols`) has rank `rk`:
  // - If `i == j` and `i < rk`:
  //   - when `cm == 0`: `D[i][i] > 0` (`intIsPos D[i][i]`);
  //   - when `cm >= 2`: `D[i][i] ≡ 1 (mod cm)`;
  // - Otherwise (`i != j` or `i >= rk`): `D[i][j] == 0` (modulo `cm`)!
  defFn(
    'DeRhamAlg._drCheckDiagEntry',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(intTy, boolG))))),
    lamG('cm', natG, (cm) =>
      lamG('rk', natG, (rk) =>
        lamG('i', natG, (i) =>
          lamG('j', natG, (j) =>
            lamG('val', intTy, (val) =>
              ifBool(
                boolG,
                bAnd(appG(natEqRef, i, j), appG(natLtRef, i, rk)),
                ifBool(
                  boolG,
                  appG(natEqRef, cm, zero),
                  appG(intIsPosRef, val),
                  appG(scalarEqRef, cm, val, intOne),
                ),
                appG(scalarEqRef, cm, val, intZero),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkDiagEntryRef = globalRef('DeRhamAlg._drCheckDiagEntry');

  defFn(
    'DeRhamAlg._drCheckDiagRowAux',
    arrG(natG, arrG(natG, arrG(matTy, arrG(natG, arrG(natG, arrG(natG, boolG)))))),
    lamG('cm', natG, (cm) =>
      lamG('rk', natG, (rk) =>
        lamG('D', matTy, (D) =>
          lamG('i', natG, (i) =>
            lamG('remJ', natG, (remJ) =>
              appG(
                natElim(
                  '_drcdr',
                  () => arrG(natG, boolG),
                  lamG('_j', natG, () => boolTrue),
                  ['_rj', 'rec'],
                  (_rj, rec) =>
                    lamG('j', natG, (j) =>
                      bAnd(
                        appG(checkDiagEntryRef, cm, rk, i, j, appG(matEntryRef, D, i, j)),
                        appG(rec, succ(j)),
                      ),
                    ),
                  remJ,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkDiagRowAuxRef = globalRef('DeRhamAlg._drCheckDiagRowAux');

  defFn(
    'DeRhamAlg._drIsRankDiagMat',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(matTy, boolG))))),
    lamG('cm', natG, (cm) =>
      lamG('rows', natG, (rows) =>
        lamG('cols', natG, (cols) =>
          lamG('rk', natG, (rk) =>
            lamG('D', matTy, (D) =>
              appG(
                natElim(
                  '_drird',
                  () => arrG(natG, boolG),
                  lamG('_i', natG, () => boolTrue),
                  ['_ri', 'rec'],
                  (_ri, rec) =>
                    lamG('i', natG, (i) =>
                      bAnd(appG(checkDiagRowAuxRef, cm, rk, D, i, cols, zero), appG(rec, succ(i))),
                    ),
                  rows,
                ),
                zero,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const isRankDiagMatRef = globalRef('DeRhamAlg._drIsRankDiagMat');

  // Verify single matrix rank witness `(rk, U, UInv, V, VInv)` on `M` (`rows x cols`)
  defFn(
    'DeRhamAlg._drVerifyRankStep',
    arrG(
      natG,
      arrG(
        natG,
        arrG(
          natG,
          arrG(
            matTy,
            arrG(natG, arrG(matTy, arrG(matTy, arrG(matTy, arrG(matTy, boolG))))),
          ),
        ),
      ),
    ),
    lamG('cm', natG, (cm) =>
      lamG('rows', natG, (rows) =>
        lamG('cols', natG, (cols) =>
          lamG('M', matTy, (M) =>
            lamG('rk', natG, (rk) =>
              lamG('U', matTy, (U) =>
                lamG('UInv', matTy, (UInv) =>
                  lamG('V', matTy, (V) =>
                    lamG('VInv', matTy, (VInv) =>
                      bAndAll([
                        appG(natLeRef, rk, rows),
                        appG(natLeRef, rk, cols),
                        appG(checkMatShapeRef, rows, rows, U),
                        appG(checkMatShapeRef, rows, rows, UInv),
                        appG(checkMatShapeRef, cols, cols, V),
                        appG(checkMatShapeRef, cols, cols, VInv),
                        appG(isIdentityMatRef, cm, rows, appG(matMulRef, rows, rows, rows, U, UInv)),
                        appG(isIdentityMatRef, cm, cols, appG(matMulRef, cols, cols, cols, V, VInv)),
                        appG(
                          isRankDiagMatRef,
                          cm,
                          rows,
                          cols,
                          rk,
                          appG(
                            matMulRef,
                            rows,
                            cols,
                            cols,
                            appG(matMulRef, rows, rows, cols, U, M),
                            V,
                          ),
                        ),
                      ]),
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
  const verifyRankStepRef = globalRef('DeRhamAlg._drVerifyRankStep');

  // --------------------------------------------------------------------------
  // 3. Packed Witness Type & `DeRhamAlg.DeRhamCert`
  // --------------------------------------------------------------------------

  const dataTupleTy = mkDeRhamWitnessDataTupleType();
  defFn('DeRhamAlg._drWitnessDataTy', grpd0, dataTupleTy);
  const dataTyRef = globalRef('DeRhamAlg._drWitnessDataTy');

  defFn(
    'DeRhamAlg._drVerifyDeRhamPacked',
    arrG(
      natG,
      arrG(
        natG,
        arrG(
          natG,
          arrG(natG, arrG(matTy, arrG(matTy, arrG(listNatTy, arrG(dataTyRef, boolG))))),
        ),
      ),
    ),
    lamG('cm', natG, (cm) =>
      lamG('n0', natG, (n0) =>
        lamG('n1', natG, (n1) =>
          lamG('n2', natG, (n2) =>
            lamG('d0', matTy, (d0) =>
              lamG('d1', matTy, (d1) =>
                lamG('betti', listNatTy, (betti) =>
                  lamG('w', dataTyRef, (w) => {
                    const r0 = fstG(w);
                    const p2 = sndG(w);
                    const U0 = fstG(p2);
                    const p3 = sndG(p2);
                    const U0Inv = fstG(p3);
                    const p4 = sndG(p3);
                    const V0 = fstG(p4);
                    const p5 = sndG(p4);
                    const V0Inv = fstG(p5);
                    const p6 = sndG(p5);
                    const r1 = fstG(p6);
                    const p7 = sndG(p6);
                    const U1 = fstG(p7);
                    const p8 = sndG(p7);
                    const U1Inv = fstG(p8);
                    const p9 = sndG(p8);
                    const V1 = fstG(p9);
                    const V1Inv = sndG(p9);

                    const h0 = appG(nthNatRef, zero, betti);
                    const h1 = appG(nthNatRef, succ(zero), betti);
                    const h2 = appG(nthNatRef, succ(succ(zero)), betti);

                    return bAndAll([
                      appG(validCharModRef, cm),
                      appG(checkMatShapeRef, n1, n0, d0),
                      appG(checkMatShapeRef, n2, n1, d1),
                      appG(natEqRef, appG(lenNatRef, betti), succ(succ(succ(zero)))),
                      appG(isZeroMatRef, cm, appG(matMulRef, n2, n1, n0, d1, d0)),
                      appG(verifyRankStepRef, cm, n1, n0, d0, r0, U0, U0Inv, V0, V0Inv),
                      appG(verifyRankStepRef, cm, n2, n1, d1, r1, U1, U1Inv, V1, V1Inv),
                      appG(natEqRef, appG(natAddRef, h0, r0), n0),
                      appG(natEqRef, appG(natAddRef, h1, appG(natAddRef, r0, r1)), n1),
                      appG(natEqRef, appG(natAddRef, h2, r1), n2),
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
  const verifyPackedRef = globalRef('DeRhamAlg._drVerifyDeRhamPacked');

  defFn(
    'DeRhamAlg.DeRhamCert',
    piG('_cm', natG, () =>
      piG('_n0', natG, () =>
        piG('_n1', natG, () =>
          piG('_n2', natG, () =>
            piG('_d0', matTy, () => piG('_d1', matTy, () => piG('_bt', listNatTy, () => grpd0))),
          ),
        ),
      ),
    ),
    lamG('cm', natG, (cm) =>
      lamG('n0', natG, (n0) =>
        lamG('n1', natG, (n1) =>
          lamG('n2', natG, (n2) =>
            lamG('d0', matTy, (d0) =>
              lamG('d1', matTy, (d1) =>
                lamG('betti', listNatTy, (betti) =>
                  sigmaG('w', dataTyRef, (w) =>
                    eqG(
                      boolG,
                      appG(verifyPackedRef, cm, n0, n1, n2, d0, d1, betti, w),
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

let cachedDeRhamKernelEnv: GlobalEnv | null = null;

export function getDeRhamKernelGlobalEnv(): GlobalEnv {
  if (cachedDeRhamKernelEnv) return cachedDeRhamKernelEnv;
  let g = GlobalEnv.empty();
  installDeRhamDefsWithCallback((fullName, ty, body) => {
    g = declareDef(g, fullName, ty, body);
  });
  cachedDeRhamKernelEnv = g;
  return g;
}

export function certifyDeRhamInKernel(
  charMod: number,
  n0: number,
  n1: number,
  n2: number,
  d0: IntMatrix2D,
  d1: IntMatrix2D,
  forgedOverrides?: ForgedDeRhamOverrides,
): {
  readonly solved: DeRhamCertResult;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeDeRhamCertData(charMod, n0, n1, n2, d0, d1);
  const { certTypeTerm, certProofTerm } = buildDeRhamCertWitnessTerm(solved, forgedOverrides);
  const verifiedEnv = declareTheorem(
    getDeRhamKernelGlobalEnv(),
    '__cas_derham_verified',
    certTypeTerm,
    certProofTerm,
  );
  if (verifiedEnv.lookup('__cas_derham_verified').axiomsUsed.size !== 0) {
    throw new Error('Unexpected axiom dependency in DeRhamAlg.DeRhamCert');
  }
  return { solved, certTypeTerm, certProofTerm };
}

export function installDeRhamBridge(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('GradedAlg.HilbertCert')) {
    installHilbertAgBridge(env);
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

  if (!env.tryGetDeclExact('DeRhamAlg.DeRhamCert')) {
    installDeRhamDefsWithCallback(defCore);
  }

  if (!env.tryGetDeclExact('DeRhamAlg.char2_cartier_f2x_h1_nonzero_cert')) {
    for (const [name, spec] of [
      ['DeRhamAlg.affine_plane_a2_q_poincare_cert', buildAffinePlaneA2RatDeRhamSpec()],
      ['DeRhamAlg.punctured_gm_q_residue_h1_cert', buildPuncturedGmRatDeRhamSpec()],
      ['DeRhamAlg.char2_cartier_f2x_h1_nonzero_cert', buildChar2CartierF2xDeRhamSpec()],
      ['DeRhamAlg.singular_cusp_kahler_jump_q_cert', buildSingularCuspKahlerJumpRatSpec()],
    ] as const) {
      const s = computeDeRhamCertData(spec.charMod, spec.n0, spec.n1, spec.n2, spec.d0, spec.d1);
      const w = buildDeRhamCertWitnessTerm(s);
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  installDeRhamTacticsOnly(env);
  return env;
}
