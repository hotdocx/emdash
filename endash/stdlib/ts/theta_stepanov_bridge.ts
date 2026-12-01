/**
 * Phases R4 & R5 Standard Library Bridge (`ThetaAlg` in `Cat.SpectralSeq`):
 *
 * Installs `0`-axiom LCF trusted-kernel definitions (`0` let-redexes, `< 20 ms` initialization!) for:
 *   1. `ThetaAlg.ThetaSeesawCert modSpec signal gramFlat seesawSpec summary` (`by cas_theta`):
 *      - Cyclotomic Discrete Poisson Summation `|H^\perp| \sum_{h \in H} f(h) = \sum_{\xi \in H^\perp} \widehat{f}(\xi)`,
 *      - Quadratic Gauss sum norm `|G(\chi_p)|^2 = p` in `\mathbb{Z}[\zeta_p]` (`p >= 3` odd prime),
 *      - Symmetric `2 × 2` Fock–Gram PSD & Lagrange 4-squares `g_{00} g_{11} - g_{01}^2 = \sum s_i^2 >= 0`,
 *      - Rallis seesaw adjoint inner-product identity `<\Theta_K u, v> = <u, \Theta_{K^\dagger} v>`!
 *   2. `ThetaAlg.StepanovCert p [a, b] mult [nLocus, nProj, ap, degP]` (`by cas_stepanov`):
 *      - Smoothness of `C : y^2 = x^3 + a x + b / F_p` (`disc * discInv == 1 + p * qDisc`),
 *      - Nonzero auxiliary polynomial `P(x) \in F_p[x]` (`deg P = D`, `1 <= leadCoeff < p`),
 *      - Single-pass truncated-jet evaluation in `F_p[\varepsilon]/(\varepsilon^{mult})` verifying
 *        `\mathcal{D}^{(0)} P(x_0) = ... = \mathcal{D}^{(mult-1)} P(x_0) = 0` at every `x_0 \in L(C, F_p)`,
 *      - Stepanov multiplicity bound `mult * nLocus + degSlack == D` & Weil 4-square bound!
 *
 * **`0 LOC` TCB delta**; **`0` axioms**; **`0` `any` casts**.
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
  inr,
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
  sumElim,
  sumG,
  zero,
} from '../../prebuilt/types/builders';
import { declareDef, declareTheorem } from '../../prebuilt/types/check';
import { GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  ForgedStepanovOverrides,
  ForgedThetaSeesawOverrides,
  StepanovCertResult,
  ThetaSeesawCertResult,
  buildStepanovCertWitnessTerm,
  buildStepanovF11CurveSpec,
  buildStepanovF3GaussSpec,
  buildStepanovF5OrdinarySpec,
  buildStepanovF7EisensteinSpec,
  buildThetaF3Z4SeesawSpec,
  buildThetaF5Z6SeesawSpec,
  buildThetaF7Z7SeesawSpec,
  buildThetaSeesawCertWitnessTerm,
  computeStepanovCertData,
  computeThetaSeesawCertData,
  installThetaStepanovTacticsOnly,
  mkStepanovWitnessDataTupleType,
  mkThetaWitnessDataTupleType,
} from '../../prebuilt/types/cas/theta_stepanov';
import { getLefschetzKernelGlobalEnv, installLefschetzBridge } from './lefschetz_bridge';

export function installThetaStepanovDefsWithCallback(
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
  const intNegRef = globalRef('DeRhamAlg._drIntNeg');
  const intMulRef = globalRef('DeRhamAlg._drIntMul');
  const intEqExactRef = globalRef('DeRhamAlg._drIntEqExact');

  const lenIntRef = globalRef('WeilAlg._wlLenInt');
  const nthIntRef = globalRef('WeilAlg._wlNthInt');
  const modIntFpRef = globalRef('WeilAlg._wlModIntToFp');
  const fpAddRef = globalRef('WeilAlg._wlFpAdd');
  const fpSubRef = globalRef('WeilAlg._wlFpSub');
  const fpMulRef = globalRef('WeilAlg._wlFpMul');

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
  const n6Lit = succ(n5Lit);
  const n7Lit = succ(n6Lit);
  const n8Lit = succ(n7Lit);
  const n9Lit = succ(n8Lit);
  const n27Lit = appG(natMulRef, n3Lit, n9Lit);
  const intZero = inl(natG, natG, zero);
  const intPos1 = inl(natG, natG, n1Lit);
  const intNeg1 = inr(natG, natG, zero);

  // 1. Basic `List Nat` & `Int` helpers
  defFn(
    'ThetaAlg._thLenNat',
    arrG(listNatTy, natG),
    lamG('xs', listNatTy, (xs) =>
      listElim(natG, '_thln', () => natG, zero, ['_h', '_t', 'ih'], (_h, _t, ih) => succ(ih), xs),
    ),
  );
  const lenNatRef = globalRef('ThetaAlg._thLenNat');

  defFn(
    'ThetaAlg._thNthNat',
    arrG(natG, arrG(listNatTy, natG)),
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          '_thnn',
          () => arrG(listNatTy, natG),
          lamG('xs', listNatTy, (xs) =>
            listElim(natG, '_thnn0', () => natG, zero, ['h', '_t', '_ih'], (h) => h, xs),
          ),
          ['_k', 'rec'],
          (_k, rec) =>
            lamG('xs', listNatTy, (xs) =>
              listElim(
                natG,
                '_thnns',
                () => natG,
                zero,
                ['_h', 't', '_ih'],
                (_h, t) => appG(rec, t),
                xs,
              ),
            ),
          idx,
        ),
      ),
    ),
  );
  const nthNatRef = globalRef('ThetaAlg._thNthNat');

  defFn(
    'ThetaAlg._thLastNat',
    arrG(listNatTy, natG),
    lamG('xs', listNatTy, (xs) =>
      appG(
        listElim(
          natG,
          '_thlast',
          () => arrG(natG, natG),
          lamG('defVal', natG, (defVal) => defVal),
          ['h', '_t', 'ih'],
          (h, _t, ih) => lamG('_defVal', natG, () => appG(ih, h)),
          xs,
        ),
        zero,
      ),
    ),
  );
  const lastNatRef = globalRef('ThetaAlg._thLastNat');

  defFn(
    'ThetaAlg._thAllLtNat',
    arrG(natG, arrG(listNatTy, boolG)),
    lamG('bound', natG, (bound) =>
      lamG('xs', listNatTy, (xs) =>
        listElim(
          natG,
          '_thalllt',
          () => boolG,
          boolTrue,
          ['h', '_t', 'ih'],
          (h, _t, ih) => bAnd(appG(natLtRef, h, bound), ih),
          xs,
        ),
      ),
    ),
  );
  const allLtNatRef = globalRef('ThetaAlg._thAllLtNat');

  defFn(
    'ThetaAlg._thAllZeroNat',
    arrG(listNatTy, boolG),
    lamG('xs', listNatTy, (xs) =>
      listElim(
        natG,
        '_thallz',
        () => boolG,
        boolTrue,
        ['h', '_t', 'ih'],
        (h, _t, ih) => bAnd(appG(natEqRef, h, zero), ih),
        xs,
      ),
    ),
  );
  const allZeroNatRef = globalRef('ThetaAlg._thAllZeroNat');

  defFn(
    'ThetaAlg._thIntSub',
    arrG(intTy, arrG(intTy, intTy)),
    lamG('a', intTy, (a) => lamG('b', intTy, (b) => appG(intAddRef, a, appG(intNegRef, b)))),
  );
  const intSubRef = globalRef('ThetaAlg._thIntSub');

  defFn(
    'ThetaAlg._thIntIsNonneg',
    arrG(intTy, boolG),
    lamG('z', intTy, (z) =>
      sumElim(
        natG,
        natG,
        '_thinneg',
        () => boolG,
        '_m',
        () => boolTrue,
        '_k',
        () => boolFalse,
        z,
      ),
    ),
  );
  const intIsNonnegRef = globalRef('ThetaAlg._thIntIsNonneg');

  // 2. Discrete Poisson Summation & Gauss Norm Helpers in `Z[C_n]` / `Z[C_p]`
  // `_thSpatialSubSum subStride signal rem` sums `signal[k * subStride]` for `k = 0..rem-1`
  defFn(
    'ThetaAlg._thSpatialSubSum',
    arrG(natG, arrG(listIntTy, arrG(natG, intTy))),
    lamG('s', natG, (s) =>
      lamG('sig', listIntTy, (sig) =>
        lamG('rem', natG, (rem) =>
          natElim(
            '_thsp',
            () => intTy,
            intZero,
            ['k', 'ih'],
            (k, ih) => appG(intAddRef, appG(nthIntRef, appG(natMulRef, k, s), sig), ih),
            rem,
          ),
        ),
      ),
    ),
  );
  const spatialSubSumRef = globalRef('ThetaAlg._thSpatialSubSum');

  // `_thFourierCoeffAtX n sig xi m remX`: sums `sig[x]` over `0 <= x < remX` where `(xi * x) mod n == m`
  defFn(
    'ThetaAlg._thFourierCoeffAtX',
    arrG(natG, arrG(listIntTy, arrG(natG, arrG(natG, arrG(natG, intTy))))),
    lamG('n', natG, (n) =>
      lamG('sig', listIntTy, (sig) =>
        lamG('xi', natG, (xi) =>
          lamG('m', natG, (m) =>
            lamG('remX', natG, (remX) =>
              natElim(
                '_thfcx',
                () => intTy,
                intZero,
                ['x', 'ih'],
                (x, ih) => {
                  const deg = appG(natModRef, appG(natMulRef, xi, x), n);
                  return ifBool(
                    intTy,
                    appG(natEqRef, deg, m),
                    appG(intAddRef, appG(nthIntRef, x, sig), ih),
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
  const fourierAtXRef = globalRef('ThetaAlg._thFourierCoeffAtX');

  // `_thDualSumAtFreq n d sig m remJ`: sums `_thFourierCoeffAtX n sig (j * d) m n` for `0 <= j < remJ`
  defFn(
    'ThetaAlg._thDualSumAtFreq',
    arrG(natG, arrG(natG, arrG(listIntTy, arrG(natG, arrG(natG, intTy))))),
    lamG('n', natG, (n) =>
      lamG('d', natG, (d) =>
        lamG('sig', listIntTy, (sig) =>
          lamG('m', natG, (m) =>
            lamG('remJ', natG, (remJ) =>
              natElim(
                '_thdsj',
                () => intTy,
                intZero,
                ['j', 'ih'],
                (j, ih) =>
                  appG(
                    intAddRef,
                    appG(fourierAtXRef, n, sig, appG(natMulRef, j, d), m, n),
                    ih,
                  ),
                remJ,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const dualSumAtFreqRef = globalRef('ThetaAlg._thDualSumAtFreq');

  // `_thCheckPoissonNonconstZero n s d sig cOff remM`: checks for `1 <= m < remM`:
  // if `m mod d == 0` then `dualSum(m) == cOff` else `dualSum(m) == 0`!
  defFn(
    'ThetaAlg._thCheckPoissonNonconstZero',
    arrG(natG, arrG(natG, arrG(natG, arrG(listIntTy, arrG(intTy, arrG(natG, boolG)))))),
    lamG('n', natG, (n) =>
      lamG('s', natG, (s) =>
        lamG('d', natG, (d) =>
          lamG('sig', listIntTy, (sig) =>
            lamG('cOff', intTy, (cOff) =>
              lamG('remM', natG, (remM) =>
                natElim(
                  '_thcpnz',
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
                          appG(dualSumAtFreqRef, n, d, sig, m, s),
                          ifBool(
                            intTy,
                            appG(natEqRef, appG(natModRef, m, d), zero),
                            cOff,
                            intZero,
                          ),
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
  );
  const checkPoissonNonconstRef = globalRef('ThetaAlg._thCheckPoissonNonconstZero');

  // Legendre symbol `\chi_p(a) \in {-1, 0, +1}` for `0 <= a < p`
  defFn(
    'ThetaAlg._thHasSqRootFp',
    arrG(natG, arrG(natG, arrG(natG, boolG))),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) =>
        lamG('remY', natG, (remY) =>
          natElim(
            '_thhsq',
            () => boolG,
            boolFalse,
            ['y', 'ih'],
            (y, ih) =>
              ifBool(
                boolG,
                appG(natEqRef, y, zero),
                ih,
                ifBool(boolG, appG(natEqRef, appG(fpMulRef, p, y, y), a), boolTrue, ih),
              ),
            remY,
          ),
        ),
      ),
    ),
  );
  const hasSqRootFpRef = globalRef('ThetaAlg._thHasSqRootFp');

  defFn(
    'ThetaAlg._thLegendreInt',
    arrG(natG, arrG(natG, intTy)),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) =>
        ifBool(
          intTy,
          appG(natEqRef, a, zero),
          intZero,
          ifBool(intTy, appG(hasSqRootFpRef, p, a, p), intPos1, intNeg1),
        ),
      ),
    ),
  );
  const legendreIntRef = globalRef('ThetaAlg._thLegendreInt');

  // Cyclic correlation `C_k = \sum_{a=0}^{p-1} \chi_p(a) \chi_p((a + p - k) mod p)`
  // (`G(X) \overline{G}(X) = \sum_{a,b} \chi_p(a) \chi_p(b) X^{(a - b) mod p}`)
  defFn(
    'ThetaAlg._thGaussCorrAt',
    arrG(natG, arrG(natG, arrG(natG, intTy))),
    lamG('p', natG, (p) =>
      lamG('k', natG, (k) =>
        lamG('remA', natG, (remA) =>
          natElim(
            '_thgca',
            () => intTy,
            intZero,
            ['a', 'ih'],
            (a, ih) => {
              const bIdx = appG(fpSubRef, p, a, k);
              const prod = appG(
                intMulRef,
                appG(legendreIntRef, p, a),
                appG(legendreIntRef, p, bIdx),
              );
              return appG(intAddRef, prod, ih);
            },
            remA,
          ),
        ),
      ),
    ),
  );
  const gaussCorrAtRef = globalRef('ThetaAlg._thGaussCorrAt');

  defFn(
    'ThetaAlg._thCheckGaussNonconst',
    arrG(natG, arrG(intTy, arrG(natG, boolG))),
    lamG('p', natG, (p) =>
      lamG('c1Val', intTy, (c1Val) =>
        lamG('remK', natG, (remK) =>
          natElim(
            '_thcgnc',
            () => boolG,
            boolTrue,
            ['k', 'ih'],
            (k, ih) =>
              ifBool(
                boolG,
                appG(natEqRef, k, zero),
                ih,
                bAnd(appG(intEqExactRef, appG(gaussCorrAtRef, p, k, p), c1Val), ih),
              ),
            remK,
          ),
        ),
      ),
    ),
  );
  const checkGaussNonconstRef = globalRef('ThetaAlg._thCheckGaussNonconst');

  // 3. Packed `ThetaAlg.ThetaSeesawCert` Verifier
  const thetaDataTy = mkThetaWitnessDataTupleType();
  defFn('ThetaAlg._thThetaWitnessDataTy', grpd0, thetaDataTy);
  const thetaDataTyRef = globalRef('ThetaAlg._thThetaWitnessDataTy');

  defFn(
    'ThetaAlg._thVerifyThetaPacked',
    arrG(
      listNatTy,
      arrG(
        listIntTy,
        arrG(listIntTy, arrG(listIntTy, arrG(listIntTy, arrG(thetaDataTyRef, boolG)))),
      ),
    ),
    lamG('modSpec', listNatTy, (modSpec) =>
      lamG('sig', listIntTy, (sig) =>
        lamG('gram', listIntTy, (gram) =>
          lamG('seesaw', listIntTy, (seesaw) =>
            lamG('summary', listIntTy, (summary) =>
              lamG('w', thetaDataTyRef, (w) => {
                const p = appG(nthNatRef, zero, modSpec);
                const n = appG(nthNatRef, n1Lit, modSpec);
                const s = appG(nthNatRef, n2Lit, modSpec);
                const d = fstG(w);
                const sqTuple = fstG(sndG(w));
                const s0 = fstG(sqTuple);
                const s1 = fstG(sndG(sqTuple));
                const s2 = fstG(sndG(sndG(sqTuple)));
                const s3 = sndG(sndG(sndG(sqTuple)));
                const adjTuple = sndG(sndG(w));
                const a00 = fstG(adjTuple);
                const a01 = fstG(sndG(adjTuple));
                const a10 = fstG(sndG(sndG(adjTuple)));
                const a11 = sndG(sndG(sndG(adjTuple)));

                // Poisson check
                const spatialScaled = appG(
                  intMulRef,
                  inl(natG, natG, s),
                  appG(spatialSubSumRef, s, sig, d),
                );
                const cOff = appG(dualSumAtFreqRef, n, d, sig, d, s);
                const fourier0Reduced = appG(
                  intSubRef,
                  appG(dualSumAtFreqRef, n, d, sig, zero, s),
                  cOff,
                );

                // Gauss norm check
                const gaussC0 = appG(gaussCorrAtRef, p, zero, p);
                const gaussC1 = appG(gaussCorrAtRef, p, n1Lit, p);
                const gaussNormVal = appG(intSubRef, gaussC0, gaussC1);

                // Fock-Gram PSD check
                const g00 = appG(nthIntRef, zero, gram);
                const g01 = appG(nthIntRef, n1Lit, gram);
                const g10 = appG(nthIntRef, n2Lit, gram);
                const g11 = appG(nthIntRef, n3Lit, gram);
                const gramDet = appG(
                  intSubRef,
                  appG(intMulRef, g00, g11),
                  appG(intMulRef, g01, g10),
                );
                const sumFourSq = appG(
                  natAddRef,
                  appG(natAddRef, appG(natMulRef, s0, s0), appG(natMulRef, s1, s1)),
                  appG(natAddRef, appG(natMulRef, s2, s2), appG(natMulRef, s3, s3)),
                );

                // Rallis seesaw check
                const k00 = appG(nthIntRef, zero, seesaw);
                const k01 = appG(nthIntRef, n1Lit, seesaw);
                const k10 = appG(nthIntRef, n2Lit, seesaw);
                const k11 = appG(nthIntRef, n3Lit, seesaw);
                const u0 = appG(nthIntRef, n4Lit, seesaw);
                const u1 = appG(nthIntRef, n5Lit, seesaw);
                const v0 = appG(nthIntRef, n6Lit, seesaw);
                const v1 = appG(nthIntRef, n7Lit, seesaw);
                const lhsSeesaw = appG(
                  intAddRef,
                  appG(
                    intMulRef,
                    appG(intAddRef, appG(intMulRef, k00, u0), appG(intMulRef, k01, u1)),
                    v0,
                  ),
                  appG(
                    intMulRef,
                    appG(intAddRef, appG(intMulRef, k10, u0), appG(intMulRef, k11, u1)),
                    v1,
                  ),
                );
                const rhsSeesaw = appG(
                  intAddRef,
                  appG(
                    intMulRef,
                    u0,
                    appG(intAddRef, appG(intMulRef, a00, v0), appG(intMulRef, a01, v1)),
                  ),
                  appG(
                    intMulRef,
                    u1,
                    appG(intAddRef, appG(intMulRef, a10, v0), appG(intMulRef, a11, v1)),
                  ),
                );

                return bAndAll([
                  appG(natEqRef, appG(lenNatRef, modSpec), n3Lit),
                  appG(natEqRef, appG(lenIntRef, sig), n),
                  appG(natEqRef, appG(lenIntRef, gram), n4Lit),
                  appG(natEqRef, appG(lenIntRef, seesaw), n8Lit),
                  appG(natEqRef, appG(lenIntRef, summary), n4Lit),
                  appG(isPrimeNatRef, p),
                  appG(natLtRef, n2Lit, p),
                  appG(natLtRef, n1Lit, n),
                  appG(isPrimeNatRef, s),
                  appG(natLtRef, zero, d),
                  appG(natEqRef, appG(natMulRef, s, d), n),
                  appG(intEqExactRef, fourier0Reduced, spatialScaled),
                  appG(intEqExactRef, spatialScaled, appG(nthIntRef, zero, summary)),
                  appG(checkPoissonNonconstRef, n, s, d, sig, cOff, n),
                  appG(intEqExactRef, gaussNormVal, inl(natG, natG, p)),
                  appG(intEqExactRef, gaussNormVal, appG(nthIntRef, n1Lit, summary)),
                  appG(checkGaussNonconstRef, p, gaussC1, p),
                  appG(intEqExactRef, g01, g10),
                  appG(intIsNonnegRef, g00),
                  appG(intIsNonnegRef, g11),
                  appG(intIsNonnegRef, gramDet),
                  appG(natEqRef, appG(intAbsRef, gramDet), sumFourSq),
                  appG(intEqExactRef, gramDet, appG(nthIntRef, n2Lit, summary)),
                  appG(intEqExactRef, a00, k00),
                  appG(intEqExactRef, a01, k10),
                  appG(intEqExactRef, a10, k01),
                  appG(intEqExactRef, a11, k11),
                  appG(intEqExactRef, lhsSeesaw, rhsSeesaw),
                  appG(intEqExactRef, lhsSeesaw, appG(nthIntRef, n3Lit, summary)),
                ]);
              }),
            ),
          ),
        ),
      ),
    ),
  );
  const verifyThetaRef = globalRef('ThetaAlg._thVerifyThetaPacked');

  defFn(
    'ThetaAlg.ThetaSeesawCert',
    piG('modSpec', listNatTy, () =>
      piG('sig', listIntTy, () =>
        piG('gram', listIntTy, () =>
          piG('seesaw', listIntTy, () => piG('summary', listIntTy, () => grpd0)),
        ),
      ),
    ),
    lamG('modSpec', listNatTy, (modSpec) =>
      lamG('sig', listIntTy, (sig) =>
        lamG('gram', listIntTy, (gram) =>
          lamG('seesaw', listIntTy, (seesaw) =>
            lamG('summary', listIntTy, (summary) =>
              sigmaG('w', thetaDataTyRef, (w) =>
                eqG(
                  boolG,
                  appG(verifyThetaRef, modSpec, sig, gram, seesaw, summary, w),
                  boolTrue,
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );

  // 4. Truncated Hasse-Jet & Curve Locus Helpers for `ThetaAlg.StepanovCert`
  defFn(
    'ThetaAlg._thZeroJet',
    arrG(natG, listNatTy),
    lamG('m', natG, (m) =>
      natElim('_thzj', () => listNatTy, nil(natG), ['_k', 'ih'], (_k, ih) => cons(natG, zero, ih), m),
    ),
  );
  const zeroJetRef = globalRef('ThetaAlg._thZeroJet');

  // `_thJetShiftTail p x0 jet prev`: for `[d_1, ..., d_{m-1}]` and `prev = d_0`, computes
  // `[(x0 * d_1 + d_0) mod p, (x0 * d_2 + d_1) mod p, ...]`
  defFn(
    'ThetaAlg._thJetShiftTail',
    arrG(natG, arrG(natG, arrG(listNatTy, arrG(natG, listNatTy)))),
    lamG('p', natG, (p) =>
      lamG('x0', natG, (x0) =>
        lamG('ds', listNatTy, (ds) =>
          appG(
            listElim(
              natG,
              '_thjst',
              () => arrG(natG, listNatTy),
              lamG('_prev', natG, () => nil(natG)),
              ['dCur', '_rest', 'ih'],
              (dCur, _rest, ih) =>
                lamG('prev', natG, (prev) =>
                  cons(
                    natG,
                    appG(fpAddRef, p, appG(fpMulRef, p, x0, dCur), prev),
                    appG(ih, dCur),
                  ),
                ),
              ds,
            ),
          ),
        ),
      ),
    ),
  );
  const jetShiftTailRef = globalRef('ThetaAlg._thJetShiftTail');

  defFn(
    'ThetaAlg._thJetHornerStep',
    arrG(natG, arrG(natG, arrG(natG, arrG(listNatTy, listNatTy)))),
    lamG('p', natG, (p) =>
      lamG('x0', natG, (x0) =>
        lamG('c', natG, (c) =>
          lamG('jet', listNatTy, (jet) =>
            listElim(
              natG,
              '_thjhs',
              () => listNatTy,
              nil(natG),
              ['d0', 'ds', '_ih'],
              (d0, ds) =>
                cons(
                  natG,
                  appG(fpAddRef, p, c, appG(fpMulRef, p, x0, d0)),
                  appG(jetShiftTailRef, p, x0, ds, d0),
                ),
              jet,
            ),
          ),
        ),
      ),
    ),
  );
  const jetHornerStepRef = globalRef('ThetaAlg._thJetHornerStep');

  defFn(
    'ThetaAlg._thEvalHasseJet',
    arrG(natG, arrG(natG, arrG(natG, arrG(listNatTy, listNatTy)))),
    lamG('p', natG, (p) =>
      lamG('x0', natG, (x0) =>
        lamG('mult', natG, (mult) =>
          lamG('coeffs', listNatTy, (coeffs) =>
            listElim(
              natG,
              '_thehj',
              () => listNatTy,
              appG(zeroJetRef, mult),
              ['c', '_cs', 'ih'],
              (c, _cs, ih) => appG(jetHornerStepRef, p, x0, c, ih),
              coeffs,
            ),
          ),
        ),
      ),
    ),
  );
  const evalHasseJetRef = globalRef('ThetaAlg._thEvalHasseJet');

  // Count `y \in 0..p-1` with `y^2 \equiv rhs (mod p)`
  defFn(
    'ThetaAlg._thCountYSqFp',
    arrG(natG, arrG(natG, arrG(natG, natG))),
    lamG('p', natG, (p) =>
      lamG('rhs', natG, (rhs) =>
        lamG('remY', natG, (remY) =>
          natElim(
            '_thcys',
            () => natG,
            zero,
            ['y', 'ih'],
            (y, ih) =>
              ifBool(natG, appG(natEqRef, appG(fpMulRef, p, y, y), rhs), succ(ih), ih),
            remY,
          ),
        ),
      ),
    ),
  );
  const countYSqFpRef = globalRef('ThetaAlg._thCountYSqFp');

  defFn(
    'ThetaAlg._thCubicRhsFp',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, natG)))),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) =>
        lamG('b', natG, (b) =>
          lamG('x', natG, (x) => {
            const x2 = appG(fpMulRef, p, x, x);
            const x3 = appG(fpMulRef, p, x2, x);
            return appG(fpAddRef, p, appG(fpAddRef, p, x3, appG(fpMulRef, p, a, x)), b);
          }),
        ),
      ),
    ),
  );
  const cubicRhsFpRef = globalRef('ThetaAlg._thCubicRhsFp');

  defFn(
    'ThetaAlg._thCountLocusFp',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, natG)))),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) =>
        lamG('b', natG, (b) =>
          lamG('remX', natG, (remX) =>
            natElim(
              '_thclfp',
              () => natG,
              zero,
              ['x', 'ih'],
              (x, ih) => {
                const yc = appG(countYSqFpRef, p, appG(cubicRhsFpRef, p, a, b, x), p);
                return ifBool(natG, appG(natLtRef, zero, yc), succ(ih), ih);
              },
              remX,
            ),
          ),
        ),
      ),
    ),
  );
  const countLocusFpRef = globalRef('ThetaAlg._thCountLocusFp');

  defFn(
    'ThetaAlg._thCountAffineCubicFp',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, natG)))),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) =>
        lamG('b', natG, (b) =>
          lamG('remX', natG, (remX) =>
            natElim(
              '_thcacfp',
              () => natG,
              zero,
              ['x', 'ih'],
              (x, ih) =>
                appG(
                  natAddRef,
                  appG(countYSqFpRef, p, appG(cubicRhsFpRef, p, a, b, x), p),
                  ih,
                ),
              remX,
            ),
          ),
        ),
      ),
    ),
  );
  const countAffineCubicFpRef = globalRef('ThetaAlg._thCountAffineCubicFp');

  defFn(
    'ThetaAlg._thCheckHasseOnLocus',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(listNatTy, arrG(natG, boolG)))))),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) =>
        lamG('b', natG, (b) =>
          lamG('mult', natG, (mult) =>
            lamG('coeffs', listNatTy, (coeffs) =>
              lamG('remX', natG, (remX) =>
                natElim(
                  '_thchol',
                  () => boolG,
                  boolTrue,
                  ['x', 'ih'],
                  (x, ih) => {
                    const yc = appG(countYSqFpRef, p, appG(cubicRhsFpRef, p, a, b, x), p);
                    return ifBool(
                      boolG,
                      appG(natLtRef, zero, yc),
                      bAnd(
                        appG(allZeroNatRef, appG(evalHasseJetRef, p, x, mult, coeffs)),
                        ih,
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
    ),
  );
  const checkHasseOnLocusRef = globalRef('ThetaAlg._thCheckHasseOnLocus');

  // 5. Packed `ThetaAlg.StepanovCert` Verifier
  const stepanovDataTy = mkStepanovWitnessDataTupleType();
  defFn('ThetaAlg._thStepanovWitnessDataTy', grpd0, stepanovDataTy);
  const stepanovDataTyRef = globalRef('ThetaAlg._thStepanovWitnessDataTy');

  defFn(
    'ThetaAlg._thVerifyStepanovPacked',
    arrG(natG, arrG(listIntTy, arrG(natG, arrG(listIntTy, arrG(stepanovDataTyRef, boolG))))),
    lamG('p', natG, (p) =>
      lamG('cubicAB', listIntTy, (cubicAB) =>
        lamG('mult', natG, (mult) =>
          lamG('summary', listIntTy, (summary) =>
            lamG('w', stepanovDataTyRef, (w) => {
              const discInv = fstG(w);
              const qDisc = fstG(sndG(w));
              const polyCoeffs = fstG(sndG(sndG(w)));
              const degSlack = fstG(sndG(sndG(sndG(w))));
              const sqTuple = sndG(sndG(sndG(sndG(w))));
              const s0 = fstG(sqTuple);
              const s1 = fstG(sndG(sqTuple));
              const s2 = fstG(sndG(sndG(sqTuple)));
              const s3 = sndG(sndG(sndG(sqTuple)));

              const aFp = appG(modIntFpRef, p, appG(nthIntRef, zero, cubicAB));
              const bFp = appG(modIntFpRef, p, appG(nthIntRef, n1Lit, cubicAB));
              const a3 = appG(fpMulRef, p, aFp, appG(fpMulRef, p, aFp, aFp));
              const b2 = appG(fpMulRef, p, bFp, bFp);
              const term4a3 = appG(fpMulRef, p, appG(natModRef, n4Lit, p), a3);
              const term27b2 = appG(fpMulRef, p, appG(natModRef, n27Lit, p), b2);
              const disc = appG(fpSubRef, p, zero, appG(fpAddRef, p, term4a3, term27b2));

              const nLocus = appG(countLocusFpRef, p, aFp, bFp, p);
              const nProj = succ(appG(countAffineCubicFpRef, p, aFp, bFp, p));
              const nLocusClaim = appG(nthIntRef, zero, summary);
              const nProjClaim = appG(nthIntRef, n1Lit, summary);
              const apClaim = appG(nthIntRef, n2Lit, summary);
              const degClaim = appG(nthIntRef, n3Lit, summary);
              const degNat = appG(intAbsRef, degClaim);
              const leadCoeff = appG(lastNatRef, polyCoeffs);

              const absAp = appG(intAbsRef, apClaim);
              const apSq = appG(natMulRef, absAp, absAp);
              const sumFourSq = appG(
                natAddRef,
                appG(natAddRef, appG(natMulRef, s0, s0), appG(natMulRef, s1, s1)),
                appG(natAddRef, appG(natMulRef, s2, s2), appG(natMulRef, s3, s3)),
              );

              return bAndAll([
                appG(isPrimeNatRef, p),
                appG(natLtRef, n2Lit, p),
                appG(natEqRef, appG(lenIntRef, cubicAB), n2Lit),
                appG(natEqRef, appG(lenIntRef, summary), n4Lit),
                appG(natLtRef, n1Lit, mult),
                appG(natLtRef, discInv, p),
                appG(
                  natEqRef,
                  appG(natMulRef, disc, discInv),
                  succ(appG(natMulRef, p, qDisc)),
                ),
                appG(intIsNonnegRef, degClaim),
                appG(natEqRef, appG(lenNatRef, polyCoeffs), succ(degNat)),
                appG(allLtNatRef, p, polyCoeffs),
                appG(natLtRef, zero, leadCoeff),
                appG(
                  natEqRef,
                  appG(natAddRef, appG(natMulRef, mult, nLocus), degSlack),
                  degNat,
                ),
                appG(checkHasseOnLocusRef, p, aFp, bFp, mult, polyCoeffs, p),
                appG(intEqExactRef, nLocusClaim, inl(natG, natG, nLocus)),
                appG(intEqExactRef, nProjClaim, inl(natG, natG, nProj)),
                appG(
                  intEqExactRef,
                  appG(intAddRef, apClaim, nProjClaim),
                  inl(natG, natG, succ(p)),
                ),
                appG(natEqRef, appG(natAddRef, apSq, sumFourSq), appG(natMulRef, n4Lit, p)),
              ]);
            }),
          ),
        ),
      ),
    ),
  );
  const verifyStepanovRef = globalRef('ThetaAlg._thVerifyStepanovPacked');

  defFn(
    'ThetaAlg.StepanovCert',
    piG('p', natG, () =>
      piG('cubicAB', listIntTy, () => piG('mult', natG, () => piG('summary', listIntTy, () => grpd0))),
    ),
    lamG('p', natG, (p) =>
      lamG('cubicAB', listIntTy, (cubicAB) =>
        lamG('mult', natG, (mult) =>
          lamG('summary', listIntTy, (summary) =>
            sigmaG('w', stepanovDataTyRef, (w) =>
              eqG(boolG, appG(verifyStepanovRef, p, cubicAB, mult, summary, w), boolTrue),
            ),
          ),
        ),
      ),
    ),
  );
}

let _cachedThetaStepanovGlobals: GlobalEnv | null = null;

export function getThetaStepanovKernelGlobalEnv(): GlobalEnv {
  if (_cachedThetaStepanovGlobals !== null) return _cachedThetaStepanovGlobals;
  let g = getLefschetzKernelGlobalEnv();
  installThetaStepanovDefsWithCallback((fullName, ty, body) => {
    if (!g.has(fullName)) {
      g = declareDef(g, fullName, ty, body);
    }
  });
  _cachedThetaStepanovGlobals = g;
  return g;
}

export function installThetaStepanovBridge(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('WeilAlg.WeilTraceCert')) {
    installLefschetzBridge(env);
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

  if (!env.tryGetDeclExact('ThetaAlg.ThetaSeesawCert')) {
    installThetaStepanovDefsWithCallback(defCore);
  }

  if (!env.tryGetDeclExact('ThetaAlg.theta_f5_z6_seesaw_cert')) {
    for (const [name, spec] of [
      ['ThetaAlg.theta_f3_z4_seesaw_cert', buildThetaF3Z4SeesawSpec()],
      ['ThetaAlg.theta_f5_z6_seesaw_cert', buildThetaF5Z6SeesawSpec()],
      ['ThetaAlg.theta_f7_z7_seesaw_cert', buildThetaF7Z7SeesawSpec()],
    ] as const) {
      const s = computeThetaSeesawCertData(
        spec.modSpec,
        spec.signal,
        spec.gramFlat,
        spec.seesawSpec,
      );
      const w = buildThetaSeesawCertWitnessTerm(s);
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  if (!env.tryGetDeclExact('ThetaAlg.stepanov_f5_ordinary_cert')) {
    for (const [name, spec] of [
      ['ThetaAlg.stepanov_f3_gauss_cert', buildStepanovF3GaussSpec()],
      ['ThetaAlg.stepanov_f5_ordinary_cert', buildStepanovF5OrdinarySpec()],
      ['ThetaAlg.stepanov_f7_eisenstein_cert', buildStepanovF7EisensteinSpec()],
      ['ThetaAlg.stepanov_f11_curve_cert', buildStepanovF11CurveSpec()],
    ] as const) {
      const s = computeStepanovCertData(spec.p, spec.cubicAB, spec.mult);
      const w = buildStepanovCertWitnessTerm(s);
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  installThetaStepanovTacticsOnly(env);
  return env;
}

export function certifyThetaSeesawInKernel(
  modSpec: readonly number[],
  signal: readonly (number | bigint)[],
  gramFlat: readonly (number | bigint)[],
  seesawSpec: readonly (number | bigint)[],
  theoremName = '__cas_theta_cert',
  overrides?: ForgedThetaSeesawOverrides,
): {
  readonly solved: ThetaSeesawCertResult;
  readonly checkedEnv: GlobalEnv;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeThetaSeesawCertData(modSpec, signal, gramFlat, seesawSpec);
  const { certTypeTerm, certProofTerm } = buildThetaSeesawCertWitnessTerm(solved, overrides);
  const checkedEnv = declareTheorem(
    getThetaStepanovKernelGlobalEnv(),
    theoremName,
    certTypeTerm,
    certProofTerm,
  );
  return { solved, checkedEnv, certTypeTerm, certProofTerm };
}

export function certifyStepanovInKernel(
  p: number,
  cubicAB: readonly (number | bigint)[],
  mult: number,
  theoremName = '__cas_stepanov_cert',
  overrides?: ForgedStepanovOverrides,
): {
  readonly solved: StepanovCertResult;
  readonly checkedEnv: GlobalEnv;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeStepanovCertData(p, cubicAB, mult);
  const { certTypeTerm, certProofTerm } = buildStepanovCertWitnessTerm(solved, overrides);
  const checkedEnv = declareTheorem(
    getThetaStepanovKernelGlobalEnv(),
    theoremName,
    certTypeTerm,
    certProofTerm,
  );
  return { solved, checkedEnv, certTypeTerm, certProofTerm };
}
