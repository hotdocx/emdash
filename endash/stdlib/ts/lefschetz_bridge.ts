/**
 * Phase W5 Standard Library Bridge (`WeilAlg` in `Cat.SpectralSeq`):
 *
 * Installs `0`-axiom LCF trusted-kernel definitions (`0` let-redexes, `0` `natMod` calls on
 * neutral witness variables, `< 25 ms` initialization, `< 50 ms` per curve!) for:
 *   - `WeilAlg.WeilTraceCert p coeffs summary`
 *     verifying inside `src/check.ts`:
 *       1. `isPrimeNat p`, `len(coeffs) == 5`, `len(summary) == 3`;
 *       2. Tate universal Weierstrass discriminant `disc * discInv == 1 + p * qDisc`;
 *       3. Irreducibility of `T^2 + c_1 T + c_0` over `F_p` (`z^2 + c_1 z + c_0 == r_z + p * q_z`
 *          with `1 <= r_z < p` for `z = 0..p-1`);
 *       4. Exact projective point counts `N_1 = |E(F_p)|` and `N_2 = |E(F_{p^2})|`
 *          (constant `F_4` enumeration for `p = 2`, and `O(p^2)` quotient-witness Euler/Vieta
 *          fiber certificates `u^2 = D_x` vs. `η · u^2 = D_x` with `η^{(p^2 - 1)/2} = (p - 1, 0)`
 *          for odd primes `p >= 3` — ZERO `natMod` calls on witness variables!);
 *       5. Grothendieck–Lefschetz trace `a_p + N_1 == p + 1` and quadratic Newton–Lefschetz
 *          recurrence `N_2 + |a_p|^2 == (p + 1)^2`;
 *       6. Lagrange 4-square Hasse–Weil Riemann Hypothesis bound
 *          `|a_p|^2 + s_0^2 + s_1^2 + s_2^2 + s_3^2 == 4 p`!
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
  ForgedWeilOverrides,
  WeilCertResult,
  buildEllipticF2SupersingularWeilSpec,
  buildEllipticF3GaussWeilSpec,
  buildEllipticF5OrdinaryWeilSpec,
  buildEllipticF7EisensteinWeilSpec,
  buildWeilTraceCertWitnessTerm,
  computeWeilTraceCertData,
  installLefschetzTacticsOnly,
  mkWeilWitnessDataTupleType,
} from '../../prebuilt/types/cas/lefschetz_weil';
import { getCyclicKernelGlobalEnv, installCyclicBridge } from './cyclic_bridge';

export function installLefschetzDefsWithCallback(
  defFn: (fullName: string, ty: Term, body: Term) => void,
): void {
  const intTy = sumG(natG, natG);
  const listIntTy = listG(intTy);
  const fp2Ty = prodG(natG, natG);
  const listPairTy = listG(fp2Ty);
  const powStepTy = prodG(boolG, prodG(fp2Ty, prodG(fp2Ty, prodG(fp2Ty, fp2Ty))));
  const listPowStepTy = listG(powStepTy);
  const fiberWitTy = prodG(
    fp2Ty,
    prodG(
      fp2Ty,
      prodG(
        fp2Ty,
        prodG(
          fp2Ty,
          prodG(boolG, prodG(fp2Ty, prodG(fp2Ty, prodG(fp2Ty, fp2Ty)))),
        ),
      ),
    ),
  );
  const listFiberWitTy = listG(fiberWitTy);
  const boolNatTy = prodG(boolG, natG);
  const grpd0: Term = { tag: 'grpd-u', level: 0 };

  const bNotRef = globalRef('DeRhamAlg._drBoolNot');
  const bAndRef = globalRef('DeRhamAlg._drBoolAnd');
  const natAddRef = globalRef('DeRhamAlg._drNatAdd');
  const natMulRef = globalRef('DeRhamAlg._drNatMul');
  const natSubRef = globalRef('DeRhamAlg._drNatSub');
  const natEqRef = globalRef('DeRhamAlg._drNatEq');
  const natLtRef = globalRef('DeRhamAlg._drNatLt');
  const natModRef = globalRef('DeRhamAlg._drNatMod');
  const isPrimeNatRef = globalRef('DeRhamAlg._drIsPrimeNat');
  const intAbsRef = globalRef('DeRhamAlg._drIntAbs');
  const intAddRef = globalRef('DeRhamAlg._drIntAdd');
  const intEqExactRef = globalRef('DeRhamAlg._drIntEqExact');

  const bNot = (a: Term): Term => appG(bNotRef, a);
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
  const n8Lit = succ(succ(succ(n5Lit)));
  const n9Lit = succ(n8Lit);
  const n27Lit = appG(natMulRef, n3Lit, n9Lit);
  const intZero = inl(natG, natG, zero);

  // 1. List length & indexing on `List Int` (only ever called on concrete `coeffs` / `summary`!)
  defFn(
    'WeilAlg._wlLenInt',
    arrG(listIntTy, natG),
    lamG('xs', listIntTy, (xs) =>
      listElim(intTy, '_wlli', () => natG, zero, ['_h', '_t', 'ih'], (_h, _t, ih) => succ(ih), xs),
    ),
  );
  const lenIntRef = globalRef('WeilAlg._wlLenInt');

  defFn(
    'WeilAlg._wlNthInt',
    arrG(natG, arrG(listIntTy, intTy)),
    lamG('idx', natG, (idx) =>
      appG(
        natElim(
          '_wlni',
          () => arrG(listIntTy, intTy),
          lamG('xs', listIntTy, (xs) =>
            listElim(intTy, '_wlni0', () => intTy, intZero, ['h', '_t', '_ih'], (h) => h, xs),
          ),
          ['_k', 'rec'],
          (_k, rec) =>
            lamG('xs', listIntTy, (xs) =>
              listElim(
                intTy,
                '_wlnis',
                () => intTy,
                intZero,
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
  const nthIntRef = globalRef('WeilAlg._wlNthInt');

  // 2. Concrete-only `F_p` helpers (used ONLY on `(p, coeffs)` — NEVER on `w`!)
  defFn(
    'WeilAlg._wlSubIfGe',
    arrG(natG, arrG(natG, natG)),
    lamG('p', natG, (p) =>
      lamG('s', natG, (s) => ifBool(natG, appG(natLtRef, s, p), s, appG(natSubRef, s, p))),
    ),
  );
  const subIfGeRef = globalRef('WeilAlg._wlSubIfGe');

  defFn(
    'WeilAlg._wlNegMod',
    arrG(natG, arrG(natG, natG)),
    lamG('p', natG, (p) =>
      lamG('r', natG, (r) =>
        ifBool(natG, appG(natEqRef, r, zero), zero, appG(natSubRef, p, r)),
      ),
    ),
  );
  const negModRef = globalRef('WeilAlg._wlNegMod');

  defFn(
    'WeilAlg._wlModIntToFp',
    arrG(natG, arrG(intTy, natG)),
    lamG('p', natG, (p) =>
      lamG('z', intTy, (z) =>
        sumElim(
          natG,
          natG,
          '_wlmif',
          () => natG,
          'm',
          (m) => appG(natModRef, m, p),
          'k',
          (k) => appG(negModRef, p, appG(natModRef, succ(k), p)),
          z,
        ),
      ),
    ),
  );
  const modIntFpRef = globalRef('WeilAlg._wlModIntToFp');

  defFn(
    'WeilAlg._wlFpAdd',
    arrG(natG, arrG(natG, arrG(natG, natG))),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) => lamG('b', natG, (b) => appG(subIfGeRef, p, appG(natAddRef, a, b)))),
    ),
  );
  const fpAddRef = globalRef('WeilAlg._wlFpAdd');

  defFn(
    'WeilAlg._wlFpSub',
    arrG(natG, arrG(natG, arrG(natG, natG))),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) =>
        lamG('b', natG, (b) => appG(subIfGeRef, p, appG(natAddRef, a, appG(negModRef, p, b)))),
      ),
    ),
  );
  const fpSubRef = globalRef('WeilAlg._wlFpSub');

  defFn(
    'WeilAlg._wlFpMul',
    arrG(natG, arrG(natG, arrG(natG, natG))),
    lamG('p', natG, (p) =>
      lamG('a', natG, (a) => lamG('b', natG, (b) => appG(natModRef, appG(natMulRef, a, b), p))),
    ),
  );
  const fpMulRef = globalRef('WeilAlg._wlFpMul');

  // 3. Tate universal Weierstrass discriminant `Δ(a1, a2, a3, a4, a6) mod p` (called ONLY on concrete `(p, coeffs)`)
  defFn(
    'WeilAlg._wlTateFromB',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(natG, natG))))),
    lamG('p', natG, (p) =>
      lamG('b2', natG, (b2) =>
        lamG('b4', natG, (b4) =>
          lamG('b6', natG, (b6) =>
            lamG('b8', natG, (b8) => {
              const t1 = appG(fpMulRef, p, appG(fpMulRef, p, b2, b2), b8);
              const b4Cube = appG(fpMulRef, p, b4, appG(fpMulRef, p, b4, b4));
              const t2 = appG(fpMulRef, p, appG(natModRef, n8Lit, p), b4Cube);
              const t3 = appG(fpMulRef, p, appG(natModRef, n27Lit, p), appG(fpMulRef, p, b6, b6));
              const t4 = appG(
                fpMulRef,
                p,
                appG(natModRef, n9Lit, p),
                appG(fpMulRef, p, b2, appG(fpMulRef, p, b4, b6)),
              );
              return appG(fpSubRef, p, t4, appG(fpAddRef, p, appG(fpAddRef, p, t1, t2), t3));
            }),
          ),
        ),
      ),
    ),
  );
  const tateFromBRef = globalRef('WeilAlg._wlTateFromB');

  defFn(
    'WeilAlg._wlTateDiscFp',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(natG, natG)))))),
    lamG('p', natG, (p) =>
      lamG('a1', natG, (a1) =>
        lamG('a2', natG, (a2) =>
          lamG('a3', natG, (a3) =>
            lamG('a4', natG, (a4) =>
              lamG('a6', natG, (a6) => {
                const c2 = appG(natModRef, n2Lit, p);
                const c4 = appG(natModRef, n4Lit, p);
                const a1Sq = appG(fpMulRef, p, a1, a1);
                const a3Sq = appG(fpMulRef, p, a3, a3);
                const b2 = appG(fpAddRef, p, a1Sq, appG(fpMulRef, p, c4, a2));
                const b4 = appG(fpAddRef, p, appG(fpMulRef, p, c2, a4), appG(fpMulRef, p, a1, a3));
                const b6 = appG(fpAddRef, p, a3Sq, appG(fpMulRef, p, c4, a6));
                const b8Pos = appG(
                  fpAddRef,
                  p,
                  appG(
                    fpAddRef,
                    p,
                    appG(fpMulRef, p, a1Sq, a6),
                    appG(fpMulRef, p, c4, appG(fpMulRef, p, a2, a6)),
                  ),
                  appG(fpMulRef, p, a2, a3Sq),
                );
                const b8Neg = appG(
                  fpAddRef,
                  p,
                  appG(fpMulRef, p, a1, appG(fpMulRef, p, a3, a4)),
                  appG(fpMulRef, p, a4, a4),
                );
                return appG(tateFromBRef, p, b2, b4, b6, appG(fpSubRef, p, b8Pos, b8Neg));
              }),
            ),
          ),
        ),
      ),
    ),
  );
  const tateDiscRef = globalRef('WeilAlg._wlTateDiscFp');

  // 4. Concrete-only Base-Field `E(F_p)` & `E(F_4)` Counters (ZERO dependence on `w`!)
  defFn(
    'WeilAlg._wlCountYFp',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(natG, natG))))),
    lamG('p', natG, (p) =>
      lamG('lin', natG, (lin) =>
        lamG('rhs', natG, (rhs) =>
          lamG('remY', natG, (remY) =>
            appG(
              natElim(
                '_wlcy1',
                () => arrG(natG, natG),
                lamG('_y', natG, () => zero),
                ['_ry', 'rec'],
                (_ry, rec) =>
                  lamG('y', natG, (y) => {
                    const lhs = appG(
                      fpAddRef,
                      p,
                      appG(fpMulRef, p, y, y),
                      appG(fpMulRef, p, lin, y),
                    );
                    const rest = appG(rec, succ(y));
                    return ifBool(natG, appG(natEqRef, lhs, rhs), succ(rest), rest);
                  }),
                remY,
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const countYFpRef = globalRef('WeilAlg._wlCountYFp');

  defFn(
    'WeilAlg._wlCountAffineFp',
    arrG(
      natG,
      arrG(
        natG,
        arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(natG, natG)))))),
      ),
    ),
    lamG('p', natG, (p) =>
      lamG('a1', natG, (a1) =>
        lamG('a2', natG, (a2) =>
          lamG('a3', natG, (a3) =>
            lamG('a4', natG, (a4) =>
              lamG('a6', natG, (a6) =>
                lamG('remX', natG, (remX) =>
                  appG(
                    natElim(
                      '_wlcx1',
                      () => arrG(natG, natG),
                      lamG('_x', natG, () => zero),
                      ['_rx', 'rec'],
                      (_rx, rec) =>
                        lamG('x', natG, (x) => {
                          const lin = appG(fpAddRef, p, appG(fpMulRef, p, a1, x), a3);
                          const x2 = appG(fpMulRef, p, x, x);
                          const x3 = appG(fpMulRef, p, x2, x);
                          const rhs = appG(
                            fpAddRef,
                            p,
                            appG(
                              fpAddRef,
                              p,
                              appG(fpAddRef, p, x3, appG(fpMulRef, p, a2, x2)),
                              appG(fpMulRef, p, a4, x),
                            ),
                            a6,
                          );
                          return appG(
                            natAddRef,
                            appG(countYFpRef, p, lin, rhs, p, zero),
                            appG(rec, succ(x)),
                          );
                        }),
                      remX,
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
  const countAffineFpRef = globalRef('WeilAlg._wlCountAffineFp');

  // Constant `F_4 = F_2[α]/(α^2 + α + 1)` (`negC1 = 1, negC0 = 1`) counter for `p = 2` (ZERO `w` args!)
  defFn(
    'WeilAlg._wlF4Eq',
    arrG(fp2Ty, arrG(fp2Ty, boolG)),
    lamG('u', fp2Ty, (u) =>
      lamG('v', fp2Ty, (v) =>
        bAnd(appG(natEqRef, fstG(u), fstG(v)), appG(natEqRef, sndG(u), sndG(v))),
      ),
    ),
  );
  const fp2EqRef = globalRef('WeilAlg._wlF4Eq');

  defFn(
    'WeilAlg._wlF4Mul',
    arrG(fp2Ty, arrG(fp2Ty, fp2Ty)),
    lamG('u', fp2Ty, (u) =>
      lamG('v', fp2Ty, (v) => {
        const u1v1 = appG(fpMulRef, n2Lit, sndG(u), sndG(v));
        return pairNonDepG(
          natG,
          natG,
          appG(fpAddRef, n2Lit, appG(fpMulRef, n2Lit, fstG(u), fstG(v)), u1v1),
          appG(
            fpAddRef,
            n2Lit,
            appG(
              fpAddRef,
              n2Lit,
              appG(fpMulRef, n2Lit, fstG(u), sndG(v)),
              appG(fpMulRef, n2Lit, sndG(u), fstG(v)),
            ),
            u1v1,
          ),
        );
      }),
    ),
  );
  const f4MulRef = globalRef('WeilAlg._wlF4Mul');

  defFn(
    'WeilAlg._wlF4Add',
    arrG(fp2Ty, arrG(fp2Ty, fp2Ty)),
    lamG('u', fp2Ty, (u) =>
      lamG('v', fp2Ty, (v) =>
        pairNonDepG(
          natG,
          natG,
          appG(fpAddRef, n2Lit, fstG(u), fstG(v)),
          appG(fpAddRef, n2Lit, sndG(u), sndG(v)),
        ),
      ),
    ),
  );
  const f4AddRef = globalRef('WeilAlg._wlF4Add');

  defFn(
    'WeilAlg._wlCountAffineF4',
    arrG(natG, arrG(natG, arrG(natG, arrG(natG, arrG(natG, natG))))),
    lamG('a1', natG, (a1) =>
      lamG('a2', natG, (a2) =>
        lamG('a3', natG, (a3) =>
          lamG('a4', natG, (a4) =>
            lamG('a6', natG, (a6) => {
              const pts: readonly Term[] = [
                pairNonDepG(natG, natG, zero, zero),
                pairNonDepG(natG, natG, zero, n1Lit),
                pairNonDepG(natG, natG, n1Lit, zero),
                pairNonDepG(natG, natG, n1Lit, n1Lit),
              ];
              let sum: Term = zero;
              for (const x of pts) {
                const lin = pairNonDepG(
                  natG,
                  natG,
                  appG(fpAddRef, n2Lit, appG(fpMulRef, n2Lit, a1, fstG(x)), a3),
                  appG(fpMulRef, n2Lit, a1, sndG(x)),
                );
                const x2 = appG(f4MulRef, x, x);
                const x3 = appG(f4MulRef, x2, x);
                const a2x2 = pairNonDepG(
                  natG,
                  natG,
                  appG(fpMulRef, n2Lit, a2, fstG(x2)),
                  appG(fpMulRef, n2Lit, a2, sndG(x2)),
                );
                const a4xa6 = pairNonDepG(
                  natG,
                  natG,
                  appG(fpAddRef, n2Lit, appG(fpMulRef, n2Lit, a4, fstG(x)), a6),
                  appG(fpMulRef, n2Lit, a4, sndG(x)),
                );
                const rhs = appG(f4AddRef, appG(f4AddRef, x3, a2x2), a4xa6);
                for (const y of pts) {
                  const lhs = appG(f4AddRef, appG(f4MulRef, y, y), appG(f4MulRef, lin, y));
                  sum = appG(
                    natAddRef,
                    ifBool(natG, appG(fp2EqRef, lhs, rhs), n1Lit, zero),
                    sum,
                  );
                }
              }
              return sum;
            }),
          ),
        ),
      ),
    ),
  );
  const countAffineF4Ref = globalRef('WeilAlg._wlCountAffineF4');

  // ============================================================================
  // 5. ZERO-`natMod` Quotient-Witness Verifiers Over `w` (`raw == rem + p * quot`)
  // ============================================================================

  // Verify `u * v == m` in `F_{p^2}` via `rawMul(u, v) == m + p * q` & `m0 < p, m1 < p`
  defFn(
    'WeilAlg._wlCheckFp2MulQuot',
    arrG(
      natG,
      arrG(natG, arrG(natG, arrG(fp2Ty, arrG(fp2Ty, arrG(fp2Ty, arrG(fp2Ty, boolG)))))),
    ),
    lamG('p', natG, (p) =>
      lamG('negC1', natG, (negC1) =>
        lamG('negC0', natG, (negC0) =>
          lamG('u', fp2Ty, (u) =>
            lamG('v', fp2Ty, (v) =>
              lamG('m', fp2Ty, (m) =>
                lamG('q', fp2Ty, (q) => {
                  const u0 = fstG(u);
                  const u1 = sndG(u);
                  const v0 = fstG(v);
                  const v1 = sndG(v);
                  const m0 = fstG(m);
                  const m1 = sndG(m);
                  const u1v1 = appG(natMulRef, u1, v1);
                  const raw0 = appG(
                    natAddRef,
                    appG(natMulRef, u0, v0),
                    appG(natMulRef, negC0, u1v1),
                  );
                  const raw1 = appG(
                    natAddRef,
                    appG(natAddRef, appG(natMulRef, u0, v1), appG(natMulRef, u1, v0)),
                    appG(natMulRef, negC1, u1v1),
                  );
                  return bAndAll([
                    appG(natLtRef, m0, p),
                    appG(natLtRef, m1, p),
                    appG(natEqRef, raw0, appG(natAddRef, m0, appG(natMulRef, p, fstG(q)))),
                    appG(natEqRef, raw1, appG(natAddRef, m1, appG(natMulRef, p, sndG(q)))),
                  ]);
                }),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  const checkFp2MulQuotRef = globalRef('WeilAlg._wlCheckFp2MulQuot');

  // 5a. Irreducibility of `T^2 + c_1 T + c_0` over `F_p` (`z = 0..p-1`, `0` `natMod`!)
  defFn(
    'WeilAlg._wlVerifyQuadIrred',
    arrG(natG, arrG(natG, arrG(natG, arrG(listPairTy, boolG)))),
    lamG('p', natG, (p) =>
      lamG('c1', natG, (c1) =>
        lamG('c0', natG, (c0) =>
          lamG('wits', listPairTy, (wits) => {
            const folded = listElim(
              fp2Ty,
              '_wlvqi',
              () => boolNatTy,
              pairNonDepG(boolG, natG, boolTrue, zero),
              ['rq', '_t', 'ih'],
              (rq, _t, ih) => {
                const z = sndG(ih);
                const rz = fstG(rq);
                const qz = sndG(rq);
                const raw = appG(
                  natAddRef,
                  appG(natAddRef, appG(natMulRef, z, z), appG(natMulRef, c1, z)),
                  c0,
                );
                const okStep = bAndAll([
                  fstG(ih),
                  appG(natLtRef, zero, rz),
                  appG(natLtRef, rz, p),
                  appG(natEqRef, raw, appG(natAddRef, rz, appG(natMulRef, p, qz))),
                ]);
                return pairNonDepG(boolG, natG, okStep, succ(z));
              },
              wits,
            );
            return bAnd(fstG(folded), appG(natEqRef, sndG(folded), p));
          }),
        ),
      ),
    ),
  );
  const verifyQuadIrredRef = globalRef('WeilAlg._wlVerifyQuadIrred');

  // 5b. Non-square `η^{(p^2 - 1)/2} = (p - 1, 0)` trace verifier (`0` `natMod`!)
  // Fold state: `(ok : Bool, (expAcc : Nat, (powWeight : Nat, (acc : Fp2, cur : Fp2))))`
  const powFoldStateTy = prodG(boolG, prodG(natG, prodG(natG, prodG(fp2Ty, fp2Ty))));

  defFn(
    'WeilAlg._wlVerifyEtaNonSquare',
    arrG(natG, arrG(natG, arrG(natG, arrG(fp2Ty, arrG(listPowStepTy, boolG))))),
    lamG('p', natG, (p) =>
      lamG('negC1', natG, (negC1) =>
        lamG('negC0', natG, (negC0) =>
          lamG('eta', fp2Ty, (eta) =>
            lamG('steps', listPowStepTy, (steps) => {
              const initSt = pairNonDepG(
                boolG,
                prodG(natG, prodG(natG, prodG(fp2Ty, fp2Ty))),
                boolTrue,
                pairNonDepG(
                  natG,
                  prodG(natG, prodG(fp2Ty, fp2Ty)),
                  zero,
                  pairNonDepG(
                    natG,
                    prodG(fp2Ty, fp2Ty),
                    n1Lit,
                    pairNonDepG(fp2Ty, fp2Ty, pairNonDepG(natG, natG, n1Lit, zero), eta),
                  ),
                ),
              );
              const folded = listElim(
                powStepTy,
                '_wlvens',
                () => powFoldStateTy,
                initSt,
                ['stHead', '_t', 'ih'],
                (stHead, _t, ih) => {
                  const bit = fstG(stHead);
                  const s1 = sndG(stHead);
                  const nextAcc = fstG(s1);
                  const s2 = sndG(s1);
                  const qAcc = fstG(s2);
                  const s3 = sndG(s2);
                  const nextCur = fstG(s3);
                  const qCur = sndG(s3);

                  const prevOk = fstG(ih);
                  const i1 = sndG(ih);
                  const expAcc = fstG(i1);
                  const i2 = sndG(i1);
                  const weight = fstG(i2);
                  const i3 = sndG(i2);
                  const acc = fstG(i3);
                  const cur = sndG(i3);

                  const accOk = ifBool(
                    boolG,
                    bit,
                    appG(checkFp2MulQuotRef, p, negC1, negC0, acc, cur, nextAcc, qAcc),
                    appG(fp2EqRef, nextAcc, acc),
                  );
                  const curOk = appG(checkFp2MulQuotRef, p, negC1, negC0, cur, cur, nextCur, qCur);
                  const nextExp = ifBool(natG, bit, appG(natAddRef, expAcc, weight), expAcc);
                  const nextWeight = appG(natAddRef, weight, weight);

                  return pairNonDepG(
                    boolG,
                    prodG(natG, prodG(natG, prodG(fp2Ty, fp2Ty))),
                    bAndAll([prevOk, accOk, curOk]),
                    pairNonDepG(
                      natG,
                      prodG(natG, prodG(fp2Ty, fp2Ty)),
                      nextExp,
                      pairNonDepG(
                        natG,
                        prodG(fp2Ty, fp2Ty),
                        nextWeight,
                        pairNonDepG(fp2Ty, fp2Ty, nextAcc, nextCur),
                      ),
                    ),
                  );
                },
                steps,
              );

              const fOk = fstG(folded);
              const f1 = sndG(folded);
              const totalExp = fstG(f1);
              const finalAcc = fstG(sndG(sndG(f1)));
              const pSq = appG(natMulRef, p, p);

              return bAndAll([
                fOk,
                appG(natLtRef, fstG(eta), p),
                appG(natLtRef, sndG(eta), p),
                appG(natEqRef, succ(appG(natMulRef, n2Lit, totalExp)), pSq),
                appG(fp2EqRef, finalAcc, pairNonDepG(natG, natG, appG(natSubRef, p, n1Lit), zero)),
              ]);
            }),
          ),
        ),
      ),
    ),
  );
  const verifyEtaRef = globalRef('WeilAlg._wlVerifyEtaNonSquare');

  // 5c. `O(p^2)` Quotient-Witness Fiber Counter over `F_{p^2}` (`0` `natMod`!)
  const fp2FoldStateTy = prodG(boolG, prodG(natG, prodG(natG, natG)));

  defFn(
    'WeilAlg._wlVerifyOneQuotFiber',
    arrG(
      natG,
      arrG(
        natG,
        arrG(
          natG,
          arrG(
            natG,
            arrG(
              natG,
              arrG(
                natG,
                arrG(
                  natG,
                  arrG(
                    natG,
                    arrG(fp2Ty, arrG(natG, arrG(natG, arrG(fiberWitTy, boolNatTy)))),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
    lamG('p', natG, (p) =>
      lamG('negC1', natG, (negC1) =>
        lamG('negC0', natG, (negC0) =>
          lamG('a1', natG, (a1) =>
            lamG('a2', natG, (a2) =>
              lamG('a3', natG, (a3) =>
                lamG('a4', natG, (a4) =>
                  lamG('a6', natG, (a6) =>
                    lamG('eta', fp2Ty, (eta) =>
                      lamG('x0', natG, (x0) =>
                        lamG('x1', natG, (x1) =>
                          lamG('fw', fiberWitTy, (fw) => {
                            const x2 = fstG(fw);
                            const r1 = sndG(fw);
                            const qX2 = fstG(r1);
                            const r2 = sndG(r1);
                            const dx = fstG(r2);
                            const r3 = sndG(r2);
                            const qDx = fstG(r3);
                            const r4 = sndG(r3);
                            const isSq = fstG(r4);
                            const r5 = sndG(r4);
                            const u = fstG(r5);
                            const r6 = sndG(r5);
                            const uSq = fstG(r6);
                            const r7 = sndG(r6);
                            const qUSq = fstG(r7);
                            const qEtaUSq = sndG(r7);

                            const x = pairNonDepG(natG, natG, x0, x1);
                            const x2Ok = appG(checkFp2MulQuotRef, p, negC1, negC0, x, x, x2, qX2);

                            const x20 = fstG(x2);
                            const x21 = sndG(x2);
                            const lin0 = appG(natAddRef, appG(natMulRef, a1, x0), a3);
                            const lin1 = appG(natMulRef, a1, x1);
                            const rawX3_0 = appG(
                              natAddRef,
                              appG(natMulRef, x20, x0),
                              appG(natMulRef, negC0, appG(natMulRef, x21, x1)),
                            );
                            const rawX3_1 = appG(
                              natAddRef,
                              appG(
                                natAddRef,
                                appG(natMulRef, x20, x1),
                                appG(natMulRef, x21, x0),
                              ),
                              appG(natMulRef, negC1, appG(natMulRef, x21, x1)),
                            );
                            const rawRhs0 = appG(
                              natAddRef,
                              appG(natAddRef, rawX3_0, appG(natMulRef, a2, x20)),
                              appG(natAddRef, appG(natMulRef, a4, x0), a6),
                            );
                            const rawRhs1 = appG(
                              natAddRef,
                              appG(natAddRef, rawX3_1, appG(natMulRef, a2, x21)),
                              appG(natMulRef, a4, x1),
                            );
                            const lin1Sq = appG(natMulRef, lin1, lin1);
                            const rawLinSq0 = appG(
                              natAddRef,
                              appG(natMulRef, lin0, lin0),
                              appG(natMulRef, negC0, lin1Sq),
                            );
                            const rawLinSq1 = appG(
                              natAddRef,
                              appG(natMulRef, n2Lit, appG(natMulRef, lin0, lin1)),
                              appG(natMulRef, negC1, lin1Sq),
                            );
                            const rawDx0 = appG(
                              natAddRef,
                              rawLinSq0,
                              appG(natMulRef, n4Lit, rawRhs0),
                            );
                            const rawDx1 = appG(
                              natAddRef,
                              rawLinSq1,
                              appG(natMulRef, n4Lit, rawRhs1),
                            );
                            const dx0 = fstG(dx);
                            const dx1 = sndG(dx);
                            const dxOk = bAndAll([
                              appG(natLtRef, dx0, p),
                              appG(natLtRef, dx1, p),
                              appG(
                                natEqRef,
                                rawDx0,
                                appG(natAddRef, dx0, appG(natMulRef, p, fstG(qDx))),
                              ),
                              appG(
                                natEqRef,
                                rawDx1,
                                appG(natAddRef, dx1, appG(natMulRef, p, sndG(qDx))),
                              ),
                            ]);

                            const zeroFp2 = pairNonDepG(natG, natG, zero, zero);
                            const uInRange = bAnd(
                              appG(natLtRef, fstG(u), p),
                              appG(natLtRef, sndG(u), p),
                            );
                            const uSqOk = appG(checkFp2MulQuotRef, p, negC1, negC0, u, u, uSq, qUSq);

                            const charRes = ifBool(
                              boolNatTy,
                              appG(fp2EqRef, dx, zeroFp2),
                              pairNonDepG(boolG, natG, boolTrue, n1Lit),
                              ifBool(
                                boolNatTy,
                                isSq,
                                pairNonDepG(
                                  boolG,
                                  natG,
                                  bAndAll([uInRange, uSqOk, appG(fp2EqRef, uSq, dx)]),
                                  n2Lit,
                                ),
                                pairNonDepG(
                                  boolG,
                                  natG,
                                  bAndAll([
                                    uInRange,
                                    bNot(appG(fp2EqRef, u, zeroFp2)),
                                    uSqOk,
                                    appG(
                                      checkFp2MulQuotRef,
                                      p,
                                      negC1,
                                      negC0,
                                      eta,
                                      uSq,
                                      dx,
                                      qEtaUSq,
                                    ),
                                  ]),
                                  zero,
                                ),
                              ),
                            );

                            return pairNonDepG(
                              boolG,
                              natG,
                              bAndAll([x2Ok, dxOk, fstG(charRes)]),
                              sndG(charRes),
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
    ),
  );
  const verifyOneQuotFiberRef = globalRef('WeilAlg._wlVerifyOneQuotFiber');

  defFn(
    'WeilAlg._wlVerifyFp2Fibers',
    arrG(
      natG,
      arrG(
        natG,
        arrG(
          natG,
          arrG(
            natG,
            arrG(
              natG,
              arrG(
                natG,
                arrG(natG, arrG(natG, arrG(fp2Ty, arrG(listFiberWitTy, boolNatTy)))),
              ),
            ),
          ),
        ),
      ),
    ),
    lamG('p', natG, (p) =>
      lamG('negC1', natG, (negC1) =>
        lamG('negC0', natG, (negC0) =>
          lamG('a1', natG, (a1) =>
            lamG('a2', natG, (a2) =>
              lamG('a3', natG, (a3) =>
                lamG('a4', natG, (a4) =>
                  lamG('a6', natG, (a6) =>
                    lamG('eta', fp2Ty, (eta) =>
                      lamG('ws', listFiberWitTy, (ws) => {
                        const initSt = pairNonDepG(
                          boolG,
                          prodG(natG, prodG(natG, natG)),
                          boolTrue,
                          pairNonDepG(
                            natG,
                            prodG(natG, natG),
                            zero,
                            pairNonDepG(natG, natG, zero, zero),
                          ),
                        );
                        const folded = listElim(
                          fiberWitTy,
                          '_wlvff',
                          () => fp2FoldStateTy,
                          initSt,
                          ['fw', '_t', 'ih'],
                          (fw, _t, ih) => {
                            const prevOk = fstG(ih);
                            const i1 = sndG(ih);
                            const x0 = fstG(i1);
                            const i2 = sndG(i1);
                            const x1 = fstG(i2);
                            const prevCnt = sndG(i2);
                            const stepRes = appG(
                              verifyOneQuotFiberRef,
                              p,
                              negC1,
                              negC0,
                              a1,
                              a2,
                              a3,
                              a4,
                              a6,
                              eta,
                              x0,
                              x1,
                              fw,
                            );
                            const wrapRow = appG(natEqRef, succ(x1), p);
                            const nextX0 = ifBool(natG, wrapRow, succ(x0), x0);
                            const nextX1 = ifBool(natG, wrapRow, zero, succ(x1));
                            return pairNonDepG(
                              boolG,
                              prodG(natG, prodG(natG, natG)),
                              bAnd(prevOk, fstG(stepRes)),
                              pairNonDepG(
                                natG,
                                prodG(natG, natG),
                                nextX0,
                                pairNonDepG(
                                  natG,
                                  natG,
                                  nextX1,
                                  appG(natAddRef, prevCnt, sndG(stepRes)),
                                ),
                              ),
                            );
                          },
                          ws,
                        );
                        const okAll = fstG(folded);
                        const f1 = sndG(folded);
                        const finalX0 = fstG(f1);
                        const f2 = sndG(f1);
                        const finalX1 = fstG(f2);
                        const totalCnt = sndG(f2);
                        return pairNonDepG(
                          boolG,
                          natG,
                          bAndAll([
                            okAll,
                            appG(natEqRef, finalX0, p),
                            appG(natEqRef, finalX1, zero),
                          ]),
                          totalCnt,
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
  const verifyFp2FibersRef = globalRef('WeilAlg._wlVerifyFp2Fibers');

  defFn(
    'WeilAlg._wlPackOddFp2Res',
    arrG(boolG, arrG(boolNatTy, boolNatTy)),
    lamG('etaOk', boolG, (etaOk) =>
      lamG('fibRes', boolNatTy, (fibRes) =>
        pairNonDepG(boolG, natG, bAnd(etaOk, fstG(fibRes)), sndG(fibRes)),
      ),
    ),
  );
  const packOddFp2ResRef = globalRef('WeilAlg._wlPackOddFp2Res');

  // 6. Packed certificate verifier & `WeilAlg.WeilTraceCert`
  const dataTupleTy = mkWeilWitnessDataTupleType();
  defFn('WeilAlg._wlWitnessDataTy', grpd0, dataTupleTy);
  const dataTyRef = globalRef('WeilAlg._wlWitnessDataTy');

  defFn(
    'WeilAlg._wlVerifyWeilPacked',
    arrG(natG, arrG(listIntTy, arrG(listIntTy, arrG(dataTyRef, boolG)))),
    lamG('p', natG, (p) =>
      lamG('coeffs', listIntTy, (coeffs) =>
        lamG('summary', listIntTy, (summary) =>
          lamG('w', dataTyRef, (w) => {
            const discInv = fstG(w);
            const k1 = sndG(w);
            const qDisc = fstG(k1);
            const k2 = sndG(k1);
            const c1 = fstG(k2);
            const k3 = sndG(k2);
            const negC1 = fstG(k3);
            const k4 = sndG(k3);
            const c0 = fstG(k4);
            const k5 = sndG(k4);
            const negC0 = fstG(k5);
            const k6 = sndG(k5);
            const quadWits = fstG(k6);
            const k7 = sndG(k6);
            const eta = fstG(k7);
            const k8 = sndG(k7);
            const powSteps = fstG(k8);
            const k9 = sndG(k8);
            const fiberWits = fstG(k9);
            const sqPack = sndG(k9);
            const s0 = fstG(sqPack);
            const sq1 = sndG(sqPack);
            const s1 = fstG(sq1);
            const sq2 = sndG(sq1);
            const s2 = fstG(sq2);
            const s3 = sndG(sq2);

            const a1 = appG(modIntFpRef, p, appG(nthIntRef, zero, coeffs));
            const a2 = appG(modIntFpRef, p, appG(nthIntRef, n1Lit, coeffs));
            const a3 = appG(modIntFpRef, p, appG(nthIntRef, n2Lit, coeffs));
            const a4 = appG(modIntFpRef, p, appG(nthIntRef, n3Lit, coeffs));
            const a6 = appG(modIntFpRef, p, appG(nthIntRef, n4Lit, coeffs));

            const n1Claim = appG(nthIntRef, zero, summary);
            const n2Claim = appG(nthIntRef, n1Lit, summary);
            const apClaim = appG(nthIntRef, n2Lit, summary);

            const disc = appG(tateDiscRef, p, a1, a2, a3, a4, a6);
            const n1Count = succ(appG(countAffineFpRef, p, a1, a2, a3, a4, a6, p, zero));

            const negC1Ok = ifBool(
              boolG,
              appG(natEqRef, c1, zero),
              appG(natEqRef, negC1, zero),
              appG(natEqRef, appG(natAddRef, c1, negC1), p),
            );
            const negC0Ok = bAndAll([
              appG(natLtRef, zero, c0),
              appG(natLtRef, c0, p),
              appG(natEqRef, appG(natAddRef, c0, negC0), p),
            ]);

            const fp2Res = ifBool(
              boolNatTy,
              appG(natEqRef, p, n2Lit),
              pairNonDepG(
                boolG,
                natG,
                bAnd(appG(natEqRef, c1, n1Lit), appG(natEqRef, c0, n1Lit)),
                appG(countAffineF4Ref, a1, a2, a3, a4, a6),
              ),
              appG(
                packOddFp2ResRef,
                appG(verifyEtaRef, p, negC1, negC0, eta, powSteps),
                appG(
                  verifyFp2FibersRef,
                  p,
                  negC1,
                  negC0,
                  a1,
                  a2,
                  a3,
                  a4,
                  a6,
                  eta,
                  fiberWits,
                ),
              ),
            );

            const n2Count = succ(sndG(fp2Res));
            const absAp = appG(intAbsRef, apClaim);
            const apSq = appG(natMulRef, absAp, absAp);
            const pPlus1 = succ(p);
            const sumFourSq = appG(
              natAddRef,
              appG(natAddRef, appG(natMulRef, s0, s0), appG(natMulRef, s1, s1)),
              appG(natAddRef, appG(natMulRef, s2, s2), appG(natMulRef, s3, s3)),
            );

            return bAndAll([
              appG(isPrimeNatRef, p),
              appG(natEqRef, appG(lenIntRef, coeffs), n5Lit),
              appG(natEqRef, appG(lenIntRef, summary), n3Lit),
              appG(natLtRef, discInv, p),
              appG(natLtRef, c1, p),
              negC1Ok,
              negC0Ok,
              appG(
                natEqRef,
                appG(natMulRef, disc, discInv),
                succ(appG(natMulRef, p, qDisc)),
              ),
              appG(verifyQuadIrredRef, p, c1, c0, quadWits),
              fstG(fp2Res),
              appG(intEqExactRef, n1Claim, inl(natG, natG, n1Count)),
              appG(intEqExactRef, n2Claim, inl(natG, natG, n2Count)),
              appG(intEqExactRef, appG(intAddRef, apClaim, n1Claim), inl(natG, natG, pPlus1)),
              appG(natEqRef, appG(natAddRef, n2Count, apSq), appG(natMulRef, pPlus1, pPlus1)),
              appG(natEqRef, appG(natAddRef, apSq, sumFourSq), appG(natMulRef, n4Lit, p)),
            ]);
          }),
        ),
      ),
    ),
  );
  const verifyPackedRef = globalRef('WeilAlg._wlVerifyWeilPacked');

  defFn(
    'WeilAlg.WeilTraceCert',
    piG('p', natG, () => piG('coeffs', listIntTy, () => piG('summary', listIntTy, () => grpd0))),
    lamG('p', natG, (p) =>
      lamG('coeffs', listIntTy, (coeffs) =>
        lamG('summary', listIntTy, (summary) =>
          sigmaG('w', dataTyRef, (w) =>
            eqG(boolG, appG(verifyPackedRef, p, coeffs, summary, w), boolTrue),
          ),
        ),
      ),
    ),
  );
}

let _cachedLefschetzGlobals: GlobalEnv | null = null;

export function getLefschetzKernelGlobalEnv(): GlobalEnv {
  if (_cachedLefschetzGlobals !== null) return _cachedLefschetzGlobals;
  let g = getCyclicKernelGlobalEnv();
  installLefschetzDefsWithCallback((fullName, ty, body) => {
    if (!g.has(fullName)) {
      g = declareDef(g, fullName, ty, body);
    }
  });
  _cachedLefschetzGlobals = g;
  return g;
}

export function installLefschetzBridge(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('CyclicAlg.CyclicCert')) {
    installCyclicBridge(env);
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

  if (!env.tryGetDeclExact('WeilAlg.WeilTraceCert')) {
    installLefschetzDefsWithCallback(defCore);
  }

  if (!env.tryGetDeclExact('WeilAlg.elliptic_f5_ordinary_weil_cert')) {
    for (const [name, spec] of [
      ['WeilAlg.elliptic_f2_supersingular_weil_cert', buildEllipticF2SupersingularWeilSpec()],
      ['WeilAlg.elliptic_f3_gauss_weil_cert', buildEllipticF3GaussWeilSpec()],
      ['WeilAlg.elliptic_f5_ordinary_weil_cert', buildEllipticF5OrdinaryWeilSpec()],
      ['WeilAlg.elliptic_f7_eisenstein_weil_cert', buildEllipticF7EisensteinWeilSpec()],
    ] as const) {
      const s = computeWeilTraceCertData(spec.p, spec.coeffs);
      const w = buildWeilTraceCertWitnessTerm(s);
      thmCore(name, w.certTypeTerm, w.certProofTerm);
    }
  }

  installLefschetzTacticsOnly(env);
  return env;
}

export function certifyLefschetzInKernel(
  p: number,
  coeffs: readonly (number | bigint)[],
  theoremName = '__cas_lefschetz_cert',
  overrides?: ForgedWeilOverrides,
): {
  readonly solved: WeilCertResult;
  readonly checkedEnv: GlobalEnv;
  readonly certTypeTerm: Term;
  readonly certProofTerm: Term;
} {
  const solved = computeWeilTraceCertData(p, coeffs);
  const { certTypeTerm, certProofTerm } = buildWeilTraceCertWitnessTerm(solved, overrides);
  const checkedEnv = declareTheorem(
    getLefschetzKernelGlobalEnv(),
    theoremName,
    certTypeTerm,
    certProofTerm,
  );
  return { solved, checkedEnv, certTypeTerm, certProofTerm };
}

export {
  buildEllipticF2SupersingularWeilSpec,
  buildEllipticF3GaussWeilSpec,
  buildEllipticF5OrdinaryWeilSpec,
  buildEllipticF7EisensteinWeilSpec,
};
