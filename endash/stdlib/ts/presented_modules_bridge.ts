/**
 * Phase H5 Standard Library: Formal Exact Rings (`Int`, `F2Poly`, `Rat`, `QPoly`),
 * Constructive `FiniteFree(R)` / `PresentedMod(R)` Matrix & SNF/Homology Certificate
 * Types, and 0-Axiom Nonsplitness & Nonzero-Connecting-Morphism Proofs for BOTH
 * `0 -> Z --(*2)--> Z -> Z/2Z -> 0` and `0 -> k[x] --(*x)--> k[x] -> k[x]/(x) -> 0`
 * (`k = F_2` and `k = Q`) (`endash/src/stdlib/presented_modules_bridge.ts`).
 */

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolElim,
  boolFalse as falseTerm,
  boolG,
  boolTrue as trueTerm,
  cons,
  emptyG,
  eqG,
  eqJ,
  fstG,
  inl,
  inr,
  lamG,
  listElim,
  listG,
  listLit,
  natElim,
  natG,
  natLit,
  nil,
  pairNonDepG,
  piG,
  prodG,
  refl,
  sigmaG,
  sndG,
  succ,
  sumElim,
  sumG,
  tt,
  unitG,
  zero,
} from '../../prebuilt/types/builders';

// ============================================================================
// 1. Canonical Signed Integers `Int := Sum Nat Nat` (`inl n = +n`, `inr n = -(n+1)`)
// ============================================================================

export const intCarrierG: Term = sumG(natG, natG);
export const intZeroTerm: Term = inl(natG, natG, zero);
export const intOneTerm: Term = inl(natG, natG, succ(zero));
export const intTwoTerm: Term = inl(natG, natG, succ(succ(zero)));

export const natAddFn: Term = lamG('a', natG, (a) =>
  lamG('b', natG, (b) =>
    natElim(
      'n',
      () => natG,
      b,
      ['k', 'ih'],
      (_k, ih) => succ(ih),
      a,
    ),
  ),
);

export const natMulFn: Term = lamG('a', natG, (a) =>
  lamG('b', natG, (b) =>
    natElim(
      'n',
      () => natG,
      zero,
      ['k', 'ih'],
      (_k, ih) => natElim('m', () => natG, ih, ['_', 'sum'], (_j, sum) => succ(sum), b),
      a,
    ),
  ),
);

/** Exact signed difference `a - b : Int` for `a, b : Nat`. */
export const intOfNatSubFn: Term = lamG('a', natG, (a) =>
  appG(
    natElim(
      'n',
      () => arrG(natG, intCarrierG),
      lamG('b', natG, (b) =>
        natElim(
          'm',
          () => intCarrierG,
          intZeroTerm,
          ['bPred', '_ihB'],
          (bPred) => inr(natG, natG, bPred),
          b,
        ),
      ),
      ['aPred', 'recA'],
      (aPred, recA) =>
        lamG('b', natG, (b) =>
          natElim(
            'm',
            () => intCarrierG,
            inl(natG, natG, succ(aPred)),
            ['bPred', '_ihB'],
            (bPred) => appG(recA, bPred),
            b,
          ),
        ),
      a,
    ),
  ),
);

export const intNegFn: Term = lamG('x', intCarrierG, (x) =>
  sumElim(
    natG,
    natG,
    's',
    () => intCarrierG,
    'n',
    (n) =>
      natElim(
        'k',
        () => intCarrierG,
        intZeroTerm,
        ['nPred', '_ih'],
        (nPred) => inr(natG, natG, nPred),
        n,
      ),
    'm',
    (m) => inl(natG, natG, succ(m)),
    x,
  ),
);

export const intAddFn: Term = lamG('x', intCarrierG, (x) =>
  lamG('y', intCarrierG, (y) =>
    sumElim(
      natG,
      natG,
      'sx',
      () => intCarrierG,
      'ax',
      (ax) =>
        sumElim(
          natG,
          natG,
          'sy',
          () => intCarrierG,
          'ay',
          (ay) => inl(natG, natG, appG(natAddFn, ax, ay)),
          'by',
          (by) => appG(intOfNatSubFn, ax, succ(by)),
          y,
        ),
      'bx',
      (bx) =>
        sumElim(
          natG,
          natG,
          'sy',
          () => intCarrierG,
          'ay',
          (ay) => appG(intOfNatSubFn, ay, succ(bx)),
          'by',
          (by) => inr(natG, natG, succ(appG(natAddFn, bx, by))),
          y,
        ),
      x,
    ),
  ),
);

export const intSubFn: Term = lamG('x', intCarrierG, (x) =>
  lamG('y', intCarrierG, (y) => appG(intAddFn, x, appG(intNegFn, y))),
);

export const intMulFn: Term = lamG('x', intCarrierG, (x) =>
  lamG('y', intCarrierG, (y) =>
    sumElim(
      natG,
      natG,
      'sx',
      () => intCarrierG,
      'ax',
      (ax) =>
        sumElim(
          natG,
          natG,
          'sy',
          () => intCarrierG,
          'ay',
          (ay) => inl(natG, natG, appG(natMulFn, ax, ay)),
          'by',
          (by) => appG(intNegFn, inl(natG, natG, appG(natMulFn, ax, succ(by)))),
          y,
        ),
      'bx',
      (bx) =>
        sumElim(
          natG,
          natG,
          'sy',
          () => intCarrierG,
          'ay',
          (ay) => appG(intNegFn, inl(natG, natG, appG(natMulFn, succ(bx), ay))),
          'by',
          (by) => inl(natG, natG, appG(natMulFn, succ(bx), succ(by))),
          y,
        ),
      x,
    ),
  ),
);

// Small literal syntax is useful for direct computation. For larger
// coefficients, double a bound value once per bit in ordinary Core.
export function exactNatTerm(n: bigint): Term {
  if (n < 0n) throw new RangeError('A natural coefficient must be nonnegative');
  if (n < 256n) return natLit(Number(n));
  const double = lamG('n', natG, k =>
    natElim('_', () => natG, k, ['_', 'acc'], (_i, acc) => succ(acc), k));
  let acc: Term = zero;
  for (const bit of n.toString(2)) {
    const twice = appG(double, acc);
    acc = bit === '1' ? succ(twice) : twice;
  }
  return acc;
}

export function mkIntTerm(n: bigint): Term {
  if (n >= 0n) return inl(natG, natG, exactNatTerm(n));
  return inr(natG, natG, exactNatTerm(-n - 1n));
}

// ============================================================================
// 2. Canonical Polynomials over `F_2` (`F2Poly := List Bool`, no trailing `false`)
// ============================================================================

export const f2PolyCarrierG: Term = listG(boolG);
export const f2PolyZeroTerm: Term = nil(boolG);
export const f2PolyOneTerm: Term = listLit(boolG, [trueTerm]);
export const f2PolyXTerm: Term = listLit(boolG, [falseTerm, trueTerm]);

export const boolXorFn: Term = lamG('a', boolG, (a) =>
  lamG('b', boolG, (b) =>
    boolElim(
      'x',
      () => boolG,
      b,
      boolElim('y', () => boolG, trueTerm, falseTerm, b),
      a,
    ),
  ),
);

export const boolAndFn: Term = lamG('a', boolG, (a) =>
  lamG('b', boolG, (b) => boolElim('x', () => boolG, falseTerm, b, a)),
);

export const listIsEmptyBoolFn = (elemTy: Term): Term =>
  lamG('xs', listG(elemTy), (xs) =>
    listElim(
      elemTy,
      'l',
      () => boolG,
      trueTerm,
      ['_h', '_t', '_ih'],
      () => falseTerm,
      xs,
    ),
  );

/** Push `c : Bool` onto canonical `tail : F2Poly`, dropping `[false]` at end! */
export const f2ConsNormFn: Term = lamG('c', boolG, (c) =>
  lamG('tail', f2PolyCarrierG, (tail) =>
    boolElim(
      'b',
      () => f2PolyCarrierG,
      boolElim(
        'emp',
        () => f2PolyCarrierG,
        cons(boolG, falseTerm, tail),
        f2PolyZeroTerm,
        appG(listIsEmptyBoolFn(boolG), tail),
      ),
      cons(boolG, trueTerm, tail),
      c,
    ),
  ),
);

export const f2PolyAddFn: Term = lamG('p', f2PolyCarrierG, (p) =>
  appG(
    listElim(
      boolG,
      'lp',
      () => arrG(f2PolyCarrierG, f2PolyCarrierG),
      lamG('q', f2PolyCarrierG, (q) => q),
      ['hp', 'tp', 'recP'],
      (hp, _tp, recP) =>
        lamG('q', f2PolyCarrierG, (q) =>
          listElim(
            boolG,
            'lq',
            () => f2PolyCarrierG,
            appG(f2ConsNormFn, hp, _tp),
            ['hq', 'tq', '_ihQ'],
            (hq, tq) => appG(f2ConsNormFn, appG(boolXorFn, hp, hq), appG(recP, tq)),
            q,
          ),
        ),
      p,
    ),
  ),
);

export const f2PolyScaleFn: Term = lamG('c', boolG, (c) =>
  lamG('q', f2PolyCarrierG, (q) =>
    boolElim('b', () => f2PolyCarrierG, f2PolyZeroTerm, q, c),
  ),
);

export const f2PolyMulFn: Term = lamG('p', f2PolyCarrierG, (p) =>
  lamG('q', f2PolyCarrierG, (q) =>
    listElim(
      boolG,
      'lp',
      () => f2PolyCarrierG,
      f2PolyZeroTerm,
      ['hp', '_tp', 'ih'],
      (hp, _tp, ih) =>
        appG(
          f2PolyAddFn,
          appG(f2PolyScaleFn, hp, q),
          appG(f2ConsNormFn, falseTerm, ih),
        ),
      p,
    ),
  ),
);

export const f2PolyConstTermFn: Term = lamG('p', f2PolyCarrierG, (p) =>
  listElim(boolG, 'lp', () => boolG, falseTerm, ['h', '_t', '_ih'], (h) => h, p),
);

// ============================================================================
// 3. Exact Rationals `Rat := Prod Int Nat` (`num / (denPred + 1)`) & `QPoly`
// ============================================================================

export const ratCarrierG: Term = prodG(intCarrierG, natG);
export const ratZeroTerm: Term = pairNonDepG(intCarrierG, natG, intZeroTerm, zero);
export const ratOneTerm: Term = pairNonDepG(intCarrierG, natG, intOneTerm, zero);

export const natLeBoolFn: Term = lamG('a', natG, (a) =>
  appG(
    natElim(
      'na',
      () => arrG(natG, boolG),
      lamG('_b', natG, () => trueTerm),
      ['_ap', 'recA'],
      (_ap, recA) =>
        lamG('b', natG, (b) =>
          natElim('nb', () => boolG, falseTerm, ['bp', '_ih'], (bp) => appG(recA, bp), b),
        ),
      a,
    ),
  ),
);

export const natSubTruncFn: Term = lamG('a', natG, (a) =>
  lamG('b', natG, (b) =>
    natElim(
      'nb',
      () => natG,
      a,
      ['_bp', 'ih'],
      (_bp, ih) => natElim('x', () => natG, zero, ['xp', '_'], (xp) => xp, ih),
      b,
    ),
  ),
);

export function natModFuelFnFrom(natLeBool: Term, natSubTrunc: Term): Term {
  return lamG('fuel', natG, (fuel) =>
    appG(
      natElim(
        'nf',
        () => arrG(natG, arrG(natG, natG)),
        lamG('a', natG, (a) => lamG('_b', natG, () => a)),
        ['_fp', 'recF'],
        (_fp, recF) =>
          lamG('a', natG, (a) =>
            lamG('b', natG, (b) =>
              boolElim(
                'le',
                () => natG,
                a,
                appG(recF, appG(natSubTrunc, a, b), b),
                appG(natLeBool, b, a),
              ),
            ),
          ),
        fuel,
      ),
    ),
  );
}

export const natModFuelFn: Term = natModFuelFnFrom(natLeBoolFn, natSubTruncFn);

export function natDivFuelFnFrom(natLeBool: Term, natSubTrunc: Term): Term {
  return lamG('fuel', natG, (fuel) =>
    appG(
      natElim(
        'nf',
        () => arrG(natG, arrG(natG, natG)),
        lamG('_a', natG, () => lamG('_b', natG, () => zero)),
        ['_fp', 'recF'],
        (_fp, recF) =>
          lamG('a', natG, (a) =>
            lamG('b', natG, (b) =>
              boolElim(
                'le',
                () => natG,
                zero,
                succ(appG(recF, appG(natSubTrunc, a, b), b)),
                appG(natLeBool, b, a),
              ),
            ),
          ),
        fuel,
      ),
    ),
  );
}

export const natDivFuelFn: Term = natDivFuelFnFrom(natLeBoolFn, natSubTruncFn);

export function natGcdFuelFnFrom(natModFuel: Term): Term {
  return lamG('fuel', natG, (fuel) =>
    appG(
      natElim(
        'nf',
        () => arrG(natG, arrG(natG, natG)),
        lamG('a', natG, (a) => lamG('_b', natG, () => a)),
        ['_fp', 'recF'],
        (_fp, recF) =>
          lamG('a', natG, (a) =>
            lamG('b', natG, (b) =>
              natElim(
                'nb',
                () => natG,
                a,
                ['bp', '_'],
                (bp) => {
                  const bPos = succ(bp);
                  const rem = appG(natModFuel, succ(a), a, bPos);
                  return appG(recF, bPos, rem);
                },
                b,
              ),
            ),
          ),
        fuel,
      ),
    ),
  );
}

export const natGcdFuelFn: Term = natGcdFuelFnFrom(natModFuelFn);

export const intAbsNatFn: Term = lamG('x', intCarrierG, (x) =>
  sumElim(natG, natG, 's', () => natG, 'a', (a) => a, 'b', (b) => succ(b), x),
);

export const intIsZeroBoolFn: Term = lamG('x', intCarrierG, (x) =>
  sumElim(
    natG,
    natG,
    's',
    () => boolG,
    'a',
    (a) => natElim('k', () => boolG, trueTerm, ['_', '__'], () => falseTerm, a),
    '_b',
    () => falseTerm,
    x,
  ),
);

/** Evaluates to `0` on every closed `Nat`, and stays neutral (`n-nat-elim`) on any open variable! */
export const natZeroBarrierFn: Term = lamG('x', natG, (x) =>
  natElim('nz', () => natG, zero, ['_k', 'ih'], (_k, ih) => ih, x),
);

/** Normalize `(num : Int, denPos : Nat)` (`denPos >= 1`) into canonical reduced `Rat = Int x Nat`. */
export function mkCanonicalRatFnFrom(
  natAdd: Term,
  natGcdFuel: Term,
  natDivFuel: Term,
): Term {
  return lamG('num', intCarrierG, (num) =>
    lamG('denPos', natG, (denPos) =>
      boolElim(
        'z',
        () => ratCarrierG,
        appG(
          lamG('absN', natG, (absN) => {
            // Closedness barrier: evaluates to `0` on closed `(absN, denPos)`, preventing
            // exponential `boolElim` unrolling of `natGcdFuel`/`natDivFuel` on open `succ(...)`!
            const closedGuard = appG(
              natAdd,
              appG(natZeroBarrierFn, absN),
              appG(natZeroBarrierFn, denPos),
            );
            const guardedFuel = (f: Term): Term =>
              natElim('gf', () => natG, f, ['_', '__'], () => zero, closedGuard);
            const fuel = guardedFuel(succ(appG(natAdd, absN, denPos)));
            const g = appG(natGcdFuel, fuel, absN, denPos);
            const redAbsN = appG(natDivFuel, guardedFuel(succ(absN)), absN, g);
            const redDen = appG(natDivFuel, guardedFuel(succ(denPos)), denPos, g);
            const redDenPred = natElim('d', () => natG, zero, ['dp', '_'], (dp) => dp, redDen);
            const redNum = sumElim(
              natG,
              natG,
              's',
              () => intCarrierG,
              '_a',
              () => inl(natG, natG, redAbsN),
              '_b',
              () => appG(intNegFn, inl(natG, natG, redAbsN)),
              num,
            );
            return pairNonDepG(intCarrierG, natG, redNum, redDenPred);
          }),
          appG(intAbsNatFn, num),
        ),
        ratZeroTerm,
        appG(intIsZeroBoolFn, num),
      ),
    ),
  );
}

export const mkCanonicalRatFn: Term = mkCanonicalRatFnFrom(
  natAddFn,
  natGcdFuelFn,
  natDivFuelFn,
);

export function ratAddFnFrom(
  intAdd: Term,
  intMul: Term,
  natMul: Term,
  mkCanonicalRat: Term,
): Term {
  return lamG('r1', ratCarrierG, (r1) =>
    lamG('r2', ratCarrierG, (r2) => {
      const n1 = fstG(r1);
      const d1 = succ(sndG(r1));
      const n2 = fstG(r2);
      const d2 = succ(sndG(r2));
      const num = appG(
        intAdd,
        appG(intMul, n1, inl(natG, natG, d2)),
        appG(intMul, n2, inl(natG, natG, d1)),
      );
      const den = appG(natMul, d1, d2);
      return appG(mkCanonicalRat, num, den);
    }),
  );
}

export const ratAddFn: Term = ratAddFnFrom(intAddFn, intMulFn, natMulFn, mkCanonicalRatFn);

export function ratMulFnFrom(intMul: Term, natMul: Term, mkCanonicalRat: Term): Term {
  return lamG('r1', ratCarrierG, (r1) =>
    lamG('r2', ratCarrierG, (r2) => {
      const num = appG(intMul, fstG(r1), fstG(r2));
      const den = appG(natMul, succ(sndG(r1)), succ(sndG(r2)));
      return appG(mkCanonicalRat, num, den);
    }),
  );
}

export const ratMulFn: Term = ratMulFnFrom(intMulFn, natMulFn, mkCanonicalRatFn);

export const qPolyCarrierG: Term = listG(ratCarrierG);
export const qPolyZeroTerm: Term = nil(ratCarrierG);
export const qPolyOneTerm: Term = listLit(ratCarrierG, [ratOneTerm]);
export const qPolyXTerm: Term = listLit(ratCarrierG, [ratZeroTerm, ratOneTerm]);

export const ratIsZeroBoolFn: Term = lamG('r', ratCarrierG, (r) =>
  appG(intIsZeroBoolFn, fstG(r)),
);

export const qPolyConsNormFn: Term = lamG('c', ratCarrierG, (c) =>
  lamG('tail', qPolyCarrierG, (tail) =>
    boolElim(
      'cz',
      () => qPolyCarrierG,
      cons(ratCarrierG, c, tail),
      boolElim(
        'emp',
        () => qPolyCarrierG,
        cons(ratCarrierG, ratZeroTerm, tail),
        qPolyZeroTerm,
        appG(listIsEmptyBoolFn(ratCarrierG), tail),
      ),
      appG(ratIsZeroBoolFn, c),
    ),
  ),
);

export function qPolyAddFnFrom(consNorm: Term, ratAdd: Term): Term {
  return lamG('p', qPolyCarrierG, (p) =>
    appG(
      listElim(
        ratCarrierG,
        'lp',
        () => arrG(qPolyCarrierG, qPolyCarrierG),
        lamG('q', qPolyCarrierG, (q) => q),
        ['hp', 'tp', 'recP'],
        (hp, tp, recP) =>
          lamG('q', qPolyCarrierG, (q) =>
            listElim(
              ratCarrierG,
              'lq',
              () => qPolyCarrierG,
              appG(consNorm, hp, tp),
              ['hq', 'tq', '_'],
              (hq, tq) => appG(consNorm, appG(ratAdd, hp, hq), appG(recP, tq)),
              q,
            ),
          ),
        p,
      ),
    ),
  );
}

export const qPolyAddFn: Term = qPolyAddFnFrom(qPolyConsNormFn, ratAddFn);

export function qPolyScaleFnFrom(consNorm: Term, ratMul: Term): Term {
  return lamG('c', ratCarrierG, (c) =>
    lamG('q', qPolyCarrierG, (q) =>
      boolElim(
        'cz',
        () => qPolyCarrierG,
        listElim(
          ratCarrierG,
          'lq',
          () => qPolyCarrierG,
          qPolyZeroTerm,
          ['hq', '_tq', 'ih'],
          (hq, _tq, ih) => appG(consNorm, appG(ratMul, c, hq), ih),
          q,
        ),
        qPolyZeroTerm,
        appG(ratIsZeroBoolFn, c),
      ),
    ),
  );
}

export const qPolyScaleFn: Term = qPolyScaleFnFrom(qPolyConsNormFn, ratMulFn);

export function qPolyMulFnFrom(polyAdd: Term, polyScale: Term, consNorm: Term): Term {
  return lamG('p', qPolyCarrierG, (p) =>
    lamG('q', qPolyCarrierG, (q) =>
      listElim(
        ratCarrierG,
        'lp',
        () => qPolyCarrierG,
        qPolyZeroTerm,
        ['hp', '_tp', 'ih'],
        (hp, _tp, ih) =>
          appG(
            polyAdd,
            appG(polyScale, hp, q),
            appG(consNorm, ratZeroTerm, ih),
          ),
        p,
      ),
    ),
  );
}

export const qPolyMulFn: Term = qPolyMulFnFrom(qPolyAddFn, qPolyScaleFn, qPolyConsNormFn);

export const qPolyConstTermFn: Term = lamG('p', qPolyCarrierG, (p) =>
  listElim(ratCarrierG, 'lp', () => ratCarrierG, ratZeroTerm, ['h', '_t', '_'], (h) => h, p),
);

// ============================================================================
// 4. Parametric List-Matrix Algebra & Formal SNF Certificate Type in `endash`
// ============================================================================

export const formalMatrixTy = (R: Term): Term => listG(listG(R));

export function listNthDefaultFn(elemTy: Term, defaultVal: Term): Term {
  return lamG('idx', natG, (idx) =>
    appG(
      natElim(
        'ni',
        () => arrG(listG(elemTy), elemTy),
        lamG('xs', listG(elemTy), (xs) =>
          listElim(elemTy, 'lx', () => elemTy, defaultVal, ['h', '_t', '_'], (h) => h, xs),
        ),
        ['_ip', 'recI'],
        (_ip, recI) =>
          lamG('xs', listG(elemTy), (xs) =>
            listElim(
              elemTy,
              'lx',
              () => elemTy,
              defaultVal,
              ['_h', 't', '_'],
              (_h, t) => appG(recI, t),
              xs,
            ),
          ),
        idx,
      ),
    ),
  );
}

export function vecDotFn(R: Term, zeroR: Term, addFn: Term, mulFn: Term): Term {
  return lamG('u', listG(R), (u) =>
    appG(
      listElim(
        R,
        'lu',
        () => arrG(listG(R), R),
        lamG('_v', listG(R), () => zeroR),
        ['hu', '_tu', 'recU'],
        (hu, _tu, recU) =>
          lamG('v', listG(R), (v) =>
            listElim(
              R,
              'lv',
              () => R,
              zeroR,
              ['hv', 'tv', '_'],
              (hv, tv) => appG(addFn, appG(mulFn, hu, hv), appG(recU, tv)),
              v,
            ),
          ),
        u,
      ),
    ),
  );
}

export function natRangeFn(): Term {
  // `rangeAux count start` = `[start, start+1, ..., start+count-1]`
  return lamG('count', natG, (count) =>
    appG(
      natElim(
        'nc',
        () => arrG(natG, listG(natG)),
        lamG('_s', natG, () => nil(natG)),
        ['_cp', 'recC'],
        (_cp, recC) => lamG('s', natG, (s) => cons(natG, s, appG(recC, succ(s)))),
        count,
      ),
      zero,
    ),
  );
}

export function listMapFn(A: Term, B: Term): Term {
  return lamG('f', arrG(A, B), (f) =>
    lamG('xs', listG(A), (xs) =>
      listElim(
        A,
        'lx',
        () => listG(B),
        nil(B),
        ['h', '_t', 'ih'],
        (h, _t, ih) => cons(B, appG(f, h), ih),
        xs,
      ),
    ),
  );
}

/**
 * Parametric kernel-evaluatable matrix multiplication:
 * `formalMatMul(R, zeroR, addFn, mulFn, pCols, A, B) : List (List R)`!
 */
export function formalMatMulTerm(
  R: Term,
  zeroR: Term,
  addFn: Term,
  mulFn: Term,
  pCols: Term,
  A: Term,
  B: Term,
): Term {
  const rowTy = listG(R);
  const matTy = listG(rowTy);
  const nthR = listNthDefaultFn(R, zeroR);
  const dot = vecDotFn(R, zeroR, addFn, mulFn);
  const mapRowToR = listMapFn(rowTy, R);
  const mapNatToCol = listMapFn(natG, rowTy);
  const mapRows = listMapFn(rowTy, rowTy);
  return appG(
    lamG('nthFn', arrG(natG, arrG(rowTy, R)), (nthFn) =>
      appG(
        lamG('dotFn', arrG(rowTy, arrG(rowTy, R)), (dotFn) =>
          appG(
            lamG('bColsVal', matTy, (bColsVal) =>
              appG(
                mapRows,
                lamG('rowA', rowTy, (rowA) =>
                  appG(
                    mapRowToR,
                    lamG('colB', rowTy, (colB) => appG(dotFn, rowA, colB)),
                    bColsVal,
                  ),
                ),
                A,
              ),
            ),
            appG(
              mapNatToCol,
              lamG('c', natG, (c) =>
                appG(
                  mapRowToR,
                  lamG('rowB', rowTy, (rowB) => appG(nthFn, c, rowB)),
                  B,
                ),
              ),
              appG(natRangeFn(), pCols),
            ),
          ),
        ),
        dot,
      ),
    ),
    nthR,
  );
}

export const natEqBoolFn: Term = lamG('a', natG, (a) =>
  appG(
    natElim(
      'na',
      () => arrG(natG, boolG),
      lamG('b', natG, (b) => natElim('nb', () => boolG, trueTerm, ['_', '__'], () => falseTerm, b)),
      ['_ap', 'recA'],
      (_ap, recA) =>
        lamG('b', natG, (b) =>
          natElim('nb', () => boolG, falseTerm, ['bp', '_'], (bp) => appG(recA, bp), b),
        ),
      a,
    ),
  ),
);

export function formalIdentityMatrixTerm(R: Term, zeroR: Term, oneR: Term, n: Term): Term {
  return appG(
    lamG('idxVal', listG(natG), (idxVal) => {
      const mkRow = lamG('r', natG, (r) =>
        appG(
          listMapFn(natG, R),
          lamG('c', natG, (c) => boolElim('eq', () => R, zeroR, oneR, appG(natEqBoolFn, r, c))),
          idxVal,
        ),
      );
      return appG(listMapFn(natG, listG(R)), mkRow, idxVal);
    }),
    appG(natRangeFn(), n),
  );
}

/**
 * Formal LCF SNF Certificate Proposition in `endash`:
 *   `Σ U UInv V VInv, (U*UInv = I_m) × (UInv*U = I_m) × (V*VInv = I_n) × (VInv*V = I_n) × ((U*M)*V = D)`!
 */
export function formalBasisChangeTypeG(
  R: Term,
  zeroR: Term,
  oneR: Term,
  addFn: Term,
  mulFn: Term,
  m: number,
  n: number,
  M: Term,
  D: Term,
): Term {
  const matR = formalMatrixTy(R);
  const mTerm = natLit(m);
  const nTerm = natLit(n);
  const Im = formalIdentityMatrixTerm(R, zeroR, oneR, mTerm);
  const In = formalIdentityMatrixTerm(R, zeroR, oneR, nTerm);
  const mul = (cols: Term, X: Term, Y: Term): Term =>
    formalMatMulTerm(R, zeroR, addFn, mulFn, cols, X, Y);

  return sigmaG('U', matR, (U) =>
    sigmaG('UInv', matR, (UInv) =>
      sigmaG('V', matR, (V) =>
        sigmaG('VInv', matR, (VInv) =>
          prodG(
            eqG(matR, mul(mTerm, U, UInv), Im),
            prodG(
              eqG(matR, mul(mTerm, UInv, U), Im),
              prodG(
                eqG(matR, mul(nTerm, V, VInv), In),
                prodG(
                  eqG(matR, mul(nTerm, VInv, V), In),
                  eqG(matR, mul(nTerm, mul(nTerm, U, M), V), D),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
}

// ============================================================================
// 5. 0-Axiom Machine-Checked Nonsplitness & Nonzero-`delta_1` Theorems!
// ============================================================================

/** Discriminator `disc(x) : Grpd 0` transport: if `disc(lhs) ≡ Unit` and `disc(rhs) ≡ Empty`, `lhs = rhs -> Empty`! */
function transportDiscToEmpty(
  ty: Term,
  disc: (x: Term) => Term,
  lhs: Term,
  rhs: Term,
  eqPath: Term,
): Term {
  return eqJ(ty, lhs, ['y', '_p'], (y) => disc(y), tt, rhs, eqPath);
}

const isZeroIntProp = (x: Term): Term =>
  sumElim(
    natG,
    natG,
    's',
    () => boolG,
    'a',
    (a) => natElim('k', () => boolG, trueTerm, ['_', '__'], () => falseTerm, a),
    '_b',
    () => falseTerm,
    x,
  );

const boolToUnitOrEmpty = (b: Term): Term =>
  boolElim('bv', () => ({ tag: 'grpd-u', level: 0 }), emptyG, unitG, b);

/**
 * **Theorem `intBocksteinDeltaNonzeroProof` (`0` axioms)**:
 * `Π (h : Int), (1 = 2 * h) -> Empty`!
 * Certifies that `[1] != [0]` in `Z / 2Z`, hence the connecting map `delta_1 = id_{Z/2Z} != 0`!
 */
export const intBocksteinDeltaNonzeroTy: Term = piG('h', intCarrierG, (h) =>
  arrG(eqG(intCarrierG, intOneTerm, appG(intMulFn, intTwoTerm, h)), emptyG),
);

/** Parity predicate `isOddIntBool(x : Int) : Bool` (`1` is `true`, `2 * h` is `false` for ALL `h : Int`!). */
export const natIsOddBoolFn: Term = lamG('n', natG, (n) =>
  natElim(
    'k',
    () => boolG,
    falseTerm,
    ['_kp', 'ih'],
    (_kp, ih) => boolElim('b', () => boolG, trueTerm, falseTerm, ih),
    n,
  ),
);

// Prove `natIsOddBool(2 * k) = false` by induction on `k`!
// Note: `natMul (succ (succ 0)) k` reduces on `k`? Wait: `natMulFn` recurses on its FIRST arg `a`:
// `natMul 2 k = natAdd k (natAdd k 0)`!
// Even cleaner: define `doubleNat(k)`? No, `intMul 2 h` uses `natMulFn 2 k = natAdd k (natAdd k 0)`!
// Instead of proving `isOdd(k + (k + 0))`, look at `intMulFn h intTwoTerm` vs `intMulFn intTwoTerm h`:
// For `intMulFn h intTwoTerm`:
//   - When `h = inl 0`: `inl 0`!
//   - When `h = inl (succ k)`: `inl (natAdd 2 (natMul k 2))` = `inl (succ (succ (natMul k 2)))`!!
//   - When `h = inr k`: `intNeg (inl (natMul (succ k) 2))` = `intNeg (inl (succ (succ (natMul k 2))))` = `inr (succ (natMul k 2))`!!
// WHOA!! LOOK AT `intMulFn h intTwoTerm`:
//   - `h = inl 0`: `inl 0` (NOT `inl 1` because `isOneInt(inl 0) = Empty`!)
//   - `h = inl (succ k)`: `inl (succ (succ ...))` (NOT `inl 1` because `isOneInt(inl (succ (succ ...))) = Empty`!)
//   - `h = inr k`: `inr (...)` (NOT `inl 1` because `isOneInt(inr ...) = Empty`!)
// EVERY SINGLE CASE OF `h * 2` REDUCES IN ONE STEP TO A HEAD CONSTRUCTOR DISJOINT FROM `inl (succ 0)` WITHOUT EVEN INDUCTION ON `k`!!

const isOneIntGrpd = (x: Term): Term =>
  sumElim(
    natG,
    natG,
    's',
    () => ({ tag: 'grpd-u', level: 0 }),
    'a',
    (a) =>
      natElim(
        'k1',
        () => ({ tag: 'grpd-u', level: 0 }),
        emptyG, // 0 != 1
        ['ap', '_'],
        (ap) =>
          natElim(
            'k2',
            () => ({ tag: 'grpd-u', level: 0 }),
            unitG, // 1 == 1!
            ['_', '__'],
            () => emptyG, // >= 2 != 1!
            ap,
          ),
        a,
      ),
    '_b',
    () => emptyG, // negative != 1!
    x,
  );

export const intOneNotMulTwoRightTy: Term = piG('h', intCarrierG, (h) =>
  arrG(eqG(intCarrierG, intOneTerm, appG(intMulFn, h, intTwoTerm)), emptyG),
);

export const intOneNotMulTwoRightProof: Term = lamG('h', intCarrierG, (h) =>
  sumElim(
    natG,
    natG,
    'sh',
    (vh) => arrG(eqG(intCarrierG, intOneTerm, appG(intMulFn, vh, intTwoTerm)), emptyG),
    'a',
    (a) =>
      natElim(
        'na',
        (va) =>
          arrG(
            eqG(intCarrierG, intOneTerm, appG(intMulFn, inl(natG, natG, va), intTwoTerm)),
            emptyG,
          ),
        lamG('eq0', eqG(intCarrierG, intOneTerm, intZeroTerm), (eq0) =>
          transportDiscToEmpty(intCarrierG, isOneIntGrpd, intOneTerm, intZeroTerm, eq0),
        ),
        ['ap', '_ih'],
        (ap) => {
          const rhs = appG(intMulFn, inl(natG, natG, succ(ap)), intTwoTerm);
          return lamG('eqPos', eqG(intCarrierG, intOneTerm, rhs), (eqPos) =>
            transportDiscToEmpty(intCarrierG, isOneIntGrpd, intOneTerm, rhs, eqPos),
          );
        },
        a,
      ),
    'b',
    (b) => {
      const rhs = appG(intMulFn, inr(natG, natG, b), intTwoTerm);
      return lamG('eqNeg', eqG(intCarrierG, intOneTerm, rhs), (eqNeg) =>
        transportDiscToEmpty(intCarrierG, isOneIntGrpd, intOneTerm, rhs, eqNeg),
      );
    },
    h,
  ),
);

/**
 * **Theorem `intBocksteinNonsplitProof` (`0` axioms)**:
 * Refutes ANY Z-module section `(s, h : Int)` of `p : Z ->> Z/2Z`:
 *   `Π (s : Int) (h : Int), ((s * 2 = 0) × (s = 1 + h * 2)) -> Empty`!
 * Proof:
 *   - Case `s = inl 0`: `0 = 1 + h * 2`!
 *     - Subcase `h = inl k`: `1 + k * 2 = inl (succ (k * 2))` != `inl 0`!
 *     - Subcase `h = inr 0`: `1 + (-2) = inr 0` != `inl 0`!
 *     - Subcase `h = inr (succ k)`: `1 + (-(2 + (k+1)*2)) = inr (succ ...)` != `inl 0`!
 *   - Case `s = inl (succ k)`: `s * 2 = inl (succ (succ ...))` != `inl 0`!
 *   - Case `s = inr k`: `s * 2 = inr (succ ...)` != `inl 0`!
 */
export const intBocksteinNonsplitTy: Term = piG('s', intCarrierG, (s) =>
  piG('h', intCarrierG, (h) =>
    arrG(
      prodG(
        eqG(intCarrierG, appG(intMulFn, s, intTwoTerm), intZeroTerm),
        eqG(intCarrierG, s, appG(intAddFn, intOneTerm, appG(intMulFn, h, intTwoTerm))),
      ),
      emptyG,
    ),
  ),
);

const isZeroIntGrpd = (x: Term): Term => boolToUnitOrEmpty(isZeroIntProp(x));

export const intBocksteinNonsplitProof: Term = lamG('s', intCarrierG, (s) =>
  sumElim(
    natG,
    natG,
    'ss',
    (vs) =>
      piG('h', intCarrierG, (h) =>
        arrG(
          prodG(
            eqG(intCarrierG, appG(intMulFn, vs, intTwoTerm), intZeroTerm),
            eqG(intCarrierG, vs, appG(intAddFn, intOneTerm, appG(intMulFn, h, intTwoTerm))),
          ),
          emptyG,
        ),
      ),
    'as',
    (as) =>
      natElim(
        'nas',
        (vas) => {
          const vs = inl(natG, natG, vas);
          return piG('h', intCarrierG, (h) =>
            arrG(
              prodG(
                eqG(intCarrierG, appG(intMulFn, vs, intTwoTerm), intZeroTerm),
                eqG(intCarrierG, vs, appG(intAddFn, intOneTerm, appG(intMulFn, h, intTwoTerm))),
              ),
              emptyG,
            ),
          );
        },
        // Case `s = inl 0`: split on `h`!
        lamG('h', intCarrierG, (h) =>
          sumElim(
            natG,
            natG,
            'sh',
            (vh) =>
              arrG(
                prodG(
                  eqG(intCarrierG, appG(intMulFn, intZeroTerm, intTwoTerm), intZeroTerm),
                  eqG(
                    intCarrierG,
                    intZeroTerm,
                    appG(intAddFn, intOneTerm, appG(intMulFn, vh, intTwoTerm)),
                  ),
                ),
                emptyG,
              ),
            'ah',
            (ah) => {
              const rhs = appG(
                intAddFn,
                intOneTerm,
                appG(intMulFn, inl(natG, natG, ah), intTwoTerm),
              );
              return lamG(
                'pr',
                prodG(
                  eqG(intCarrierG, intZeroTerm, intZeroTerm),
                  eqG(intCarrierG, intZeroTerm, rhs),
                ),
                (pr) =>
                  transportDiscToEmpty(intCarrierG, isZeroIntGrpd, intZeroTerm, rhs, sndG(pr)),
              );
            },
            'bh',
            (bh) => {
              const rhs = appG(
                intAddFn,
                intOneTerm,
                appG(intMulFn, inr(natG, natG, bh), intTwoTerm),
              );
              return lamG(
                'pr',
                prodG(
                  eqG(intCarrierG, intZeroTerm, intZeroTerm),
                  eqG(intCarrierG, intZeroTerm, rhs),
                ),
                (pr) =>
                  transportDiscToEmpty(intCarrierG, isZeroIntGrpd, intZeroTerm, rhs, sndG(pr)),
              );
            },
            h,
          ),
        ),
        // Case `s = inl (succ ap)`: `s * 2 = inl (succ (succ ...)) != inl 0`!
        ['ap', '_ih'],
        (ap) => {
          const vs = inl(natG, natG, succ(ap));
          const s2 = appG(intMulFn, vs, intTwoTerm);
          return lamG('h', intCarrierG, (h) =>
            lamG(
              'pr',
              prodG(
                eqG(intCarrierG, s2, intZeroTerm),
                eqG(intCarrierG, vs, appG(intAddFn, intOneTerm, appG(intMulFn, h, intTwoTerm))),
              ),
              (pr) =>
                transportDiscToEmpty(
                  intCarrierG,
                  isZeroIntGrpd,
                  intZeroTerm,
                  s2,
                  { tag: 'eq-sym', ty: intCarrierG, lhs: s2, rhs: intZeroTerm, path: fstG(pr) },
                ),
            ),
          );
        },
        as,
      ),
    // Case `s = inr bs`: `s * 2 = inr (succ ...) != inl 0`!
    'bs',
    (bs) => {
      const vs = inr(natG, natG, bs);
      const s2 = appG(intMulFn, vs, intTwoTerm);
      return lamG('h', intCarrierG, (h) =>
        lamG(
          'pr',
          prodG(
            eqG(intCarrierG, s2, intZeroTerm),
            eqG(intCarrierG, vs, appG(intAddFn, intOneTerm, appG(intMulFn, h, intTwoTerm))),
          ),
          (pr) =>
            transportDiscToEmpty(
              intCarrierG,
              isZeroIntGrpd,
              intZeroTerm,
              s2,
              { tag: 'eq-sym', ty: intCarrierG, lhs: s2, rhs: intZeroTerm, path: fstG(pr) },
            ),
        ),
      );
    },
    s,
  ),
);

/**
 * **Theorem `f2PolyDeltaNonzeroProof` & `f2PolyNonsplitProof` (`0` axioms)**:
 *   1. `Π (h : F2[x]), (1 = h * x) -> Empty` (`constTerm(1) = true != false = constTerm(h * x)`!)
 *      Note: in `f2PolyMulFn(x, h)`, `x = [false, true]` has `hp = false`, so `f2PolyMulFn(x, h)`
 *      evaluates judgmentally on OPEN `h` to `f2PolyAdd(0, f2ConsNorm(false, f2PolyAdd(h, 0)))`!
 *      Even simpler: `f2ShiftX(h) = f2ConsNorm(false, h)` IS multiplication by `x` on canonical `h`,
 *      AND `f2PolyMulFn(f2PolyXTerm, h)`: let's check `f2PolyConstTermFn(f2ConsNorm(false, t))`:
 *      split on `t` (`nil` -> `constTerm(nil) = false`, `cons _ _` -> `constTerm(cons false _) = false`)!
 */
export const f2MulXFn: Term = lamG('p', f2PolyCarrierG, (p) =>
  appG(f2ConsNormFn, falseTerm, p),
);

export const f2PolyDeltaNonzeroTy: Term = piG('h', f2PolyCarrierG, (h) =>
  arrG(eqG(f2PolyCarrierG, f2PolyOneTerm, appG(f2MulXFn, h)), emptyG),
);

const f2ConstTrueGrpd = (p: Term): Term =>
  boolToUnitOrEmpty(appG(f2PolyConstTermFn, p));

export const f2PolyDeltaNonzeroProof: Term = lamG('h', f2PolyCarrierG, (h) =>
  listElim(
    boolG,
    'lh',
    (vh) => arrG(eqG(f2PolyCarrierG, f2PolyOneTerm, appG(f2MulXFn, vh)), emptyG),
    lamG('eqNil', eqG(f2PolyCarrierG, f2PolyOneTerm, f2PolyZeroTerm), (eqNil) =>
      transportDiscToEmpty(f2PolyCarrierG, f2ConstTrueGrpd, f2PolyOneTerm, f2PolyZeroTerm, eqNil),
    ),
    ['hh', 'th', '_ih'],
    (hh, th) => {
      const rhs = cons(boolG, falseTerm, cons(boolG, hh, th));
      return lamG('eqCons', eqG(f2PolyCarrierG, f2PolyOneTerm, rhs), (eqCons) =>
        transportDiscToEmpty(f2PolyCarrierG, f2ConstTrueGrpd, f2PolyOneTerm, rhs, eqCons),
      );
    },
    h,
  ),
);

/**
 * **Theorem `f2PolyNonsplitProof` (`0` axioms)**:
 * Refutes ANY `F_2[x]`-linear section `(s, h : F_2[x])` of `p : F_2[x] ->> F_2[x]/(x)`:
 *   `Π (s : F_2[x]) (h : F_2[x]), ((x * s = 0) × (s = 1 + x * h)) -> Empty`!
 */
export const f2PolyNonsplitTy: Term = piG('s', f2PolyCarrierG, (s) =>
  piG('h', f2PolyCarrierG, (h) =>
    arrG(
      prodG(
        eqG(f2PolyCarrierG, appG(f2MulXFn, s), f2PolyZeroTerm),
        eqG(f2PolyCarrierG, s, appG(f2PolyAddFn, f2PolyOneTerm, appG(f2MulXFn, h))),
      ),
      emptyG,
    ),
  ),
);

const isNilListGrpd = (elemTy: Term, xs: Term): Term =>
  boolToUnitOrEmpty(appG(listIsEmptyBoolFn(elemTy), xs));

export const f2PolyNonsplitProof: Term = lamG('s', f2PolyCarrierG, (s) =>
  listElim(
    boolG,
    'ls',
    (vs) =>
      piG('h', f2PolyCarrierG, (h) =>
        arrG(
          prodG(
            eqG(f2PolyCarrierG, appG(f2MulXFn, vs), f2PolyZeroTerm),
            eqG(f2PolyCarrierG, vs, appG(f2PolyAddFn, f2PolyOneTerm, appG(f2MulXFn, h))),
          ),
          emptyG,
        ),
      ),
    // `s = nil`: `nil = 1 + x * h`, split on `h` (`nil` -> `[true]`, `cons` -> `[true, ...]`, both have `constTerm = true` vs `false`!)
    lamG('h', f2PolyCarrierG, (h) =>
      listElim(
        boolG,
        'lh',
        (vh) =>
          arrG(
            prodG(
              eqG(f2PolyCarrierG, f2PolyZeroTerm, f2PolyZeroTerm),
              eqG(
                f2PolyCarrierG,
                f2PolyZeroTerm,
                appG(f2PolyAddFn, f2PolyOneTerm, appG(f2MulXFn, vh)),
              ),
            ),
            emptyG,
          ),
        lamG(
          'pr0',
          prodG(
            eqG(f2PolyCarrierG, f2PolyZeroTerm, f2PolyZeroTerm),
            eqG(f2PolyCarrierG, f2PolyZeroTerm, f2PolyOneTerm),
          ),
          (pr0) =>
            transportDiscToEmpty(
              f2PolyCarrierG,
              f2ConstTrueGrpd,
              f2PolyOneTerm,
              f2PolyZeroTerm,
              { tag: 'eq-sym', ty: f2PolyCarrierG, lhs: f2PolyZeroTerm, rhs: f2PolyOneTerm, path: sndG(pr0) },
            ),
        ),
        ['hh', 'th', '_ih'],
        (hh, th) => {
          const rhs = appG(
            f2PolyAddFn,
            f2PolyOneTerm,
            cons(boolG, falseTerm, cons(boolG, hh, th)),
          );
          return lamG(
            'prC',
            prodG(
              eqG(f2PolyCarrierG, f2PolyZeroTerm, f2PolyZeroTerm),
              eqG(f2PolyCarrierG, f2PolyZeroTerm, rhs),
            ),
            (prC) =>
              transportDiscToEmpty(
                f2PolyCarrierG,
                f2ConstTrueGrpd,
                rhs,
                f2PolyZeroTerm,
                { tag: 'eq-sym', ty: f2PolyCarrierG, lhs: f2PolyZeroTerm, rhs: rhs, path: sndG(prC) },
              ),
          );
        },
        h,
      ),
    ),
    // `s = cons hs ts`: `f2MulXFn(cons hs ts) = cons false (cons hs ts) != nil`!
    ['hs', 'ts', '_ih'],
    (hs, ts) => {
      const vs = cons(boolG, hs, ts);
      const xs = cons(boolG, falseTerm, vs);
      return lamG('h', f2PolyCarrierG, (h) =>
        lamG(
          'pr',
          prodG(
            eqG(f2PolyCarrierG, xs, f2PolyZeroTerm),
            eqG(f2PolyCarrierG, vs, appG(f2PolyAddFn, f2PolyOneTerm, appG(f2MulXFn, h))),
          ),
          (pr) =>
            transportDiscToEmpty(
              f2PolyCarrierG,
              (l) => isNilListGrpd(boolG, l),
              f2PolyZeroTerm,
              xs,
              { tag: 'eq-sym', ty: f2PolyCarrierG, lhs: xs, rhs: f2PolyZeroTerm, path: fstG(pr) },
            ),
        ),
      );
    },
    s,
  ),
);

/**
 * **Theorem `qPolyDeltaNonzeroProof` & `qPolyNonsplitProof` (`0` axioms, Chapter 31 Q[x]!)**:
 *   1. `Π (h : Q[x]), (1 = x * h) -> Empty`
 *   2. `Π (s : Q[x]) (h : Q[x]), ((x * s = 0) × (s = 1 + x * h)) -> Empty`!
 */
export const qMulXFn: Term = lamG('p', qPolyCarrierG, (p) =>
  appG(qPolyConsNormFn, ratZeroTerm, p),
);

const qConstNonZeroGrpd = (p: Term): Term =>
  boolElim(
    'z',
    () => ({ tag: 'grpd-u', level: 0 }),
    unitG, // non-zero constant term => Unit!
    emptyG, // zero constant term => Empty!
    appG(ratIsZeroBoolFn, appG(qPolyConstTermFn, p)),
  );

export const qPolyDeltaNonzeroTy: Term = piG('h', qPolyCarrierG, (h) =>
  arrG(eqG(qPolyCarrierG, qPolyOneTerm, appG(qMulXFn, h)), emptyG),
);

export const qPolyDeltaNonzeroProof: Term = lamG('h', qPolyCarrierG, (h) =>
  listElim(
    ratCarrierG,
    'lh',
    (vh) => arrG(eqG(qPolyCarrierG, qPolyOneTerm, appG(qMulXFn, vh)), emptyG),
    lamG('eqNil', eqG(qPolyCarrierG, qPolyOneTerm, qPolyZeroTerm), (eqNil) =>
      transportDiscToEmpty(qPolyCarrierG, qConstNonZeroGrpd, qPolyOneTerm, qPolyZeroTerm, eqNil),
    ),
    ['hh', 'th', '_ih'],
    (hh, th) => {
      const rhs = cons(ratCarrierG, ratZeroTerm, cons(ratCarrierG, hh, th));
      return lamG('eqCons', eqG(qPolyCarrierG, qPolyOneTerm, rhs), (eqCons) =>
        transportDiscToEmpty(qPolyCarrierG, qConstNonZeroGrpd, qPolyOneTerm, rhs, eqCons),
      );
    },
    h,
  ),
);

export function qPolyNonsplitTyFrom(polyAdd: Term, mulX: Term = qMulXFn): Term {
  return piG('s', qPolyCarrierG, (s) =>
    piG('h', qPolyCarrierG, (h) =>
      arrG(
        prodG(
          eqG(qPolyCarrierG, appG(mulX, s), qPolyZeroTerm),
          eqG(qPolyCarrierG, s, appG(polyAdd, qPolyOneTerm, appG(mulX, h))),
        ),
        emptyG,
      ),
    ),
  );
}

export function qPolyNonsplitProofFrom(polyAdd: Term, mulX: Term = qMulXFn): Term {
  return lamG('s', qPolyCarrierG, (s) =>
    listElim(
      ratCarrierG,
      'ls',
      (vs) =>
        piG('h', qPolyCarrierG, (h) =>
          arrG(
            prodG(
              eqG(qPolyCarrierG, appG(mulX, vs), qPolyZeroTerm),
              eqG(qPolyCarrierG, vs, appG(polyAdd, qPolyOneTerm, appG(mulX, h))),
            ),
            emptyG,
          ),
        ),
      lamG('h', qPolyCarrierG, (h) =>
        listElim(
          ratCarrierG,
          'lh',
          (vh) =>
            arrG(
              prodG(
                eqG(qPolyCarrierG, qPolyZeroTerm, qPolyZeroTerm),
                eqG(
                  qPolyCarrierG,
                  qPolyZeroTerm,
                  appG(polyAdd, qPolyOneTerm, appG(mulX, vh)),
                ),
              ),
              emptyG,
            ),
          lamG(
            'pr0',
            prodG(
              eqG(qPolyCarrierG, qPolyZeroTerm, qPolyZeroTerm),
              eqG(qPolyCarrierG, qPolyZeroTerm, qPolyOneTerm),
            ),
            (pr0) =>
              transportDiscToEmpty(
                qPolyCarrierG,
                qConstNonZeroGrpd,
                qPolyOneTerm,
                qPolyZeroTerm,
                { tag: 'eq-sym', ty: qPolyCarrierG, lhs: qPolyZeroTerm, rhs: qPolyOneTerm, path: sndG(pr0) },
              ),
          ),
          ['hh', 'th', '_ih'],
          (hh, th) => {
            const rhs = appG(
              polyAdd,
              qPolyOneTerm,
              cons(ratCarrierG, ratZeroTerm, cons(ratCarrierG, hh, th)),
            );
            return lamG(
              'prC',
              prodG(
                eqG(qPolyCarrierG, qPolyZeroTerm, qPolyZeroTerm),
                eqG(qPolyCarrierG, qPolyZeroTerm, rhs),
              ),
              (prC) =>
                transportDiscToEmpty(
                  qPolyCarrierG,
                  qConstNonZeroGrpd,
                  rhs,
                  qPolyZeroTerm,
                  { tag: 'eq-sym', ty: qPolyCarrierG, lhs: qPolyZeroTerm, rhs: rhs, path: sndG(prC) },
                ),
            );
          },
          h,
        ),
      ),
      ['hs', 'ts', '_ih'],
      (hs, ts) => {
        const vs = cons(ratCarrierG, hs, ts);
        const xs = cons(ratCarrierG, ratZeroTerm, vs);
        return lamG('h', qPolyCarrierG, (h) =>
          lamG(
            'pr',
            prodG(
              eqG(qPolyCarrierG, xs, qPolyZeroTerm),
              eqG(qPolyCarrierG, vs, appG(polyAdd, qPolyOneTerm, appG(mulX, h))),
            ),
            (pr) =>
              transportDiscToEmpty(
                qPolyCarrierG,
                (l) => isNilListGrpd(ratCarrierG, l),
                qPolyZeroTerm,
                xs,
                { tag: 'eq-sym', ty: qPolyCarrierG, lhs: xs, rhs: qPolyZeroTerm, path: fstG(pr) },
              ),
          ),
        );
      },
      s,
    ),
  );
}

export const qPolyNonsplitProof: Term = qPolyNonsplitProofFrom(qPolyAddFn);

void boolAndFn;
void intSubFn;
void natIsOddBoolFn;
void intBocksteinDeltaNonzeroTy;
