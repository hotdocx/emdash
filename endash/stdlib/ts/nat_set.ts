/**
 * Phase 3 Standard Library: `Nat` Disjointness (`0 != succ n`), `succ` Injectivity,
 * and `IsSetGrpd(Nat)` proved purely in `endash`'s intensional MLTT via large
 * elimination (`Grpd(0) : Grpd(1)`).
 */

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  emptyExFalso,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  grpdU,
  lamG,
  natElim,
  natG,
  piG,
  refl,
  succ,
  tt,
  unitG,
  zero,
} from '../../prebuilt/types/builders';
import { isSetGrpdG } from './equiv';

export const succMapG: Term = lamG('n', natG, (n) => succ(n));

export const natPredMapG: Term = lamG('n', natG, (n) =>
  natElim('k', () => natG, zero, ['p', '_ih'], (p) => p, n),
);

/** `NatZeroCode : Nat -> Grpd(0)` sending `0 |-> Unit`, `succ _ |-> Empty`. */
export const natZeroCodeG: Term = lamG('n', natG, (n) =>
  natElim('k', () => grpdU(0), unitG, ['_', '_ih'], () => emptyG, n),
);

/** Theorem `natZeroNeqSucc : Pi (n : Nat), (0 = succ n) -> Empty` */
export const natZeroNeqSuccTy: Term = piG('n', natG, (n) =>
  arrG(eqG(natG, zero, succ(n)), emptyG),
);

export const natZeroNeqSuccProof: Term = lamG('n', natG, (n) =>
  lamG('eq', eqG(natG, zero, succ(n)), (eq) =>
    eqJ(
      natG,
      zero,
      ['y', '_p'],
      (y) => appG(natZeroCodeG, y),
      tt,
      succ(n),
      eq,
    ),
  ),
);

/** Theorem `natSuccInj : Pi (m n : Nat), (succ m = succ n) -> (m = n)` */
export const natSuccInjTy: Term = piG('m', natG, (m) =>
  piG('n', natG, (n) => arrG(eqG(natG, succ(m), succ(n)), eqG(natG, m, n))),
);

export const natSuccInjProof: Term = lamG('m', natG, (m) =>
  lamG('n', natG, (n) =>
    lamG('eq', eqG(natG, succ(m), succ(n)), (eq) =>
      eqAp(natG, natG, natPredMapG, succ(m), succ(n), eq),
    ),
  ),
);

/**
 * Symmetric observational equality family `natEqCode : Nat -> Nat -> Grpd(0)`:
 *   `natEqCode(0, 0) = Unit`
 *   `natEqCode(0, succ _) = Empty`
 *   `natEqCode(succ _, 0) = Empty`
 *   `natEqCode(succ m, succ n) = natEqCode(m, n)`
 */
export const natEqCodeG: Term = lamG('m', natG, (m) =>
  natElim(
    'k',
    () => arrG(natG, grpdU(0)),
    lamG('n', natG, (n) =>
      natElim('j', () => grpdU(0), unitG, ['_', '_ih'], () => emptyG, n),
    ),
    ['m0', 'ihM'],
    (_m0, ihM) =>
      lamG('n', natG, (n) =>
        natElim(
          'j',
          () => grpdU(0),
          emptyG,
          ['n0', '_ihN'],
          (n0) => appG(ihM, n0),
          n,
        ),
      ),
    m,
  ),
);

/** `natEqCodeRefl : Pi (m : Nat), natEqCode m m` */
export const natEqCodeReflProof: Term = lamG('m', natG, (m) =>
  natElim(
    'k',
    (k) => appG(natEqCodeG, k, k),
    tt,
    ['_m0', 'ih'],
    (_m0, ih) => ih,
    m,
  ),
);

/** `natEncodeEq : Pi (m n : Nat), (m = n) -> natEqCode m n` */
export const natEncodeEqProof: Term = lamG('m', natG, (m) =>
  lamG('n', natG, (n) =>
    lamG('p', eqG(natG, m, n), (p) =>
      eqJ(
        natG,
        m,
        ['y', '_p'],
        (y) => appG(natEqCodeG, m, y),
        appG(natEqCodeReflProof, m),
        n,
        p,
      ),
    ),
  ),
);

/** `natDecodeEq : Pi (m n : Nat), natEqCode m n -> (m = n)` */
export const natDecodeEqProof: Term = lamG('m', natG, (m) =>
  natElim(
    'k',
    (k) => piG('n', natG, (n) => arrG(appG(natEqCodeG, k, n), eqG(natG, k, n))),
    lamG('n', natG, (n) =>
      natElim(
        'j',
        (j) => arrG(appG(natEqCodeG, zero, j), eqG(natG, zero, j)),
        lamG('_u', unitG, () => refl(natG, zero)),
        ['n0', '_ihN'],
        (n0) => lamG('e', emptyG, (e) => emptyExFalso(eqG(natG, zero, succ(n0)), e)),
        n,
      ),
    ),
    ['m0', 'ihM'],
    (m0, ihM) =>
      lamG('n', natG, (n) =>
        natElim(
          'j',
          (j) => arrG(appG(natEqCodeG, succ(m0), j), eqG(natG, succ(m0), j)),
          lamG('e', emptyG, (e) => emptyExFalso(eqG(natG, succ(m0), zero), e)),
          ['n0', '_ihN'],
          (n0) =>
            lamG('c', appG(natEqCodeG, m0, n0), (c) =>
              eqAp(natG, natG, succMapG, m0, n0, appG(ihM, n0, c)),
            ),
          n,
        ),
      ),
    m,
  ),
);

/** `natDecodeRefl : Pi (m : Nat), natDecodeEq m m (natEqCodeRefl m) = refl m` */
export const natDecodeReflProof: Term = lamG('m', natG, (m) =>
  natElim(
    'k',
    (k) =>
      eqG(
        eqG(natG, k, k),
        appG(natDecodeEqProof, k, k, appG(natEqCodeReflProof, k)),
        refl(natG, k),
      ),
    refl(eqG(natG, zero, zero), refl(natG, zero)),
    ['m0', 'ih'],
    (m0, ih) => {
      const apSuccOnLoop = lamG('q', eqG(natG, m0, m0), (q) =>
        eqAp(natG, natG, succMapG, m0, m0, q),
      );
      return eqAp(
        eqG(natG, m0, m0),
        eqG(natG, succ(m0), succ(m0)),
        apSuccOnLoop,
        appG(natDecodeEqProof, m0, m0, appG(natEqCodeReflProof, m0)),
        refl(natG, m0),
        ih,
      );
    },
    m,
  ),
);

/** `natDecodeEncode : Pi (m n : Nat) (p : m = n), natDecodeEq m n (natEncodeEq m n p) = p` */
export const natDecodeEncodeProof: Term = lamG('m', natG, (m) =>
  lamG('n', natG, (n) =>
    lamG('p', eqG(natG, m, n), (p) =>
      eqJ(
        natG,
        m,
        ['y', 'q'],
        (y, q) =>
          eqG(
            eqG(natG, m, y),
            appG(natDecodeEqProof, m, y, appG(natEncodeEqProof, m, y, q)),
            q,
          ),
        appG(natDecodeReflProof, m),
        n,
        p,
      ),
    ),
  ),
);

/** `natEqCodeIsProp : Pi (m n : Nat) (c d : natEqCode m n), c = d` */
const codeIsProp = (unitProof: Term): Term => lamG('m', natG, (m) =>
  natElim(
    'k',
    (k) =>
      piG('n', natG, (n) =>
        piG('c', appG(natEqCodeG, k, n), (c) =>
          piG('d', appG(natEqCodeG, k, n), (d) => eqG(appG(natEqCodeG, k, n), c, d)),
        ),
      ),
    lamG('n', natG, (n) =>
      natElim(
        'j',
        (j) =>
          piG('c', appG(natEqCodeG, zero, j), (c) =>
            piG('d', appG(natEqCodeG, zero, j), (d) =>
              eqG(appG(natEqCodeG, zero, j), c, d),
            ),
          ),
        unitProof,
        ['_n0', '_ihN'],
        () => lamG('c', emptyG, (c) => lamG('d', emptyG, (d) => emptyExFalso(eqG(emptyG, c, d), c))),
        n,
      ),
    ),
    ['m0', 'ihM'],
    (m0, ihM) =>
      lamG('n', natG, (n) =>
        natElim(
          'j',
          (j) =>
            piG('c', appG(natEqCodeG, succ(m0), j), (c) =>
              piG('d', appG(natEqCodeG, succ(m0), j), (d) =>
                eqG(appG(natEqCodeG, succ(m0), j), c, d),
              ),
            ),
          lamG('c', emptyG, (c) => lamG('d', emptyG, (d) => emptyExFalso(eqG(emptyG, c, d), c))),
          ['n0', '_ihN'],
          (n0) => appG(ihM, n0),
          n,
        ),
      ),
    m,
  ),
);

export const natEqCodeIsPropProof = codeIsProp(lamG('_c', unitG, () => lamG('_d', unitG, () => refl(unitG, tt))));

/** Theorem `natIsSetProof : IsSetGrpd(Nat)`! */
export const natIsSetTy: Term = isSetGrpdG(natG);

const decodeSet = (law: Term): Term => lamG('m', natG, (m) =>
  lamG('n', natG, (n) =>
    lamG('p', eqG(natG, m, n), (p) =>
      lamG('q', eqG(natG, m, n), (q) => {
        const eqMN = eqG(natG, m, n);
        const codeMN = appG(natEqCodeG, m, n);
        const encP = appG(natEncodeEqProof, m, n, p);
        const encQ = appG(natEncodeEqProof, m, n, q);
        const decP = appG(natDecodeEqProof, m, n, encP);
        const decQ = appG(natDecodeEqProof, m, n, encQ);
        const codeEq = appG(law, m, n, encP, encQ);
        const decEq = eqAp(codeMN, eqMN, appG(natDecodeEqProof, m, n), encP, encQ, codeEq);
        const left = eqSym(eqMN, decP, p, appG(natDecodeEncodeProof, m, n, p));
        const right = appG(natDecodeEncodeProof, m, n, q);
        return eqTrans(
          eqMN,
          p,
          decQ,
          q,
          right,
          eqTrans(eqMN, p, decP, decQ, decEq, left),
        );
      }),
    ),
  ),
);

export const natIsSetProof = decodeSet(natEqCodeIsPropProof);
export const natIsSetFromUnit = (unitProof: Term): Term => decodeSet(codeIsProp(unitProof));
