/**
 * Phase 3 Standard Library: Equivalences, Truncation Levels (`IsSet`, `IsDiscreteCat`,
 * `IsNCat`), `homToPath`, `IsIsoCell`, and Equivalence Transfer of `IsSet`.
 *
 * All definitions are pure `Grpd` (`SigmaGrpd`, `PiGrpd`, `EqGrpd`) terms matching
 * `src/stdlib_types.ts` judgmentally!
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  compCell,
  coreInclFun,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  fappCell,
  fstG,
  homCat,
  idCell,
  lamG,
  objGrpd,
  pairG,
  pairNonDepG,
  pathCat,
  piG,
  prodG,
  refl,
  sigmaG,
  sndG,
} from '../../prebuilt/types/builders';

/**
 * `IsEquivMap(A, B, f)` :=
 *   `Sigma (g : B -> A), (Pi (x : A), g(f(x)) =_A x) x (Pi (y : B), f(g(y)) =_B y)`
 */
export function isEquivMapG(A: Term, B: Term, f: Term): Term {
  return sigmaG('inv', arrG(B, A), (g) =>
    prodG(
      piG('x', A, (x) => eqG(A, appG(g, appG(f, x)), x)),
      piG('y', B, (y) => eqG(B, appG(f, appG(g, y)), y)),
    ),
  );
}

/** `TypeEquiv(A, B)` := `Sigma (f : A -> B), IsEquivMap(A, B, f)` */
export function typeEquivG(A: Term, B: Term): Term {
  return sigmaG('to', arrG(A, B), (f) => isEquivMapG(A, B, f));
}

/** Construct an inhabitant of `TypeEquiv(A, B)` from `(to, from, leftInv, rightInv)`. */
export function mkTypeEquiv(
  A: Term,
  B: Term,
  to: Term,
  from: Term,
  leftInv: Term,
  rightInv: Term,
): Term {
  const leftLawTy = (g: Term): Term => piG('x', A, (x) => eqG(A, appG(g, appG(to, x)), x));
  const rightLawTy = (g: Term): Term => piG('y', B, (y) => eqG(B, appG(to, appG(g, y)), y));
  const isEquivWitness = pairG(
    'inv',
    arrG(B, A),
    (g) => prodG(leftLawTy(g), rightLawTy(g)),
    from,
    pairNonDepG(leftLawTy(from), rightLawTy(from), leftInv, rightInv),
  );
  return pairG('to', arrG(A, B), (f) => isEquivMapG(A, B, f), to, isEquivWitness);
}

/** `IsSetGrpd(A)` := `Pi (x y : A) (p q : x =_A y), p =_{x = y} q` */
export function isSetGrpdG(A: Term): Term {
  return piG('x', A, (x) =>
    piG('y', A, (y) =>
      piG('p', eqG(A, x, y), (p) =>
        piG('q', eqG(A, x, y), (q) => eqG(eqG(A, x, y), p, q)),
      ),
    ),
  );
}

/**
 * `IsGroupoidalCat1(C)` :=
 *   `Pi (x y : Obj C), IsEquivMap(x =_{Obj C} y, Obj(Hom_C(x, y)), p |-> Core_incl(C)[p])`
 */
export function isGroupoidalCat1G(C: CatTerm): Term {
  const objC = objGrpd(C);
  return piG('x', objC, (x) =>
    piG('y', objC, (y) =>
      isEquivMapG(
        eqG(objC, x, y),
        objGrpd(homCat(C, x, y)),
        lamG('p', eqG(objC, x, y), (p) =>
          fappCell(pathCat(objC), C, coreInclFun(C), x, y, p),
        ),
      ),
    ),
  );
}

/** `IsDiscreteCat(C)` := `IsSetGrpd(Obj C) x IsGroupoidalCat1(C)` */
export function isDiscreteCatG(C: CatTerm): Term {
  return prodG(isSetGrpdG(objGrpd(C)), isGroupoidalCat1G(C));
}

/** Recursive categorical truncation level `IsNCat(n, C)`. */
export function isNCatG(n: number, C: CatTerm): Term {
  if (n <= 0) return isDiscreteCatG(C);
  const objC = objGrpd(C);
  return piG('x', objC, (x) => piG('y', objC, (y) => isNCatG(n - 1, homCat(C, x, y))));
}

/**
 * Extract `homToPath(C, disc, x, y, alpha) : x =_{Obj C} y` from
 * `disc : IsDiscreteCat(C)` and `alpha : Obj(Hom_C(x, y))`.
 */
export function homToPath(
  _C: CatTerm,
  disc: Term,
  x: Term,
  y: Term,
  alpha: Term,
): Term {
  const grpWitness = sndG(disc);
  const equivAtXY = appG(grpWitness, x, y);
  const invMap = fstG(equivAtXY);
  return appG(invMap, alpha);
}

/**
 * Categorical isomorphism predicate `IsIsoCell(C, x, y, f)` :=
 *   `Sigma (g : Hom_C(y, x)), (g o f = id_x) x (f o g = id_y)`
 */
export function isIsoCellG(C: CatTerm, x: Term, y: Term, f: Term): Term {
  const homYX = objGrpd(homCat(C, y, x));
  const homXX = objGrpd(homCat(C, x, x));
  const homYY = objGrpd(homCat(C, y, y));
  return sigmaG('g', homYX, (g) =>
    prodG(
      eqG(homXX, compCell(C, x, y, x, g, f), idCell(C, x)),
      eqG(homYY, compCell(C, y, x, y, f, g), idCell(C, y)),
    ),
  );
}

/**
 * Path groupoid lemma `pathRightInvCancel : r o sym(r) = refl(v)` for `r : u =_A v`,
 * proved in 1 step by `eqJ`!
 */
export function pathRightInvCancel(A: Term, u: Term, v: Term, r: Term): Term {
  return eqJ(
    A,
    u,
    ['v0', 'r0'],
    (v0, r0) =>
      eqG(
        eqG(A, v0, v0),
        eqTrans(A, v0, u, v0, r0, eqSym(A, u, v0, r0)),
        refl(A, v0),
      ),
    refl(eqG(A, u, u), refl(A, u)),
    v,
    r,
  );
}

/**
 * Transfer `IsSet(B)` along any equivalence `equivAB : TypeEquiv(A, B)` to obtain
 * `IsSet(A)` (`Pi (x y : A) (p q : x = y), p = q`)!
 */
export function isSetFromEquiv(
  A: Term,
  B: Term,
  equivAB: Term,
  isSetB: Term,
): Term {
  const f = fstG(equivAB);
  const g = fstG(sndG(equivAB));
  const eta = fstG(sndG(sndG(equivAB))); // Pi (x : A), g(f(x)) =_A x

  const retractPath = (x: Term, y: Term, p: Term): Term => {
    const apFp = eqAp(A, B, f, x, y, p);
    const apGFp = eqAp(B, A, g, appG(f, x), appG(f, y), apFp);
    const etaXInv = eqSym(A, appG(g, appG(f, x)), x, appG(eta, x));
    const etaY = appG(eta, y);
    return eqTrans(
      A,
      x,
      appG(g, appG(f, y)),
      y,
      etaY,
      eqTrans(A, x, appG(g, appG(f, x)), appG(g, appG(f, y)), apGFp, etaXInv),
    );
  };

  // Lemma: for all x, y, p : x =_A y, retractPath(x, y, p) = p (by J + pathRightInvCancel)
  const retractCancel = (x: Term, y: Term, p: Term): Term =>
    eqJ(
      A,
      x,
      ['y0', 'p0'],
      (y0, p0) => eqG(eqG(A, x, y0), retractPath(x, y0, p0), p0),
      pathRightInvCancel(A, appG(g, appG(f, x)), x, appG(eta, x)),
      y,
      p,
    );

  return lamG('x', A, (x) =>
    lamG('y', A, (y) =>
      lamG('p', eqG(A, x, y), (p) =>
        lamG('q', eqG(A, x, y), (q) => {
          const eqAB = eqG(A, x, y);
          const eqB = eqG(B, appG(f, x), appG(f, y));
          const apFp = eqAp(A, B, f, x, y, p);
          const apFq = eqAp(A, B, f, x, y, q);
          const bCollapse = appG(isSetB, appG(f, x), appG(f, y), apFp, apFq);
          const whiskerFn = lamG('h', eqB, (h) => {
            const apGh = eqAp(B, A, g, appG(f, x), appG(f, y), h);
            const etaXInv = eqSym(A, appG(g, appG(f, x)), x, appG(eta, x));
            return eqTrans(
              A,
              x,
              appG(g, appG(f, y)),
              y,
              appG(eta, y),
              eqTrans(A, x, appG(g, appG(f, x)), appG(g, appG(f, y)), apGh, etaXInv),
            );
          });
          const mid = eqAp(eqB, eqAB, whiskerFn, apFp, apFq, bCollapse);
          const leftCancel = eqSym(eqAB, retractPath(x, y, p), p, retractCancel(x, y, p));
          const rightCancel = retractCancel(x, y, q);
          return eqTrans(
            eqAB,
            p,
            retractPath(x, y, q),
            q,
            rightCancel,
            eqTrans(eqAB, p, retractPath(x, y, p), retractPath(x, y, q), mid, leftCancel),
          );
        }),
      ),
    ),
  );
}
