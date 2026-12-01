/**
 * Phase 2 Standard Library: Directed `PathOut` Coslice & Covariant Yoneda /
 * Arrow Induction (`src/stdlib/yoneda.ts`).
 *
 * Demonstrates that covariant directed arrow induction is 100% derivable in the
 * `endash` standard library from:
 *   1. `Sigma+` (`sigma-cat`),
 *   2. `Rep(Z, x) = Hom_Z(x, -)` (`hom-rep-fun`),
 *   3. Cocartesian lift `(p, id_{E[p](u)})` (`sigma-transport-cell`), and
 *   4. Family functorial transport `E[rho](u0)` (`fapp1` / `fapp0`)
 * with ZERO extra kernel axioms—and satisfies BOTH the reflexivity beta law AND
 * the functorial step law JUDGMENTALLY (proved by `refl`)!
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  catCart,
  catVar,
  compCell,
  eqG,
  fapp0,
  fapp1,
  fibreCat,
  funTypeGrpd,
  homCat,
  homRepFun,
  idCell,
  lamG,
  objGrpd,
  opCat,
  pairG,
  piG,
  refl,
  sigmaCat,
  sigmaTransportCell,
  strictCatU,
} from '../../prebuilt/types/builders';

/**
 * Outgoing directed path / coslice category `PathOut(Z, x) := Sigma+(Z, Hom_Z(x, -))`.
 */
export function pathOutCat(level: number, Z: CatTerm, x: Term): CatTerm {
  return sigmaCat('+', Z, homRepFun(level, Z, x));
}

/**
 * Object `(y, p) : Obj(PathOut(Z, x))` for `y : Obj(Z)` and `p : Hom_Z(x, y)`.
 */
export function pathOutObj(_level: number, Z: CatTerm, x: Term, y: Term, p: Term): Term {
  return pairG('y', objGrpd(Z), (y0) => objGrpd(homCat(Z, x, y0)), y, p);
}

/**
 * Initial / reflexive object `reflOut(Z, x) := (x, id_x) : Obj(PathOut(Z, x))`.
 */
export function reflOutObj(level: number, Z: CatTerm, x: Term): Term {
  return pathOutObj(level, Z, x, x, idCell(Z, x));
}

/**
 * Canonical Yoneda contraction arrow in `PathOut(Z, x)`:
 *   `rho(y, p) := (p, id_p) : Hom(PathOut(Z, x), (x, id_x), (y, p))`
 * Note that `Rep(Z, x)[p](id_x) = p o id_x === p` judgmentally in `endash`!
 */
export function pathOutContractionCell(
  level: number,
  Z: CatTerm,
  x: Term,
  y: Term,
  p: Term,
): Term {
  return sigmaTransportCell(level, Z, homRepFun(level, Z, x), x, y, p, idCell(Z, x));
}

/**
 * Strict extension arrow in `PathOut(Z, x)` induced by `f : Hom_Z(y, y2)`:
 *   `ext(f) := (f, id_{f o p}) : Hom(PathOut(Z, x), (y, p), (y2, f o p))`
 */
export function pathOutExtCell(
  level: number,
  Z: CatTerm,
  x: Term,
  y: Term,
  y2: Term,
  p: Term,
  f: Term,
): Term {
  return sigmaTransportCell(level, Z, homRepFun(level, Z, x), y, y2, f, p);
}

/**
 * Covariant directed arrow / Yoneda induction on objects:
 * Given `E : Functor(PathOut(Z, x), CatCart(level))` and `u0 : Obj(E[(x, id_x)])`,
 * produces `E[rho(y, p)](u0) : Obj(E[(y, p)])` for any `y : Obj(Z)` and `p : Hom_Z(x, y)`.
 */
export function pathOutIndObj(
  level: number,
  Z: CatTerm,
  x: Term,
  E: Term,
  u0: Term,
  y: Term,
  p: Term,
): Term {
  const poCat = pathOutCat(level, Z, x);
  const srcObj = reflOutObj(level, Z, x);
  const dstObj = pathOutObj(level, Z, x, y, p);
  const rho = pathOutContractionCell(level, Z, x, y, p);
  const transportFun = fapp0(
    homCat(poCat, srcObj, dstObj),
    homCat(catCart(level), fapp0(poCat, catCart(level), E, srcObj), fapp0(poCat, catCart(level), E, dstObj)),
    fapp1(poCat, catCart(level), E, srcObj, dstObj),
    rho,
  );
  return fapp0(
    fibreCat(level, poCat, E, srcObj),
    fibreCat(level, poCat, E, dstObj),
    transportFun,
    u0,
  );
}

/**
 * Judgmental reflexivity beta theorem (proved by `refl`!):
 *   `Π (Z : StrictCat 0) (x : Obj Z) (E : Catd(PathOut(Z, x))) (u0 : Obj(E[reflOut])),
 *      pathOutIndObj(Z, x, E, u0, x, id_x) = u0`
 */
export const pathOutIndBetaReflTy: Term = piG('Z_u', strictCatU(0), (_Zu, sZ) => {
  const Z = catVar(sZ);
  return piG('x', objGrpd(Z), (x) => {
    const po = pathOutCat(0, Z, x);
    const r0 = reflOutObj(0, Z, x);
    return piG('E', funTypeGrpd(po, catCart(0)), (E) =>
      piG('u0', objGrpd(fibreCat(0, po, E, r0)), (u0) =>
        eqG(
          objGrpd(fibreCat(0, po, E, r0)),
          pathOutIndObj(0, Z, x, E, u0, x, idCell(Z, x)),
          u0,
        ),
      ),
    );
  });
});

export const pathOutIndBetaReflProof: Term = lamG('Z_u', strictCatU(0), (_Zu, sZ) => {
  const Z = catVar(sZ);
  return lamG('x', objGrpd(Z), (x) => {
    const po = pathOutCat(0, Z, x);
    const r0 = reflOutObj(0, Z, x);
    return lamG('E', funTypeGrpd(po, catCart(0)), (E) =>
      lamG('u0', objGrpd(fibreCat(0, po, E, r0)), (u0) =>
        refl(objGrpd(fibreCat(0, po, E, r0)), u0),
      ),
    );
  });
});

/**
 * Judgmental functorial step theorem (proved by `refl`!):
 *   `E[ext(f)](pathOutIndObj(Z, x, E, u0, y, p)) = pathOutIndObj(Z, x, E, u0, y2, f o p)`
 * EVEN FOR AN OPEN VARIABLE FAMILY `E`!
 */
export const pathOutIndBetaStepTy: Term = piG('Z_u', strictCatU(0), (_Zu, sZ) => {
  const Z = catVar(sZ);
  return piG('x', objGrpd(Z), (x) => {
    const po = pathOutCat(0, Z, x);
    const r0 = reflOutObj(0, Z, x);
    return piG('E', funTypeGrpd(po, catCart(0)), (E) =>
      piG('u0', objGrpd(fibreCat(0, po, E, r0)), (u0) =>
        piG('y', objGrpd(Z), (y) =>
          piG('y2', objGrpd(Z), (y2) =>
            piG('p', objGrpd(homCat(Z, x, y)), (p) =>
              piG('f', objGrpd(homCat(Z, y, y2)), (f) => {
                const yp = pathOutObj(0, Z, x, y, p);
                const y2fp = pathOutObj(0, Z, x, y2, compCell(Z, x, y, y2, f, p));
                const extF = pathOutExtCell(0, Z, x, y, y2, p, f);
                const Ef = fapp0(
                  homCat(po, yp, y2fp),
                  homCat(catCart(0), fapp0(po, catCart(0), E, yp), fapp0(po, catCart(0), E, y2fp)),
                  fapp1(po, catCart(0), E, yp, y2fp),
                  extF,
                );
                const lhs = fapp0(
                  fibreCat(0, po, E, yp),
                  fibreCat(0, po, E, y2fp),
                  Ef,
                  pathOutIndObj(0, Z, x, E, u0, y, p),
                );
                const rhs = pathOutIndObj(0, Z, x, E, u0, y2, compCell(Z, x, y, y2, f, p));
                return eqG(objGrpd(fibreCat(0, po, E, y2fp)), lhs, rhs);
              }),
            ),
          ),
        ),
      ),
    );
  });
});

export const pathOutIndBetaStepProof: Term = lamG('Z_u', strictCatU(0), (_Zu, sZ) => {
  const Z = catVar(sZ);
  return lamG('x', objGrpd(Z), (x) => {
    const po = pathOutCat(0, Z, x);
    const r0 = reflOutObj(0, Z, x);
    return lamG('E', funTypeGrpd(po, catCart(0)), (E) =>
      lamG('u0', objGrpd(fibreCat(0, po, E, r0)), (u0) =>
        lamG('y', objGrpd(Z), (_y) =>
          lamG('y2', objGrpd(Z), (y2) =>
            lamG('p', objGrpd(homCat(Z, x, _y)), (p) =>
              lamG('f', objGrpd(homCat(Z, _y, y2)), (f) => {
                const y2fp = pathOutObj(0, Z, x, y2, compCell(Z, x, _y, y2, f, p));
                return refl(
                  objGrpd(fibreCat(0, po, E, y2fp)),
                  pathOutIndObj(0, Z, x, E, u0, y2, compCell(Z, x, _y, y2, f, p)),
                );
              }),
            ),
          ),
        ),
      ),
    );
  });
});

void opCat;
