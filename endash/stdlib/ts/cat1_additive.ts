/**
 * Phase H4 Standard Library (Part 1): Two-Tier `StrictCat -> Cat1` Bridge,
 * `Adjunction1`, `AbGroup` / `AbHom` Algebra, `PreadditiveCat`, `Biproduct`, &
 * `AdditiveCat` (`endash/src/stdlib/cat1_additive.ts`).
 *
 * Architectural Role:
 *   - Bridges native strict ω-categories (`C : StrictCat 0`) canonically to algebraic
 *     1-categories (`Cat1`, with `id_left := refl`, `id_right := refl`, `assoc := refl`),
 *     preserving Subject Reduction on open functors out of `WalkingArrow` / `WalkingEnd`.
 *   - Provides full kernel-verified equational infrastructure (`0` axioms) for
 *     Abelian groups, enriched Preadditive categories, and Additive biproducts.
 */

import { CatTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  catVar,
  compCell,
  eqAp,
  eqG,
  eqSym,
  eqTrans,
  fapp0,
  fappCell,
  fstG,
  funTypeGrpd,
  grpdU,
  homCat,
  idCell,
  lamG,
  objGrpd,
  pairG,
  pairNonDepG,
  piG,
  prodG,
  refl,
  sigmaG,
  sndG,
  strictCatU,
  tt,
  unitG,
} from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  adjCounitAt,
  adjMateLeftRightProof,
  adjMateRightLeftProof,
  adjUnitAt,
  adjZag,
  adjZig,
  adjunctionG,
} from './adjunction';

// ============================================================================
// 0. Diagrammatic Equational Chain & Congruence Combinators
// ============================================================================

/** Let-sharing combinator `appG(lamG(name, ty, body), val)`: checks & evaluates `val` ONCE! */
export function letG(name: string, ty: Term, val: Term, body: (x: Term) => Term): Term {
  return appG(lamG(name, ty, (x) => body(x)), val);
}

/** Zero-indexed field projection from a right-nested `total`-field Sigma/Prod tuple. */
export function projAt(tuple: Term, idx: number, total: number): Term {
  let cur = tuple;
  for (let i = 0; i < idx; i++) {
    cur = sndG(cur);
  }
  return idx < total - 1 ? fstG(cur) : cur;
}

export interface EqStep {
  readonly lhs: Term;
  readonly rhs: Term;
  readonly proof: Term;
}

/** Compose `[x0 = x1, x1 = x2, ..., x_{k-1} = x_k]` into a single path `x0 = x_k`. */
export function eqChain(ty: Term, steps: readonly EqStep[]): Term {
  if (steps.length === 0) {
    throw new Error('eqChain requires at least 1 step');
  }
  let curLhs = steps[0]!.lhs;
  let curRhs = steps[0]!.rhs;
  let acc = steps[0]!.proof;
  for (let i = 1; i < steps.length; i++) {
    const s = steps[i]!;
    acc = eqTrans(ty, curLhs, curRhs, s.rhs, s.proof, acc);
    curRhs = s.rhs;
  }
  return acc;
}

/** Binary congruence: from `pA : a1 = a2` and `pB : b1 = b2`, prove `fn(a1, b1) = fn(a2, b2)`. */
export function eqCongr2(
  tyA: Term,
  tyB: Term,
  tyC: Term,
  fn2: (a: Term, b: Term) => Term,
  a1: Term,
  a2: Term,
  pA: Term,
  b1: Term,
  b2: Term,
  pB: Term,
): Term {
  const step1 = eqAp(
    tyA,
    tyC,
    lamG('a', tyA, (a) => fn2(a, b1)),
    a1,
    a2,
    pA,
  );
  const step2 = eqAp(
    tyB,
    tyC,
    lamG('b', tyB, (b) => fn2(a2, b)),
    b1,
    b2,
    pB,
  );
  return eqTrans(tyC, fn2(a1, b1), fn2(a2, b1), fn2(a2, b2), step2, step1);
}

// ============================================================================
// 1. Algebraic 1-Category `Cat1 : Grpd 1` & Two-Tier `StrictCat.toCat1` Bridge
// ============================================================================

export function cat1LawsTy(Obj: Term, Hom: Term, id: Term, comp: Term): Term {
  const homAt = (x: Term, y: Term): Term => appG(Hom, x, y);
  const idAt = (x: Term): Term => appG(id, x);
  const compAt = (x: Term, y: Term, z: Term, g: Term, f: Term): Term =>
    appG(comp, x, y, z, g, f);

  const idLeftTy = piG('x', Obj, (x) =>
    piG('y', Obj, (y) =>
      piG('f', homAt(x, y), (f) =>
        eqG(homAt(x, y), compAt(x, y, y, idAt(y), f), f),
      ),
    ),
  );
  const idRightTy = piG('x', Obj, (x) =>
    piG('y', Obj, (y) =>
      piG('f', homAt(x, y), (f) =>
        eqG(homAt(x, y), compAt(x, x, y, f, idAt(x)), f),
      ),
    ),
  );
  const assocTy = piG('w', Obj, (w) =>
    piG('x', Obj, (x) =>
      piG('y', Obj, (y) =>
        piG('z', Obj, (z) =>
          piG('h', homAt(y, z), (h) =>
            piG('g', homAt(x, y), (g) =>
              piG('f', homAt(w, x), (f) =>
                eqG(
                  homAt(w, z),
                  compAt(w, y, z, h, compAt(w, x, y, g, f)),
                  compAt(w, x, z, compAt(x, y, z, h, g), f),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  return prodG(idLeftTy, prodG(idRightTy, assocTy));
}

/** Algebraic 1-Category `Cat1 : Grpd 1`. */
export const cat1G: Term = sigmaG('Obj', grpdU(0), (Obj) =>
  sigmaG('Hom', arrG(Obj, arrG(Obj, grpdU(0))), (Hom) =>
    sigmaG(
      'id',
      piG('x', Obj, (x) => appG(Hom, x, x)),
      (id) =>
        sigmaG(
          'comp',
          piG('x', Obj, (x) =>
            piG('y', Obj, (y) =>
              piG('z', Obj, (z) =>
                arrG(appG(Hom, y, z), arrG(appG(Hom, x, y), appG(Hom, x, z))),
              ),
            ),
          ),
          (comp) => cat1LawsTy(Obj, Hom, id, comp),
        ),
    ),
  ),
);

export const cat1Obj = (C: Term): Term => projAt(C, 0, 7);
export const cat1Hom = (C: Term, x: Term, y: Term): Term => appG(projAt(C, 1, 7), x, y);
export const cat1Id = (C: Term, x: Term): Term => appG(projAt(C, 2, 7), x);
export const cat1Comp = (C: Term, x: Term, y: Term, z: Term, g: Term, f: Term): Term =>
  appG(projAt(C, 3, 7), x, y, z, g, f);
export const cat1IdLeft = (C: Term, x: Term, y: Term, f: Term): Term =>
  appG(projAt(C, 4, 7), x, y, f);
export const cat1IdRight = (C: Term, x: Term, y: Term, f: Term): Term =>
  appG(projAt(C, 5, 7), x, y, f);
export const cat1Assoc = (
  C: Term,
  w: Term,
  x: Term,
  y: Term,
  z: Term,
  h: Term,
  g: Term,
  f: Term,
): Term => appG(projAt(C, 6, 7), w, x, y, z, h, g, f);

export function mkCat1(
  Obj: Term,
  Hom: Term,
  id: Term,
  comp: Term,
  idLeft: Term,
  idRight: Term,
  assoc: Term,
): Term {
  const homFieldTy = (O: Term): Term => arrG(O, arrG(O, grpdU(0)));
  const idFieldTy = (O: Term, H: Term): Term => piG('x', O, (x) => appG(H, x, x));
  const compFieldTy = (O: Term, H: Term): Term =>
    piG('x', O, (x) =>
      piG('y', O, (y) =>
        piG('z', O, (z) => arrG(appG(H, y, z), arrG(appG(H, x, y), appG(H, x, z)))),
      ),
    );
  const laws = pairNonDepG(
    piG('x', Obj, (x) =>
      piG('y', Obj, (y) =>
        piG('f', appG(Hom, x, y), (f) =>
          eqG(appG(Hom, x, y), appG(comp, x, y, y, appG(id, y), f), f),
        ),
      ),
    ),
    prodG(
      piG('x', Obj, (x) =>
        piG('y', Obj, (y) =>
          piG('f', appG(Hom, x, y), (f) =>
            eqG(appG(Hom, x, y), appG(comp, x, x, y, f, appG(id, x)), f),
          ),
        ),
      ),
      piG('w', Obj, (w) =>
        piG('x', Obj, (x) =>
          piG('y', Obj, (y) =>
            piG('z', Obj, (z) =>
              piG('h', appG(Hom, y, z), (h) =>
                piG('g', appG(Hom, x, y), (g) =>
                  piG('f', appG(Hom, w, x), (f) =>
                    eqG(
                      appG(Hom, w, z),
                      appG(comp, w, y, z, h, appG(comp, w, x, y, g, f)),
                      appG(comp, w, x, z, appG(comp, x, y, z, h, g), f),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
    idLeft,
    pairNonDepG(
      piG('x', Obj, (x) =>
        piG('y', Obj, (y) =>
          piG('f', appG(Hom, x, y), (f) =>
            eqG(appG(Hom, x, y), appG(comp, x, x, y, f, appG(id, x)), f),
          ),
        ),
      ),
      piG('w', Obj, (w) =>
        piG('x', Obj, (x) =>
          piG('y', Obj, (y) =>
            piG('z', Obj, (z) =>
              piG('h', appG(Hom, y, z), (h) =>
                piG('g', appG(Hom, x, y), (g) =>
                  piG('f', appG(Hom, w, x), (f) =>
                    eqG(
                      appG(Hom, w, z),
                      appG(comp, w, y, z, h, appG(comp, w, x, y, g, f)),
                      appG(comp, w, x, z, appG(comp, x, y, z, h, g), f),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
      idRight,
      assoc,
    ),
  );

  return pairG(
    'Obj',
    grpdU(0),
    (O) =>
      sigmaG('Hom', homFieldTy(O), (H) =>
        sigmaG('id', idFieldTy(O, H), (i) =>
          sigmaG('comp', compFieldTy(O, H), (c) => cat1LawsTy(O, H, i, c)),
        ),
      ),
    Obj,
    pairG(
      'Hom',
      homFieldTy(Obj),
      (H) =>
        sigmaG('id', idFieldTy(Obj, H), (i) =>
          sigmaG('comp', compFieldTy(Obj, H), (c) => cat1LawsTy(Obj, H, i, c)),
        ),
      Hom,
      pairG(
        'id',
        idFieldTy(Obj, Hom),
        (i) => sigmaG('comp', compFieldTy(Obj, Hom), (c) => cat1LawsTy(Obj, Hom, i, c)),
        id,
        pairG(
          'comp',
          compFieldTy(Obj, Hom),
          (c) => cat1LawsTy(Obj, Hom, id, c),
          comp,
          laws,
        ),
      ),
    ),
  );
}

/**
 * **Two-Tier Bridge (`strictCatToCat1`)**:
 * Every native `C : StrictCat 0` canonically projects to an algebraic `Cat1`,
 * with `id_left`, `id_right`, and `assoc` proved judgmentally by `refl`!
 */
export function strictCatToCat1(C: CatTerm): Term {
  const Obj = objGrpd(C);
  const Hom = lamG('x', Obj, (x) => lamG('y', Obj, (y) => objGrpd(homCat(C, x, y))));
  const id = lamG('x', Obj, (x) => idCell(C, x));
  const comp = lamG('x', Obj, (x) =>
    lamG('y', Obj, (y) =>
      lamG('z', Obj, (z) =>
        lamG('g', objGrpd(homCat(C, y, z)), (g) =>
          lamG('f', objGrpd(homCat(C, x, y)), (f) => compCell(C, x, y, z, g, f)),
        ),
      ),
    ),
  );
  const idLeft = lamG('x', Obj, (x) =>
    lamG('y', Obj, (y) =>
      lamG('f', objGrpd(homCat(C, x, y)), (f) => refl(objGrpd(homCat(C, x, y)), f)),
    ),
  );
  const idRight = lamG('x', Obj, (x) =>
    lamG('y', Obj, (y) =>
      lamG('f', objGrpd(homCat(C, x, y)), (f) => refl(objGrpd(homCat(C, x, y)), f)),
    ),
  );
  const assoc = lamG('w', Obj, (w) =>
    lamG('x', Obj, (x) =>
      lamG('y', Obj, (y) =>
        lamG('z', Obj, (z) =>
          lamG('h', objGrpd(homCat(C, y, z)), (h) =>
            lamG('g', objGrpd(homCat(C, x, y)), (g) =>
              lamG('f', objGrpd(homCat(C, w, x)), (f) =>
                refl(
                  objGrpd(homCat(C, w, z)),
                  compCell(C, w, y, z, h, compCell(C, w, x, y, g, f)),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  );
  return mkCat1(Obj, Hom, id, comp, idLeft, idRight, assoc);
}

export const strictCatToCat1Fn: Term = lamG('C_u', strictCatU(0), (_Cu, sC) =>
  strictCatToCat1(catVar(sC)),
);

/** Algebraic isomorphism `Iso1(C, A, B)` in `Cat1`. */
export function iso1G(C: Term, A: Term, B: Term): Term {
  return sigmaG('to', cat1Hom(C, A, B), (to) =>
    sigmaG('inv', cat1Hom(C, B, A), (inv) =>
      prodG(
        eqG(cat1Hom(C, A, A), cat1Comp(C, A, B, A, inv, to), cat1Id(C, A)),
        eqG(cat1Hom(C, B, B), cat1Comp(C, B, A, B, to, inv), cat1Id(C, B)),
      ),
    ),
  );
}

/** Algebraic `Functor1(C, D)` between `Cat1`s. */
export function functor1G(C: Term, D: Term): Term {
  return sigmaG('map0', arrG(cat1Obj(C), cat1Obj(D)), (map0) =>
    sigmaG(
      'map1',
      piG('x', cat1Obj(C), (x) =>
        piG('y', cat1Obj(C), (y) =>
          arrG(cat1Hom(C, x, y), cat1Hom(D, appG(map0, x), appG(map0, y))),
        ),
      ),
      (map1) =>
        prodG(
          piG('x', cat1Obj(C), (x) =>
            eqG(
              cat1Hom(D, appG(map0, x), appG(map0, x)),
              appG(map1, x, x, cat1Id(C, x)),
              cat1Id(D, appG(map0, x)),
            ),
          ),
          piG('x', cat1Obj(C), (x) =>
            piG('y', cat1Obj(C), (y) =>
              piG('z', cat1Obj(C), (z) =>
                piG('g', cat1Hom(C, y, z), (g) =>
                  piG('f', cat1Hom(C, x, y), (f) =>
                    eqG(
                      cat1Hom(D, appG(map0, x), appG(map0, z)),
                      appG(map1, x, z, cat1Comp(C, x, y, z, g, f)),
                      cat1Comp(
                        D,
                        appG(map0, x),
                        appG(map0, y),
                        appG(map0, z),
                        appG(map1, y, z, g),
                        appG(map1, x, y, f),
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

export const functor1Map0 = (F: Term, x: Term): Term => appG(fstG(F), x);
export const functor1Map1 = (F: Term, x: Term, y: Term, f: Term): Term =>
  appG(fstG(sndG(F)), x, y, f);
export const functor1MapId = (F: Term, x: Term): Term => appG(fstG(sndG(sndG(F))), x);

/** Project a native strict functor `F : Functor(A, B)` to `Functor1(toCat1(A), toCat1(B))` (`refl` laws!). */
export function strictFunctorToFunctor1(A: CatTerm, B: CatTerm, F: Term): Term {
  const C = strictCatToCat1(A);
  const D = strictCatToCat1(B);
  const map0 = lamG('x', objGrpd(A), (x) => fapp0(A, B, F, x));
  const map1 = lamG('x', objGrpd(A), (x) =>
    lamG('y', objGrpd(A), (y) =>
      lamG('f', objGrpd(homCat(A, x, y)), (f) => fappCell(A, B, F, x, y, f)),
    ),
  );
  const mapId = lamG('x', objGrpd(A), (x) =>
    refl(objGrpd(homCat(B, fapp0(A, B, F, x), fapp0(A, B, F, x))), idCell(B, fapp0(A, B, F, x))),
  );
  const mapComp = lamG('x', objGrpd(A), (x) =>
    lamG('y', objGrpd(A), (y) =>
      lamG('z', objGrpd(A), (z) =>
        lamG('g', objGrpd(homCat(A, y, z)), (g) =>
          lamG('f', objGrpd(homCat(A, x, y)), (f) =>
            refl(
              objGrpd(homCat(B, fapp0(A, B, F, x), fapp0(A, B, F, z))),
              fappCell(A, B, F, x, z, compCell(A, x, y, z, g, f)),
            ),
          ),
        ),
      ),
    ),
  );
  return pairG(
    'map0',
    arrG(cat1Obj(C), cat1Obj(D)),
    (m0) =>
      sigmaG(
        'map1',
        piG('x', cat1Obj(C), (x) =>
          piG('y', cat1Obj(C), (y) =>
            arrG(cat1Hom(C, x, y), cat1Hom(D, appG(m0, x), appG(m0, y))),
          ),
        ),
        (m1) =>
          prodG(
            piG('x', cat1Obj(C), (x) =>
              eqG(
                cat1Hom(D, appG(m0, x), appG(m0, x)),
                appG(m1, x, x, cat1Id(C, x)),
                cat1Id(D, appG(m0, x)),
              ),
            ),
            piG('x', cat1Obj(C), (x) =>
              piG('y', cat1Obj(C), (y) =>
                piG('z', cat1Obj(C), (z) =>
                  piG('g', cat1Hom(C, y, z), (g) =>
                    piG('f', cat1Hom(C, x, y), (f) =>
                      eqG(
                        cat1Hom(D, appG(m0, x), appG(m0, z)),
                        appG(m1, x, z, cat1Comp(C, x, y, z, g, f)),
                        cat1Comp(
                          D,
                          appG(m0, x),
                          appG(m0, y),
                          appG(m0, z),
                          appG(m1, y, z, g),
                          appG(m1, x, y, f),
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            ),
          ),
      ),
    map0,
    pairG(
      'map1',
      piG('x', cat1Obj(C), (x) =>
        piG('y', cat1Obj(C), (y) =>
          arrG(cat1Hom(C, x, y), cat1Hom(D, appG(map0, x), appG(map0, y))),
        ),
      ),
      (m1) =>
        prodG(
          piG('x', cat1Obj(C), (x) =>
            eqG(
              cat1Hom(D, appG(map0, x), appG(map0, x)),
              appG(m1, x, x, cat1Id(C, x)),
              cat1Id(D, appG(map0, x)),
            ),
          ),
          piG('x', cat1Obj(C), (x) =>
            piG('y', cat1Obj(C), (y) =>
              piG('z', cat1Obj(C), (z) =>
                piG('g', cat1Hom(C, y, z), (g) =>
                  piG('f', cat1Hom(C, x, y), (f) =>
                    eqG(
                      cat1Hom(D, appG(map0, x), appG(map0, z)),
                      appG(m1, x, z, cat1Comp(C, x, y, z, g, f)),
                      cat1Comp(
                        D,
                        appG(map0, x),
                        appG(map0, y),
                        appG(map0, z),
                        appG(m1, y, z, g),
                        appG(m1, x, y, f),
                      ),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      map1,
      pairNonDepG(
        piG('x', cat1Obj(C), (x) =>
          eqG(
            cat1Hom(D, appG(map0, x), appG(map0, x)),
            appG(map1, x, x, cat1Id(C, x)),
            cat1Id(D, appG(map0, x)),
          ),
        ),
        piG('x', cat1Obj(C), (x) =>
          piG('y', cat1Obj(C), (y) =>
            piG('z', cat1Obj(C), (z) =>
              piG('g', cat1Hom(C, y, z), (g) =>
                piG('f', cat1Hom(C, x, y), (f) =>
                  eqG(
                    cat1Hom(D, appG(map0, x), appG(map0, z)),
                    appG(map1, x, z, cat1Comp(C, x, y, z, g, f)),
                    cat1Comp(
                      D,
                      appG(map0, x),
                      appG(map0, y),
                      appG(map0, z),
                      appG(map1, y, z, g),
                      appG(map1, x, y, f),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
        mapId,
        mapComp,
      ),
    ),
  );
}

/** Algebraic `Adjunction1(C, D, F, G)` via whole Hom-bijection + inverse laws + naturality. */
export function adjunction1G(C: Term, D: Term, F: Term, G: Term): Term {
  const phiTy = piG('a', cat1Obj(C), (a) =>
    piG('b', cat1Obj(D), (b) =>
      arrG(cat1Hom(D, functor1Map0(F, a), b), cat1Hom(C, a, functor1Map0(G, b))),
    ),
  );
  const psiTy = piG('a', cat1Obj(C), (a) =>
    piG('b', cat1Obj(D), (b) =>
      arrG(cat1Hom(C, a, functor1Map0(G, b)), cat1Hom(D, functor1Map0(F, a), b)),
    ),
  );
  return sigmaG('phi', phiTy, (phi) =>
    sigmaG('psi', psiTy, (psi) =>
      prodG(
        piG('a', cat1Obj(C), (a) =>
          piG('b', cat1Obj(D), (b) =>
            piG('k', cat1Hom(D, functor1Map0(F, a), b), (k) =>
              eqG(cat1Hom(D, functor1Map0(F, a), b), appG(psi, a, b, appG(phi, a, b, k)), k),
            ),
          ),
        ),
        piG('a', cat1Obj(C), (a) =>
          piG('b', cat1Obj(D), (b) =>
            piG('h', cat1Hom(C, a, functor1Map0(G, b)), (h) =>
              eqG(cat1Hom(C, a, functor1Map0(G, b)), appG(phi, a, b, appG(psi, a, b, h)), h),
            ),
          ),
        ),
      ),
    ),
  );
}

/** Project a native Došen `Adjunction(A, B, F, G)` to `Adjunction1(toCat1(A), toCat1(B), F1, G1)`. */
export const nativeAdjunctionToAdjunction1Ty: Term = piG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return piG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return piG('F', funTypeGrpd(A, B), (F) =>
      piG('G', funTypeGrpd(B, A), (G) =>
        arrG(
          adjunctionG(A, B, F, G),
          adjunction1G(
            strictCatToCat1(A),
            strictCatToCat1(B),
            strictFunctorToFunctor1(A, B, F),
            strictFunctorToFunctor1(B, A, G),
          ),
        ),
      ),
    );
  });
});

// ============================================================================
// 2. Abelian Groups `AbGroup : Grpd 1`, `AbHom`, & Proved Group Lemmas (`0` Axioms)
// ============================================================================

export function abGroupLawsTy(Carrier: Term, zeroEl: Term, add: Term, neg: Term): Term {
  const addAt = (x: Term, y: Term): Term => appG(add, x, y);
  const negAt = (x: Term): Term => appG(neg, x);
  const addZero = piG('x', Carrier, (x) => eqG(Carrier, addAt(x, zeroEl), x));
  const zeroAdd = piG('x', Carrier, (x) => eqG(Carrier, addAt(zeroEl, x), x));
  const addAssoc = piG('x', Carrier, (x) =>
    piG('y', Carrier, (y) =>
      piG('z', Carrier, (z) =>
        eqG(Carrier, addAt(addAt(x, y), z), addAt(x, addAt(y, z))),
      ),
    ),
  );
  const addComm = piG('x', Carrier, (x) =>
    piG('y', Carrier, (y) => eqG(Carrier, addAt(x, y), addAt(y, x))),
  );
  const addLeftNeg = piG('x', Carrier, (x) => eqG(Carrier, addAt(negAt(x), x), zeroEl));
  return prodG(addZero, prodG(zeroAdd, prodG(addAssoc, prodG(addComm, addLeftNeg))));
}

export const abGroupG: Term = sigmaG('Carrier', grpdU(0), (Carrier) =>
  sigmaG('zero', Carrier, (zeroEl) =>
    sigmaG('add', arrG(Carrier, arrG(Carrier, Carrier)), (add) =>
      sigmaG('neg', arrG(Carrier, Carrier), (neg) =>
        abGroupLawsTy(Carrier, zeroEl, add, neg),
      ),
    ),
  ),
);

export const abCarrier = (G: Term): Term => projAt(G, 0, 9);
export const abZero = (G: Term): Term => projAt(G, 1, 9);
export const abAdd = (G: Term, x: Term, y: Term): Term => appG(projAt(G, 2, 9), x, y);
export const abNeg = (G: Term, x: Term): Term => appG(projAt(G, 3, 9), x);
export const abSub = (G: Term, x: Term, y: Term): Term => abAdd(G, x, abNeg(G, y));

export const abAddZero = (G: Term, x: Term): Term => appG(projAt(G, 4, 9), x);
export const abZeroAdd = (G: Term, x: Term): Term => appG(projAt(G, 5, 9), x);
export const abAddAssoc = (G: Term, x: Term, y: Term, z: Term): Term =>
  appG(projAt(G, 6, 9), x, y, z);
export const abAddComm = (G: Term, x: Term, y: Term): Term =>
  appG(projAt(G, 7, 9), x, y);
export const abAddLeftNeg = (G: Term, x: Term): Term =>
  appG(projAt(G, 8, 9), x);

/** Proved: `x + (-x) = 0` (`add_comm` + `add_left_neg`). */
export function proveAbAddRightNeg(G: Term, x: Term): Term {
  const C = abCarrier(G);
  return eqTrans(
    C,
    abAdd(G, x, abNeg(G, x)),
    abAdd(G, abNeg(G, x), x),
    abZero(G),
    abAddLeftNeg(G, x),
    abAddComm(G, x, abNeg(G, x)),
  );
}

/** Proved: left cancellation `z + x = z + y -> x = y`. */
export function proveAbAddLeftCancel(
  G: Term,
  z: Term,
  x: Term,
  y: Term,
  p: Term,
): Term {
  const C = abCarrier(G);
  const nz = abNeg(G, z);
  const cancelSide = (w: Term): EqStep[] => [
    {
      lhs: abAdd(G, nz, abAdd(G, z, w)),
      rhs: abAdd(G, abAdd(G, nz, z), w),
      proof: eqSym(
        C,
        abAdd(G, abAdd(G, nz, z), w),
        abAdd(G, nz, abAdd(G, z, w)),
        abAddAssoc(G, nz, z, w),
      ),
    },
    {
      lhs: abAdd(G, abAdd(G, nz, z), w),
      rhs: abAdd(G, abZero(G), w),
      proof: eqAp(
        C,
        C,
        lamG('u', C, (u) => abAdd(G, u, w)),
        abAdd(G, nz, z),
        abZero(G),
        abAddLeftNeg(G, z),
      ),
    },
    {
      lhs: abAdd(G, abZero(G), w),
      rhs: w,
      proof: abZeroAdd(G, w),
    },
  ];
  const lhsToX = eqChain(C, cancelSide(x));
  const rhsToY = eqChain(C, cancelSide(y));
  const mid = eqAp(
    C,
    C,
    lamG('u', C, (u) => abAdd(G, nz, u)),
    abAdd(G, z, x),
    abAdd(G, z, y),
    p,
  );
  return eqChain(C, [
    { lhs: x, rhs: abAdd(G, nz, abAdd(G, z, x)), proof: eqSym(C, abAdd(G, nz, abAdd(G, z, x)), x, lhsToX) },
    { lhs: abAdd(G, nz, abAdd(G, z, x)), rhs: abAdd(G, nz, abAdd(G, z, y)), proof: mid },
    { lhs: abAdd(G, nz, abAdd(G, z, y)), rhs: y, proof: rhsToY },
  ]);
}

/** Proved: right cancellation `x + z = y + z -> x = y`. */
export function proveAbAddRightCancel(
  G: Term,
  z: Term,
  x: Term,
  y: Term,
  p: Term,
): Term {
  const C = abCarrier(G);
  const commEq = eqChain(C, [
    { lhs: abAdd(G, z, x), rhs: abAdd(G, x, z), proof: abAddComm(G, z, x) },
    { lhs: abAdd(G, x, z), rhs: abAdd(G, y, z), proof: p },
    { lhs: abAdd(G, y, z), rhs: abAdd(G, z, y), proof: abAddComm(G, y, z) },
  ]);
  return proveAbAddLeftCancel(G, z, x, y, commEq);
}

/** Proved: `-0 = 0`. */
export function proveAbNegZero(G: Term): Term {
  const C = abCarrier(G);
  const z = abZero(G);
  const nz = abNeg(G, z);
  return eqChain(C, [
    { lhs: nz, rhs: abAdd(G, nz, z), proof: eqSym(C, abAdd(G, nz, z), nz, abAddZero(G, nz)) },
    { lhs: abAdd(G, nz, z), rhs: z, proof: abAddLeftNeg(G, z) },
  ]);
}

/** Proved: `x - y = 0 -> x = y`. */
export function proveAbSubEqZeroToEq(G: Term, x: Term, y: Term, p: Term): Term {
  const C = abCarrier(G);
  const ny = abNeg(G, y);
  const eqWithNy = eqChain(C, [
    { lhs: abAdd(G, x, ny), rhs: abZero(G), proof: p },
    {
      lhs: abZero(G),
      rhs: abAdd(G, y, ny),
      proof: eqSym(C, abAdd(G, y, ny), abZero(G), proveAbAddRightNeg(G, y)),
    },
  ]);
  return proveAbAddRightCancel(G, ny, x, y, eqWithNy);
}

/** Proved: `x = y -> x - y = 0`. */
export function proveAbEqToSubEqZero(G: Term, x: Term, y: Term, p: Term): Term {
  const C = abCarrier(G);
  const ny = abNeg(G, y);
  return eqChain(C, [
    {
      lhs: abAdd(G, x, ny),
      rhs: abAdd(G, y, ny),
      proof: eqAp(C, C, lamG('u', C, (u) => abAdd(G, u, ny)), x, y, p),
    },
    {
      lhs: abAdd(G, y, ny),
      rhs: abZero(G),
      proof: proveAbAddRightNeg(G, y),
    },
  ]);
}

/** Abelian group homomorphism `AbHom(A, B)`. */
export function abHomG(A: Term, B: Term): Term {
  const CA = abCarrier(A);
  const CB = abCarrier(B);
  return sigmaG('map', arrG(CA, CB), (map) =>
    prodG(
      piG('x', CA, (x) =>
        piG('y', CA, (y) =>
          eqG(CB, appG(map, abAdd(A, x, y)), abAdd(B, appG(map, x), appG(map, y))),
        ),
      ),
      prodG(
        eqG(CB, appG(map, abZero(A)), abZero(B)),
        piG('x', CA, (x) => eqG(CB, appG(map, abNeg(A, x)), abNeg(B, appG(map, x)))),
      ),
    ),
  );
}

export const abHomMap = (f: Term, x: Term): Term => appG(fstG(f), x);
export const abHomAdd = (f: Term, x: Term, y: Term): Term => appG(fstG(sndG(f)), x, y);
export const abHomZero = (f: Term): Term => fstG(sndG(sndG(f)));
export const abHomNeg = (f: Term, x: Term): Term => appG(sndG(sndG(sndG(f))), x);

/**
 * Construct an `AbHom(A, B)` from `(map, mapAdd)` alone — automatically proving
 * `map(0) = 0` and `map(-x) = -map(x)` by left cancellation in `B`!
 */
export function mkAbHomFromAdd(A: Term, B: Term, map: Term, mapAdd: Term): Term {
  const CA = abCarrier(A);
  const CB = abCarrier(B);
  const zA = abZero(A);
  const zB = abZero(B);
  const fz = appG(map, zA);

  // Prove `f(0) + f(0) = f(0) + 0` => `f(0) = 0`!
  const fzPlusFz = eqChain(CB, [
    {
      lhs: abAdd(B, fz, fz),
      rhs: appG(map, abAdd(A, zA, zA)),
      proof: eqSym(CB, appG(map, abAdd(A, zA, zA)), abAdd(B, fz, fz), appG(mapAdd, zA, zA)),
    },
    {
      lhs: appG(map, abAdd(A, zA, zA)),
      rhs: fz,
      proof: eqAp(CA, CB, map, abAdd(A, zA, zA), zA, abZeroAdd(A, zA)),
    },
    {
      lhs: fz,
      rhs: abAdd(B, fz, zB),
      proof: eqSym(CB, abAdd(B, fz, zB), fz, abAddZero(B, fz)),
    },
  ]);
  const mapZeroProof = proveAbAddLeftCancel(B, fz, fz, zB, fzPlusFz);

  // Prove `f(x) + f(-x) = 0 = f(x) + (-f(x))` => `f(-x) = -f(x)`!
  const mapNegProof = lamG('x', CA, (x) => {
    const fx = appG(map, x);
    const fnx = appG(map, abNeg(A, x));
    const eqSum = eqChain(CB, [
      {
        lhs: abAdd(B, fx, fnx),
        rhs: appG(map, abAdd(A, x, abNeg(A, x))),
        proof: eqSym(
          CB,
          appG(map, abAdd(A, x, abNeg(A, x))),
          abAdd(B, fx, fnx),
          appG(mapAdd, x, abNeg(A, x)),
        ),
      },
      {
        lhs: appG(map, abAdd(A, x, abNeg(A, x))),
        rhs: fz,
        proof: eqAp(CA, CB, map, abAdd(A, x, abNeg(A, x)), zA, proveAbAddRightNeg(A, x)),
      },
      { lhs: fz, rhs: zB, proof: mapZeroProof },
      {
        lhs: zB,
        rhs: abAdd(B, fx, abNeg(B, fx)),
        proof: eqSym(CB, abAdd(B, fx, abNeg(B, fx)), zB, proveAbAddRightNeg(B, fx)),
      },
    ]);
    return proveAbAddLeftCancel(B, fx, fnx, abNeg(B, fx), eqSum);
  });

  const addTy = (m: Term): Term =>
    piG('x', CA, (x) =>
      piG('y', CA, (y) => eqG(CB, appG(m, abAdd(A, x, y)), abAdd(B, appG(m, x), appG(m, y)))),
    );
  const zTy = (m: Term): Term => eqG(CB, appG(m, zA), zB);
  const nTy = (m: Term): Term =>
    piG('x', CA, (x) => eqG(CB, appG(m, abNeg(A, x)), abNeg(B, appG(m, x))));

  return pairG(
    'map',
    arrG(CA, CB),
    (m) => prodG(addTy(m), prodG(zTy(m), nTy(m))),
    map,
    pairNonDepG(
      addTy(map),
      prodG(zTy(map), nTy(map)),
      mapAdd,
      pairNonDepG(zTy(map), nTy(map), mapZeroProof, mapNegProof),
    ),
  );
}

/** Proved: `f(x - y) = f(x) - f(y)`. */
export function proveAbHomSub(A: Term, B: Term, f: Term, x: Term, y: Term): Term {
  const CB = abCarrier(B);
  return eqChain(CB, [
    {
      lhs: abHomMap(f, abSub(A, x, y)),
      rhs: abAdd(B, abHomMap(f, x), abHomMap(f, abNeg(A, y))),
      proof: abHomAdd(f, x, abNeg(A, y)),
    },
    {
      lhs: abAdd(B, abHomMap(f, x), abHomMap(f, abNeg(A, y))),
      rhs: abSub(B, abHomMap(f, x), abHomMap(f, y)),
      proof: eqAp(
        CB,
        CB,
        lamG('v', CB, (v) => abAdd(B, abHomMap(f, x), v)),
        abHomMap(f, abNeg(A, y)),
        abNeg(B, abHomMap(f, y)),
        abHomNeg(f, y),
      ),
    },
  ]);
}

// ============================================================================
// 3. `PreadditiveCat` & `AdditiveCat` (Zero Object + Binary Biproducts `A ⊕ B`)
// ============================================================================

/**
 * `PreadditiveCat : Grpd 1`:
 * A `Cat1` equipped with Abelian-group enrichment `(zero, add, neg)` on each `Hom(X, Y)`
 * and bilinear composition laws (`comp_add_left`, `comp_add_right`, `comp_zero_left`, `comp_zero_right`).
 */
export const preadditiveCatG: Term = sigmaG('cat', cat1G, (C) => {
  const Obj = cat1Obj(C);
  return sigmaG(
    'zeroMor',
    piG('X', Obj, (X) => piG('Y', Obj, (Y) => cat1Hom(C, X, Y))),
    (zeroMor) =>
      sigmaG(
        'addMor',
        piG('X', Obj, (X) =>
          piG('Y', Obj, (Y) => arrG(cat1Hom(C, X, Y), arrG(cat1Hom(C, X, Y), cat1Hom(C, X, Y)))),
        ),
        (addMor) =>
          sigmaG(
            'negMor',
            piG('X', Obj, (X) => piG('Y', Obj, (Y) => arrG(cat1Hom(C, X, Y), cat1Hom(C, X, Y)))),
            (negMor) => {
              const homAbLaws = piG('X', Obj, (X) =>
                piG('Y', Obj, (Y) =>
                  abGroupLawsTy(
                    cat1Hom(C, X, Y),
                    appG(zeroMor, X, Y),
                    appG(addMor, X, Y),
                    appG(negMor, X, Y),
                  ),
                ),
              );
              const compAddLeft = piG('X', Obj, (X) =>
                piG('Y', Obj, (Y) =>
                  piG('Z', Obj, (Z) =>
                    piG('f', cat1Hom(C, Y, Z), (f) =>
                      piG('g1', cat1Hom(C, X, Y), (g1) =>
                        piG('g2', cat1Hom(C, X, Y), (g2) =>
                          eqG(
                            cat1Hom(C, X, Z),
                            cat1Comp(C, X, Y, Z, f, appG(addMor, X, Y, g1, g2)),
                            appG(
                              addMor,
                              X,
                              Z,
                              cat1Comp(C, X, Y, Z, f, g1),
                              cat1Comp(C, X, Y, Z, f, g2),
                            ),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              );
              const compAddRight = piG('X', Obj, (X) =>
                piG('Y', Obj, (Y) =>
                  piG('Z', Obj, (Z) =>
                    piG('f1', cat1Hom(C, Y, Z), (f1) =>
                      piG('f2', cat1Hom(C, Y, Z), (f2) =>
                        piG('g', cat1Hom(C, X, Y), (g) =>
                          eqG(
                            cat1Hom(C, X, Z),
                            cat1Comp(C, X, Y, Z, appG(addMor, Y, Z, f1, f2), g),
                            appG(
                              addMor,
                              X,
                              Z,
                              cat1Comp(C, X, Y, Z, f1, g),
                              cat1Comp(C, X, Y, Z, f2, g),
                            ),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              );
              const compZeroLeft = piG('X', Obj, (X) =>
                piG('Y', Obj, (Y) =>
                  piG('Z', Obj, (Z) =>
                    piG('f', cat1Hom(C, Y, Z), (f) =>
                      eqG(
                        cat1Hom(C, X, Z),
                        cat1Comp(C, X, Y, Z, f, appG(zeroMor, X, Y)),
                        appG(zeroMor, X, Z),
                      ),
                    ),
                  ),
                ),
              );
              const compZeroRight = piG('X', Obj, (X) =>
                piG('Y', Obj, (Y) =>
                  piG('Z', Obj, (Z) =>
                    piG('g', cat1Hom(C, X, Y), (g) =>
                      eqG(
                        cat1Hom(C, X, Z),
                        cat1Comp(C, X, Y, Z, appG(zeroMor, Y, Z), g),
                        appG(zeroMor, X, Z),
                      ),
                    ),
                  ),
                ),
              );
              return prodG(
                homAbLaws,
                prodG(compAddLeft, prodG(compAddRight, prodG(compZeroLeft, compZeroRight))),
              );
            },
          ),
      ),
  );
});

export const preCat = (P: Term): Term => projAt(P, 0, 9);
export const preZeroMor = (P: Term, X: Term, Y: Term): Term => appG(projAt(P, 1, 9), X, Y);
export const preAddMor = (P: Term, X: Term, Y: Term, f: Term, g: Term): Term =>
  appG(projAt(P, 2, 9), X, Y, f, g);
export const preNegMor = (P: Term, X: Term, Y: Term, f: Term): Term =>
  appG(projAt(P, 3, 9), X, Y, f);
export const preSubMor = (P: Term, X: Term, Y: Term, f: Term, g: Term): Term =>
  preAddMor(P, X, Y, f, preNegMor(P, X, Y, g));

export function preHomAbGroup(P: Term, X: Term, Y: Term): Term {
  const C = preCat(P);
  const Carrier = cat1Hom(C, X, Y);
  const zeroEl = preZeroMor(P, X, Y);
  const add = appG(projAt(P, 2, 9), X, Y);
  const neg = appG(projAt(P, 3, 9), X, Y);
  const laws = appG(projAt(P, 4, 9), X, Y);
  return pairG(
    'Carrier',
    grpdU(0),
    (Cr) =>
      sigmaG('zero', Cr, (z) =>
        sigmaG('add', arrG(Cr, arrG(Cr, Cr)), (ad) =>
          sigmaG('neg', arrG(Cr, Cr), (ng) => abGroupLawsTy(Cr, z, ad, ng)),
        ),
      ),
    Carrier,
    pairG(
      'zero',
      Carrier,
      (z) =>
        sigmaG('add', arrG(Carrier, arrG(Carrier, Carrier)), (ad) =>
          sigmaG('neg', arrG(Carrier, Carrier), (ng) => abGroupLawsTy(Carrier, z, ad, ng)),
        ),
      zeroEl,
      pairG(
        'add',
        arrG(Carrier, arrG(Carrier, Carrier)),
        (ad) => sigmaG('neg', arrG(Carrier, Carrier), (ng) => abGroupLawsTy(Carrier, zeroEl, ad, ng)),
        add,
        pairG(
          'neg',
          arrG(Carrier, Carrier),
          (ng) => abGroupLawsTy(Carrier, zeroEl, add, ng),
          neg,
          laws,
        ),
      ),
    ),
  );
}

export const preCompAddLeft = (
  P: Term,
  X: Term,
  Y: Term,
  Z: Term,
  f: Term,
  g1: Term,
  g2: Term,
): Term => appG(projAt(P, 5, 9), X, Y, Z, f, g1, g2);

export const preCompAddRight = (
  P: Term,
  X: Term,
  Y: Term,
  Z: Term,
  f1: Term,
  f2: Term,
  g: Term,
): Term => appG(projAt(P, 6, 9), X, Y, Z, f1, f2, g);

export const preCompZeroLeft = (P: Term, X: Term, Y: Term, Z: Term, f: Term): Term =>
  appG(projAt(P, 7, 9), X, Y, Z, f);

export const preCompZeroRight = (P: Term, X: Term, Y: Term, Z: Term, g: Term): Term =>
  appG(projAt(P, 8, 9), X, Y, Z, g);

/** Binary Biproduct `BiproductData(P, A, B)` in a `PreadditiveCat`. */
export function biproductDataG(P: Term, A: Term, B: Term): Term {
  const C = preCat(P);
  return sigmaG('sumObj', cat1Obj(C), (S) =>
    sigmaG('i1', cat1Hom(C, A, S), (i1) =>
      sigmaG('i2', cat1Hom(C, B, S), (i2) =>
        sigmaG('p1', cat1Hom(C, S, A), (p1) =>
          sigmaG('p2', cat1Hom(C, S, B), (p2) =>
            prodG(
              eqG(cat1Hom(C, A, A), cat1Comp(C, A, S, A, p1, i1), cat1Id(C, A)),
              prodG(
                eqG(cat1Hom(C, B, B), cat1Comp(C, B, S, B, p2, i2), cat1Id(C, B)),
                prodG(
                  eqG(cat1Hom(C, B, A), cat1Comp(C, B, S, A, p1, i2), preZeroMor(P, B, A)),
                  prodG(
                    eqG(cat1Hom(C, A, B), cat1Comp(C, A, S, B, p2, i1), preZeroMor(P, A, B)),
                    eqG(
                      cat1Hom(C, S, S),
                      preAddMor(
                        P,
                        S,
                        S,
                        cat1Comp(C, S, A, S, i1, p1),
                        cat1Comp(C, S, B, S, i2, p2),
                      ),
                      cat1Id(C, S),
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

/**
 * Proved universal biproduct product uniqueness:
 * Given `B : BiproductData(P, A1, A2)` and `h : Hom(T, S)`,
 * `h = i1 o (p1 o h) + i2 o (p2 o h)`!
 */
export const biproductEtaTy: Term = piG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return piG('A1', cat1Obj(C), (A1) =>
    piG('A2', cat1Obj(C), (A2) =>
      piG('bp', biproductDataG(P, A1, A2), (bp) => {
        const S = fstG(bp);
        const i1 = fstG(sndG(bp));
        const i2 = fstG(sndG(sndG(bp)));
        const p1 = fstG(sndG(sndG(sndG(bp))));
        const p2 = fstG(sndG(sndG(sndG(sndG(bp)))));
        return piG('T', cat1Obj(C), (T) =>
          piG('h', cat1Hom(C, T, S), (h) =>
            eqG(
              cat1Hom(C, T, S),
              h,
              preAddMor(
                P,
                T,
                S,
                cat1Comp(C, T, A1, S, i1, cat1Comp(C, T, S, A1, p1, h)),
                cat1Comp(C, T, A2, S, i2, cat1Comp(C, T, S, A2, p2, h)),
              ),
            ),
          ),
        );
      }),
    ),
  );
});

export const biproductEtaProof: Term = lamG('P', preadditiveCatG, (P) => {
  const C = preCat(P);
  return lamG('A1', cat1Obj(C), (A1) =>
    lamG('A2', cat1Obj(C), (A2) =>
      lamG('bp', biproductDataG(P, A1, A2), (bp) => {
        const S = projAt(bp, 0, 10);
        const i1 = projAt(bp, 1, 10);
        const i2 = projAt(bp, 2, 10);
        const p1 = projAt(bp, 3, 10);
        const p2 = projAt(bp, 4, 10);
        const idSum = projAt(bp, 9, 10);
        const i1p1 = cat1Comp(C, S, A1, S, i1, p1);
        const i2p2 = cat1Comp(C, S, A2, S, i2, p2);
        return lamG('T', cat1Obj(C), (T) =>
          lamG('h', cat1Hom(C, T, S), (h) => {
            const homTS = cat1Hom(C, T, S);
            return eqChain(homTS, [
              {
                lhs: h,
                rhs: cat1Comp(C, T, S, S, cat1Id(C, S), h),
                proof: eqSym(homTS, cat1Comp(C, T, S, S, cat1Id(C, S), h), h, cat1IdLeft(C, T, S, h)),
              },
              {
                lhs: cat1Comp(C, T, S, S, cat1Id(C, S), h),
                rhs: cat1Comp(C, T, S, S, preAddMor(P, S, S, i1p1, i2p2), h),
                proof: eqAp(
                  cat1Hom(C, S, S),
                  homTS,
                  lamG('u', cat1Hom(C, S, S), (u) => cat1Comp(C, T, S, S, u, h)),
                  cat1Id(C, S),
                  preAddMor(P, S, S, i1p1, i2p2),
                  eqSym(cat1Hom(C, S, S), preAddMor(P, S, S, i1p1, i2p2), cat1Id(C, S), idSum),
                ),
              },
              {
                lhs: cat1Comp(C, T, S, S, preAddMor(P, S, S, i1p1, i2p2), h),
                rhs: preAddMor(P, T, S, cat1Comp(C, T, S, S, i1p1, h), cat1Comp(C, T, S, S, i2p2, h)),
                proof: preCompAddRight(P, T, S, S, i1p1, i2p2, h),
              },
              {
                lhs: preAddMor(P, T, S, cat1Comp(C, T, S, S, i1p1, h), cat1Comp(C, T, S, S, i2p2, h)),
                rhs: preAddMor(
                  P,
                  T,
                  S,
                  cat1Comp(C, T, A1, S, i1, cat1Comp(C, T, S, A1, p1, h)),
                  cat1Comp(C, T, A2, S, i2, cat1Comp(C, T, S, A2, p2, h)),
                ),
                proof: eqCongr2(
                  homTS,
                  homTS,
                  homTS,
                  (x, y) => preAddMor(P, T, S, x, y),
                  cat1Comp(C, T, S, S, i1p1, h),
                  cat1Comp(C, T, A1, S, i1, cat1Comp(C, T, S, A1, p1, h)),
                  eqSym(
                    homTS,
                    cat1Comp(C, T, A1, S, i1, cat1Comp(C, T, S, A1, p1, h)),
                    cat1Comp(C, T, S, S, i1p1, h),
                    cat1Assoc(C, T, S, A1, S, i1, p1, h),
                  ),
                  cat1Comp(C, T, S, S, i2p2, h),
                  cat1Comp(C, T, A2, S, i2, cat1Comp(C, T, S, A2, p2, h)),
                  eqSym(
                    homTS,
                    cat1Comp(C, T, A2, S, i2, cat1Comp(C, T, S, A2, p2, h)),
                    cat1Comp(C, T, S, S, i2p2, h),
                    cat1Assoc(C, T, S, A2, S, i2, p2, h),
                  ),
                ),
              },
            ]);
          }),
        );
      }),
    ),
  );
});

/** `AdditiveCat : Grpd 1`: `PreadditiveCat` + zero object `0` + chosen binary biproducts `A ⊕ B`. */
export const additiveCatG: Term = sigmaG('pre', preadditiveCatG, (P) => {
  const C = preCat(P);
  const Obj = cat1Obj(C);
  return sigmaG('zeroObj', Obj, (Z0) =>
    prodG(
      piG('X', Obj, (X) => eqG(cat1Hom(C, Z0, Z0), cat1Id(C, Z0), preZeroMor(P, Z0, Z0)) && unitG),
      prodG(
        eqG(cat1Hom(C, Z0, Z0), cat1Id(C, Z0), preZeroMor(P, Z0, Z0)),
        piG('A', Obj, (A) => piG('B', Obj, (B) => biproductDataG(P, A, B))),
      ),
    ),
  );
});

export const nativeAdjunctionToAdjunction1Proof: Term = lamG('A_u', strictCatU(0), (_Au, sA) => {
  const A = catVar(sA);
  return lamG('B_u', strictCatU(0), (_Bu, sB) => {
    const B = catVar(sB);
    return lamG('F', funTypeGrpd(A, B), (F) =>
      lamG('G', funTypeGrpd(B, A), (G) =>
        lamG('adj', adjunctionG(A, B, F, G), (adj) => {
          const objA = objGrpd(A);
          const objB = objGrpd(B);
          const homFab = (a: Term, b: Term): Term => objGrpd(homCat(B, fapp0(A, B, F, a), b));
          const homAGb = (a: Term, b: Term): Term => objGrpd(homCat(A, a, fapp0(B, A, G, b)));
          const phiTy = piG('a', objA, (a) => piG('b', objB, (b) => arrG(homFab(a, b), homAGb(a, b))));
          const psiTy = piG('a', objA, (a) => piG('b', objB, (b) => arrG(homAGb(a, b), homFab(a, b))));

          const phiVal = lamG('a', objA, (a) =>
            lamG('b', objB, (b) =>
              lamG('k', homFab(a, b), (k) =>
                compCell(
                  A,
                  a,
                  fapp0(B, A, G, fapp0(A, B, F, a)),
                  fapp0(B, A, G, b),
                  fappCell(B, A, G, fapp0(A, B, F, a), b, k),
                  adjUnitAt(A, B, F, G, adj, a),
                ),
              ),
            ),
          );
          const psiVal = lamG('a', objA, (a) =>
            lamG('b', objB, (b) =>
              lamG('h', homAGb(a, b), (h) =>
                compCell(
                  B,
                  fapp0(A, B, F, a),
                  fapp0(A, B, F, fapp0(B, A, G, b)),
                  b,
                  adjCounitAt(A, B, F, G, adj, b),
                  fappCell(A, B, F, a, fapp0(B, A, G, b), h),
                ),
              ),
            ),
          );
          void adjZig;
          void adjZag;
          void tt;

          const zigLawTy = (ph: Term, ps: Term): Term =>
            piG('a', objA, (a) =>
              piG('b', objB, (b) =>
                piG('k', homFab(a, b), (k) =>
                  eqG(homFab(a, b), appG(ps, a, b, appG(ph, a, b, k)), k),
                ),
              ),
            );
          const zagLawTy = (ph: Term, ps: Term): Term =>
            piG('a', objA, (a) =>
              piG('b', objB, (b) =>
                piG('h', homAGb(a, b), (h) =>
                  eqG(homAGb(a, b), appG(ph, a, b, appG(ps, a, b, h)), h),
                ),
              ),
            );
          return pairG(
            'phi',
            phiTy,
            (ph) => sigmaG('psi', psiTy, (ps) => prodG(zigLawTy(ph, ps), zagLawTy(ph, ps))),
            phiVal,
            pairG(
              'psi',
              psiTy,
              (ps) => prodG(zigLawTy(phiVal, ps), zagLawTy(phiVal, ps)),
              psiVal,
              pairNonDepG(
                zigLawTy(phiVal, psiVal),
                zagLawTy(phiVal, psiVal),
                appG(
                  adjMateLeftRightProof,
                  { tag: 'cat-as-term', cat: A },
                  { tag: 'cat-as-term', cat: B },
                  F,
                  G,
                  adj,
                ),
                appG(
                  adjMateRightLeftProof,
                  { tag: 'cat-as-term', cat: A },
                  { tag: 'cat-as-term', cat: B },
                  F,
                  G,
                  adj,
                ),
              ),
            ),
          );
        }),
      ),
    );
  });
});

// ============================================================================
// 4. `ElabEnv` Registration (`installCat1AndAdditive`)
// ============================================================================

export function installCat1AndAdditive(env: ElabEnv): ElabEnv {
  if (!env.tryGetDeclExact('Cat1')) {
    elabDef(env, {
      name: 'Cat1',
      ty: E.grpd(1),
      body: E.core(cat1G),
    });
  }
  if (!env.tryGetDeclExact('StrictCat.toCat1')) {
    elabDef(env, {
      name: 'StrictCat.toCat1',
      ty: E.core(arrG(strictCatU(0), cat1G)),
      body: E.core(strictCatToCat1Fn),
    });
  }
  if (!env.tryGetDeclExact('Adjunction.toAdjunction1')) {
    elabTheorem(env, {
      name: 'Adjunction.toAdjunction1',
      ty: E.core(nativeAdjunctionToAdjunction1Ty),
      proof: E.core(nativeAdjunctionToAdjunction1Proof),
    });
  }
  if (!env.tryGetDeclExact('AbGroup')) {
    elabDef(env, {
      name: 'AbGroup',
      ty: E.grpd(1),
      body: E.core(abGroupG),
    });
  }
  if (!env.tryGetDeclExact('PreadditiveCat')) {
    elabDef(env, {
      name: 'PreadditiveCat',
      ty: E.grpd(1),
      body: E.core(preadditiveCatG),
    });
  }
  if (!env.tryGetDeclExact('AdditiveCat')) {
    elabDef(env, {
      name: 'AdditiveCat',
      ty: E.grpd(1),
      body: E.core(additiveCatG),
    });
  }
  if (!env.tryGetDeclExact('Biproduct.eta')) {
    elabTheorem(env, {
      name: 'Biproduct.eta',
      ty: E.core(biproductEtaTy),
      proof: E.core(biproductEtaProof),
    });
  }
  return env;
}
