/**
 * Phase L6: Two-Act Functorial Bridge (`endash/src/stdlib/list_functorial_bridge.ts`).
 *
 * Connects Act I's Lean-style `Init.Data.List` (`Grpd(0)`) directly to Act II's
 * directed/functorial ω-category layer (`StrictCat(0)`), with ZERO new kernel
 * `CatTerm` or `Term` constructors:
 *
 *   1. Bridge 1 (`WalkingEnd` <-> `Nat` <-> `List Unit`):
 *      - `List.unitEquivNat : TypeEquiv (List Unit) Nat`
 *      - `WalkingEnd.homEquivListUnit : TypeEquiv (Obj (Hom WalkingEnd base base)) (List Unit)`
 *      - `WalkingEnd.toListUnit_comp : ∀ p q, toListUnit (q ∘ p) = toListUnit q ++ toListUnit p`
 *        (sending `id_base ↦ []`, `walkingLoop ↦ [()]`, and `q ∘ p ↦ toListUnit q ++ toListUnit p`!)
 *
 *   2. Bridge 2 (`List α ≃ Σ (n : Nat), Tuple α n` & Directed `ListCat(C)`):
 *      - `List.sigmaTupleEquiv : ∀ (α : Type 0), TypeEquiv (List α) (Σ (n : Nat), Tuple α n)`
 *      - `listCat(C) := SigmaCat('+', Path(Nat), TupleCatFam(C)) : StrictCat(0)`
 *      - `listCatCoreFun : Functor(Path(StrictCat 0), CatCart 0)`
 *      - `tupleMapFun`, `reverseTupleFun`, `reverseListCatFixedLenFun`, `singletonListCatFun`
 *      - Strict natural transformations (`reverseTupleInvolutiveTransf`,
 *        `reverseTupleMapListCatTransf`, and non-identity `prependArrowListCatTransf`)
 *        whose `strictNatEq` squares reduce judgmentally to `refl`!
 */

import { CatTerm, NaturalCellTerm, Term } from '../../prebuilt/types/ast';
import {
  appG,
  catAsTerm,
  catCart,
  cellConst,
  cellId,
  cellWhiskerFun,
  compCell,
  compFun,
  constFun,
  coreInclFun,
  fstFun,
  globalRef,
  idFun,
  idTransf,
  lamFun,
  lamG,
  lamTransf,
  listG,
  natElim,
  natG,
  natLit,
  objGrpd,
  pairNonDepG,
  pathCat,
  pathMapFun,
  prodCat,
  prodPairFun,
  sigmaCat,
  sigmaG,
  sigmaIntroFun,
  sndFun,
  strictCatU,
  termCat,
  termFun,
  terminalCat,
  tt,
  unitG,
  walkingBase,
  walkingEndCat,
  walkingLoop,
} from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { MType, P, compileMatch1 } from '../../prebuilt/types/elab/match';
import { T, elabTacticTheorem } from '../../prebuilt/types/elab/tactics';
import { mkInverseData, inverseDataG } from './equiv';
import {
  homBaseBaseG,
  walkingEncodeBase,
  walkingEncodePowerRoundtripProof,
  walkingPower,
  walkingPowerEncodeRoundtripProof,
} from './walking_end';

// ============================================================================
// 1. Directed `TupleCat(C)` & `ListCat(C) := Sigma+(Path(Nat), TupleCat(C))`
// ============================================================================

/** Concrete length-`n` right-nested product category `C × (C × ... × 1)`. */
export function tupleCatFixed(C: CatTerm, n: number): CatTerm {
  let acc: CatTerm = terminalCat;
  for (let i = 0; i < n; i++) {
    acc = prodCat(C, acc);
  }
  return acc;
}

/**
 * Dependent category object `tupleCatObj(C, n) : StrictCatU(0)` for arbitrary
 * open `n : Nat`, defined by `nat-elim`:
 *   `tupleCatObj(C, 0) ≡ 1`
 *   `tupleCatObj(C, succ k) ≡ C × tupleCatObj(C, k)`
 */
export function tupleCatObj(C: CatTerm, n: Term): Term {
  return natElim(
    'k',
    () => strictCatU(0),
    catAsTerm(terminalCat),
    ['_k', 'ih'],
    (_k, ih) => catAsTerm(prodCat(C, termCat(ih))),
    n,
  );
}

/**
 * Strict covariant family `tupleCatFam(C) : Functor(Path(Nat), CatCart(0))` :=
 *   `Core_incl(CatCart(0)) ∘ Path_map(n ↦ tupleCatObj(C, n))`.
 */
export function tupleCatFam(C: CatTerm): Term {
  const objFn = lamG('n', natG, (n) => tupleCatObj(C, n));
  return compFun(
    pathCat(natG),
    pathCat(strictCatU(0)),
    catCart(0),
    coreInclFun(catCart(0)),
    pathMapFun(natG, strictCatU(0), objFn),
  );
}

/**
 * Directed category of lists over `C : StrictCat(0)`:
 *   `ListCat(C) := Sigma+('+', Path(Nat), tupleCatFam(C))`
 * requiring ZERO new kernel `CatTerm`s!
 *
 * - Objects: `(n : Nat, (x_1, (..., (x_n, tt))))`
 * - 1-cells `(m, xs) -> (n, ys)`: `(p : m =_Nat n, (f_1, (..., (f_n, tt))))`
 *   where each `f_i` is a directed 1-cell in `C`, composed componentwise!
 */
export function listCat(C: CatTerm): CatTerm {
  return sigmaCat('+', pathCat(natG), tupleCatFam(C));
}

/**
 * Core functor `listCatCoreFun : Functor(Path(StrictCat(0)), CatCart(0))`
 * sending each strict ω-category `C : StrictCat(0)` to `ListCat(C) : StrictCat(0)`.
 */
export const listCatCoreFun: Term = compFun(
  pathCat(strictCatU(0)),
  pathCat(strictCatU(0)),
  catCart(0),
  coreInclFun(catCart(0)),
  pathMapFun(
    strictCatU(0),
    strictCatU(0),
    lamG('C_u', strictCatU(0), (Cu) => catAsTerm(listCat(termCat(Cu)))),
  ),
);

/**
 * Functorial action `tupleMapFun(C, D, F, n) : Functor(TupleCat(C, n), TupleCat(D, n))`
 * applying a strict ω-functor `F : Functor(C, D)` elementwise to objects and arrows.
 */
export function tupleMapFun(C: CatTerm, D: CatTerm, F: Term, n: number): Term {
  if (n <= 0) {
    return idFun(terminalCat);
  }
  const tailC = tupleCatFixed(C, n - 1);
  const tailD = tupleCatFixed(D, n - 1);
  const dom = prodCat(C, tailC);
  const headMap = compFun(dom, C, D, F, fstFun(C, tailC));
  const tailMap = compFun(dom, tailC, tailD, tupleMapFun(C, D, F, n - 1), sndFun(C, tailC));
  return prodPairFun(dom, D, tailD, headMap, tailMap);
}

/**
 * Categorical `snoc` functor `snocTupleFun(C, n) : Functor(C × TupleCat(C, n), TupleCat(C, n + 1))`
 * appending the leading `C` element & arrow onto the right end of an `n`-tuple!
 */
export function snocTupleFun(C: CatTerm, n: number): Term {
  if (n <= 0) {
    return idFun(prodCat(C, terminalCat));
  }
  // Input: `(last : C, (head : C, rest : TupleCat(C, n - 1)))`
  // Output: `(head : C, snoc(C, n - 1)(last, rest))`
  const restCat = tupleCatFixed(C, n - 1);
  const tailInCat = prodCat(C, restCat);
  const dom = prodCat(C, tailInCat);
  const projLast = fstFun(C, tailInCat);
  const projTail = sndFun(C, tailInCat);
  const projHead = compFun(dom, tailInCat, C, fstFun(C, restCat), projTail);
  const projRest = compFun(dom, tailInCat, restCat, sndFun(C, restCat), projTail);
  const lastAndRest = prodPairFun(dom, C, restCat, projLast, projRest);
  const snocRest = compFun(
    dom,
    prodCat(C, restCat),
    tupleCatFixed(C, n),
    snocTupleFun(C, n - 1),
    lastAndRest,
  );
  return prodPairFun(dom, C, tupleCatFixed(C, n), projHead, snocRest);
}

/**
 * Purely categorical tuple reversal functor:
 *   `reverseTupleFun(C, n) : Functor(TupleCat(C, n), TupleCat(C, n))`
 * reversing `(x_1, ..., x_n) ↦ (x_n, ..., x_1)` on objects AND `(f_1, ..., f_n) ↦ (f_n, ..., f_1)`
 * on directed 1-cells (and higher cells!) of `C`!
 */
export function reverseTupleFun(C: CatTerm, n: number): Term {
  if (n <= 0) {
    return idFun(terminalCat);
  }
  const tailCat = tupleCatFixed(C, n - 1);
  const dom = prodCat(C, tailCat);
  const revTail = compFun(dom, tailCat, tailCat, reverseTupleFun(C, n - 1), sndFun(C, tailCat));
  const headAndRevTail = prodPairFun(dom, C, tailCat, fstFun(C, tailCat), revTail);
  return compFun(dom, dom, dom, snocTupleFun(C, n - 1), headAndRevTail);
}

/**
 * Canonical length-`n` reversal functor into `ListCat(C)`:
 *   `reverseListCatFixedLenFun(C, n) : Functor(TupleCat(C, n), ListCat(C))`
 */
export function reverseListCatFixedLenFun(C: CatTerm, n: number): Term {
  const tn = tupleCatFixed(C, n);
  const introN = sigmaIntroFun('+', 0, pathCat(natG), tupleCatFam(C), natLit(n));
  return compFun(tn, tn, listCat(C), introN, reverseTupleFun(C, n));
}

/**
 * Canonical singleton functor `singletonListCatFun(C) : Functor(C, ListCat(C))`
 * sending `x ↦ ⟨1, (x, tt)⟩` and `f : x -> y ↦ ⟨refl_1, (f, tt)⟩`.
 */
export function singletonListCatFun(C: CatTerm): Term {
  const intro1 = sigmaIntroFun('+', 0, pathCat(natG), tupleCatFam(C), natLit(1));
  const toTuple1 = prodPairFun(C, C, terminalCat, idFun(C), termFun(C));
  return compFun(C, tupleCatFixed(C, 1), listCat(C), intro1, toTuple1);
}

/**
 * Strict natural transformation (`mode = 'cart'`) witnessing involutivity of
 * `reverseTupleFun(C, n)` (`reverse ∘ reverse => id`), whose `strictNatEq`
 * reduces judgmentally to `refl` on open directed 1-cell tuples!
 */
export function reverseTupleInvolutiveTransf(C: CatTerm, n: number): Term {
  const tn = tupleCatFixed(C, n);
  const rev = reverseTupleFun(C, n);
  return idTransf('cart', tn, tn, compFun(tn, tn, tn, rev, rev));
}

/**
 * Strict natural transformation (`mode = 'cart'`) into `ListCat(D)` witnessing
 * naturality of `reverse` across functorial `map F` (`intro_n ∘ reverse_D ∘ map_F => intro_n ∘ map_F ∘ reverse_C`),
 * whose `strictNatEq` reduces judgmentally to `refl` on open directed 1-cells!
 */
export function reverseTupleMapListCatTransf(
  C: CatTerm,
  D: CatTerm,
  F: Term,
  n: number,
): Term {
  const tnC = tupleCatFixed(C, n);
  const tnD = tupleCatFixed(D, n);
  const introND = sigmaIntroFun('+', 0, pathCat(natG), tupleCatFam(D), natLit(n));
  const lhs = compFun(
    tnC,
    tnD,
    listCat(D),
    introND,
    compFun(tnC, tnD, tnD, reverseTupleFun(D, n), tupleMapFun(C, D, F, n)),
  );
  return idTransf('cart', tnC, listCat(D), lhs);
}

/**
 * Non-identity strict natural transformation (`lamTransf('cart', ...)`) into `ListCat(C)`:
 * Given any directed 1-cell `u : Hom_C(x, y)` (such as `walkingLoop` in `WalkingEnd`),
 * constructs:
 *   - `consXFun : Functor(C, ListCat(C))` sending `z ↦ ⟨2, (x, (z, tt))⟩`
 *   - `consYFun : Functor(C, ListCat(C))` sending `z ↦ ⟨2, (y, (z, tt))⟩`
 *   - `transf : Transf('cart', C, ListCat(C), consXFun, consYFun)` with component
 *     `⟨refl_2, (u, (id_z, tt))⟩`, whose `strictNatEq` along ANY open directed arrow
 *     `g : Hom_C(z1, z2)` reduces **judgmentally to `refl`**!
 */
export function prependArrowListCatTransf(
  C: CatTerm,
  x: Term,
  y: Term,
  u: Term,
): {
  readonly consXFun: Term;
  readonly consYFun: Term;
  readonly transf: Term;
} {
  const t1 = tupleCatFixed(C, 1);
  const t2 = tupleCatFixed(C, 2);
  const intro2 = sigmaIntroFun('+', 0, pathCat(natG), tupleCatFam(C), natLit(2));
  const zTuple1 = prodPairFun(C, C, terminalCat, idFun(C), termFun(C));
  const innerX = prodPairFun(C, C, t1, constFun(C, C, x), zTuple1);
  const innerY = prodPairFun(C, C, t1, constFun(C, C, y), zTuple1);
  const consXFun = compFun(C, t2, listCat(C), intro2, innerX);
  const consYFun = compFun(C, t2, listCat(C), intro2, innerY);

  const transf = lamTransf('cart', 'z', C, listCat(C), consXFun, consYFun, (z) => {
    const z1Obj = pairNonDepG(objGrpd(C), unitG, z, tt);
    const srcTupleObj = pairNonDepG(objGrpd(C), objGrpd(t1), x, z1Obj);
    const dstTupleObj = pairNonDepG(objGrpd(C), objGrpd(t1), y, z1Obj);
    const pairCell: NaturalCellTerm = {
      tag: 'cell-pair',
      fstCat: C,
      sndCat: t1,
      left: cellConst(C, x, y, u),
      right: cellId(t1, z1Obj),
    };
    return cellWhiskerFun(t2, listCat(C), intro2, srcTupleObj, dstTupleObj, pairCell);
  });

  return { consXFun, consYFun, transf };
}

// ============================================================================
// 2. Act II Stdlib Declarations (`WalkingEnd <-> List Unit` & `List α ≃ Σ n, Tuple α n`)
// ============================================================================

export function installListFunctorialBridge(env: ElabEnv): ElabEnv {
  if (env.tryGetDeclExact('List.sigmaTupleEquiv')) {
    return env;
  }

  // --------------------------------------------------------------------------
  // Bridge 1: `WalkingEnd` <-> `Nat` <-> `List Unit` + Monoid Homomorphism
  // --------------------------------------------------------------------------

  env.withNamespace('List', () => {
    if (!env.tryGetDeclExact('List.replicate_add')) {
      elabTacticTheorem(env, {
        name: 'replicate_add',
        binders: [
          E.imp('α', E.grpd(0)),
          E.exp('m', E.nat()),
          E.exp('n', E.nat()),
          E.exp('a', E.ident('α')),
        ],
        ty: E.eq(
          E.app('List.replicate', E.app('Nat.add', E.ident('m'), E.ident('n')), E.ident('a')),
          E.app(
            'List.append',
            E.app('List.replicate', E.ident('m'), E.ident('a')),
            E.app('List.replicate', E.ident('n'), E.ident('a')),
          ),
        ),
        proof: T.induction('m', {
          zero: T.rfl(),
          succ: (_k, ih) => T.simp([ih]),
        }),
        isSimp: true,
      });
    }

    if (!env.tryGetDeclExact('List.replicate_length_unit')) {
      elabTacticTheorem(env, {
        name: 'replicate_length_unit',
        binders: [E.exp('xs', E.list(E.unit()))],
        ty: E.eq(E.app('List.replicate', E.app('List.length', E.ident('xs')), E.tt()), E.ident('xs')),
        proof: T.induction('xs', {
          nil: T.rfl(),
          cons: (_u, _xs1, ih) => T.simp([ih]),
        }),
        isSimp: true,
      });
    }

    if (!env.tryGetDeclExact('List.unitEquivNat')) {
      elabDef(env, {
        name: 'unitEquivNat',
        ty: E.core(inverseDataG(listG(unitG), natG)),
        body: E.core(
          mkInverseData(
            listG(unitG),
            natG,
            appG(globalRef('List.length'), unitG),
            lamG('n', natG, (n) => appG(globalRef('List.replicate'), unitG, n, tt)),
            globalRef('List.replicate_length_unit'),
            lamG('n', natG, (n) => appG(globalRef('List.length_replicate'), unitG, n, tt)),
          ),
        ),
      });
    }
  });

  env.withNamespace('WalkingEnd', () => {
    if (!env.tryGetDeclExact('WalkingEnd.HomBaseBase')) {
      elabDef(env, {
        name: 'HomBaseBase',
        ty: E.grpd(0),
        body: E.core(homBaseBaseG),
      });
    }

    if (!env.tryGetDeclExact('WalkingEnd.encode')) {
      elabDef(env, {
        name: 'encode',
        binders: [E.exp('p', E.ident('WalkingEnd.HomBaseBase'))],
        ty: E.nat(),
        body: E.app(E.core(walkingEncodeBase), E.ident('p')),
      });
    }

    if (!env.tryGetDeclExact('WalkingEnd.power')) {
      elabDef(env, {
        name: 'power',
        binders: [E.exp('n', E.nat())],
        ty: E.ident('WalkingEnd.HomBaseBase'),
        body: E.app(E.core(walkingPower), E.ident('n')),
      });
    }

    elabDef(env, {
      name: 'compEndo',
      binders: [
        E.exp('q', E.ident('WalkingEnd.HomBaseBase')),
        E.exp('p', E.ident('WalkingEnd.HomBaseBase')),
      ],
      ty: E.ident('WalkingEnd.HomBaseBase'),
      body: E.app(
        E.core(
          lamG('q', homBaseBaseG, (q) =>
            lamG('p', homBaseBaseG, (p) =>
              compCell(walkingEndCat, walkingBase, walkingBase, walkingBase, q, p),
            ),
          ),
        ),
        E.ident('q'),
        E.ident('p'),
      ),
    });

    elabTheorem(env, {
      name: 'power_encode',
      binders: [E.exp('p', E.ident('WalkingEnd.HomBaseBase'))],
      ty: E.eq(E.app('WalkingEnd.power', E.app('WalkingEnd.encode', E.ident('p'))), E.ident('p')),
      proof: E.app(E.core(walkingPowerEncodeRoundtripProof), E.ident('p')),
    });

    elabTheorem(env, {
      name: 'encode_power',
      binders: [E.exp('n', E.nat())],
      ty: E.eq(E.app('WalkingEnd.encode', E.app('WalkingEnd.power', E.ident('n'))), E.ident('n')),
      proof: E.app(E.core(walkingEncodePowerRoundtripProof), E.ident('n')),
      isSimp: true,
    });

    // `power (m + n) = power m ∘ power n`: BOTH base (`id ∘ x ≡ x`) and step (`(loop ∘ u) ∘ v ≡ loop ∘ (u ∘ v)`)
    // rely directly on `endash`'s flat cell-spine identity & associativity!
    elabTacticTheorem(env, {
      name: 'power_add',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.eq(
        E.app('WalkingEnd.power', E.app('Nat.add', E.ident('m'), E.ident('n'))),
        E.app(
          'WalkingEnd.compEndo',
          E.app('WalkingEnd.power', E.ident('m')),
          E.app('WalkingEnd.power', E.ident('n')),
        ),
      ),
      proof: T.induction('m', {
        zero: T.rfl(),
        succ: (k, ih) =>
          T.exact(
            E.app(
              E.explicitRef('congrArg'),
              E.ident('WalkingEnd.HomBaseBase'),
              E.ident('WalkingEnd.HomBaseBase'),
              E.app('WalkingEnd.compEndo', E.core(walkingLoop)),
              E.app('WalkingEnd.power', E.app('Nat.add', E.ident(k), E.ident('n'))),
              E.app(
                'WalkingEnd.compEndo',
                E.app('WalkingEnd.power', E.ident(k)),
                E.app('WalkingEnd.power', E.ident('n')),
              ),
              E.ident(ih),
            ),
          ),
      }),
    });

    elabTacticTheorem(env, {
      name: 'encode_comp',
      binders: [
        E.exp('p', E.ident('WalkingEnd.HomBaseBase')),
        E.exp('q', E.ident('WalkingEnd.HomBaseBase')),
      ],
      ty: E.eq(
        E.app('WalkingEnd.encode', E.app('WalkingEnd.compEndo', E.ident('q'), E.ident('p'))),
        E.app(
          'Nat.add',
          E.app('WalkingEnd.encode', E.ident('q')),
          E.app('WalkingEnd.encode', E.ident('p')),
        ),
      ),
      proof: [
        T.have(
          'hCompPow',
          E.eq(
            E.app('WalkingEnd.compEndo', E.ident('q'), E.ident('p')),
            E.app(
              'WalkingEnd.power',
              E.app(
                'Nat.add',
                E.app('WalkingEnd.encode', E.ident('q')),
                E.app('WalkingEnd.encode', E.ident('p')),
              ),
            ),
          ),
          [
            T.rw(E.app('WalkingEnd.power_add', E.app('WalkingEnd.encode', E.ident('q')), E.app('WalkingEnd.encode', E.ident('p')))),
            T.rw(E.app('WalkingEnd.power_encode', E.ident('q'))),
            T.rw(E.app('WalkingEnd.power_encode', E.ident('p'))),
            T.rfl(),
          ],
        ),
        T.rw('hCompPow'),
        T.exact(
          E.app(
            'WalkingEnd.encode_power',
            E.app(
              'Nat.add',
              E.app('WalkingEnd.encode', E.ident('q')),
              E.app('WalkingEnd.encode', E.ident('p')),
            ),
          ),
        ),
      ],
    });

    elabDef(env, {
      name: 'toListUnit',
      binders: [E.exp('p', E.ident('WalkingEnd.HomBaseBase'))],
      ty: E.list(E.unit()),
      body: E.app('List.replicate', E.app('WalkingEnd.encode', E.ident('p')), E.tt()),
    });

    elabDef(env, {
      name: 'fromListUnit',
      binders: [E.exp('xs', E.list(E.unit()))],
      ty: E.ident('WalkingEnd.HomBaseBase'),
      body: E.app('WalkingEnd.power', E.app('List.length', E.ident('xs'))),
    });

    elabTacticTheorem(env, {
      name: 'fromListUnit_toListUnit',
      binders: [E.exp('p', E.ident('WalkingEnd.HomBaseBase'))],
      ty: E.eq(E.app('WalkingEnd.fromListUnit', E.app('WalkingEnd.toListUnit', E.ident('p'))), E.ident('p')),
      proof: [
        T.trans(E.app('WalkingEnd.power', E.app('WalkingEnd.encode', E.ident('p')))),
        T.exact(
          E.app(
            E.explicitRef('congrArg'),
            E.nat(),
            E.ident('WalkingEnd.HomBaseBase'),
            E.ident('WalkingEnd.power'),
            E.app('List.length', E.app('List.replicate', E.app('WalkingEnd.encode', E.ident('p')), E.tt())),
            E.app('WalkingEnd.encode', E.ident('p')),
            E.app('List.length_replicate', E.app('WalkingEnd.encode', E.ident('p')), E.tt()),
          ),
        ),
        T.exact(E.app('WalkingEnd.power_encode', E.ident('p'))),
      ],
    });

    elabTacticTheorem(env, {
      name: 'toListUnit_fromListUnit',
      binders: [E.exp('xs', E.list(E.unit()))],
      ty: E.eq(E.app('WalkingEnd.toListUnit', E.app('WalkingEnd.fromListUnit', E.ident('xs'))), E.ident('xs')),
      proof: [
        T.trans(E.app('List.replicate', E.app('List.length', E.ident('xs')), E.tt())),
        T.exact(
          E.app(
            E.explicitRef('congrArg'),
            E.nat(),
            E.list(E.unit()),
            E.lam([E.exp('k', E.nat())], E.app('List.replicate', E.ident('k'), E.tt())),
            E.app('WalkingEnd.encode', E.app('WalkingEnd.power', E.app('List.length', E.ident('xs')))),
            E.app('List.length', E.ident('xs')),
            E.app('WalkingEnd.encode_power', E.app('List.length', E.ident('xs'))),
          ),
        ),
        T.exact(E.app('List.replicate_length_unit', E.ident('xs'))),
      ],
    });

    elabDef(env, {
      name: 'homEquivListUnit',
      ty: E.core(inverseDataG(homBaseBaseG, listG(unitG))),
      body: E.core(
        mkInverseData(
          homBaseBaseG,
          listG(unitG),
          globalRef('WalkingEnd.toListUnit'),
          globalRef('WalkingEnd.fromListUnit'),
          globalRef('WalkingEnd.fromListUnit_toListUnit'),
          globalRef('WalkingEnd.toListUnit_fromListUnit'),
        ),
      ),
    });

    // Monoid homomorphism `toListUnit (q ∘ p) = toListUnit q ++ toListUnit p`!
    elabTacticTheorem(env, {
      name: 'toListUnit_comp',
      binders: [
        E.exp('p', E.ident('WalkingEnd.HomBaseBase')),
        E.exp('q', E.ident('WalkingEnd.HomBaseBase')),
      ],
      ty: E.eq(
        E.app('WalkingEnd.toListUnit', E.app('WalkingEnd.compEndo', E.ident('q'), E.ident('p'))),
        E.app(
          'List.append',
          E.app('WalkingEnd.toListUnit', E.ident('q')),
          E.app('WalkingEnd.toListUnit', E.ident('p')),
        ),
      ),
      proof: [
        T.trans(
          E.app(
            'List.replicate',
            E.app(
              'Nat.add',
              E.app('WalkingEnd.encode', E.ident('q')),
              E.app('WalkingEnd.encode', E.ident('p')),
            ),
            E.tt(),
          ),
        ),
        T.exact(
          E.app(
            E.explicitRef('congrArg'),
            E.nat(),
            E.list(E.unit()),
            E.lam([E.exp('k', E.nat())], E.app('List.replicate', E.ident('k'), E.tt())),
            E.app('WalkingEnd.encode', E.app('WalkingEnd.compEndo', E.ident('q'), E.ident('p'))),
            E.app(
              'Nat.add',
              E.app('WalkingEnd.encode', E.ident('q')),
              E.app('WalkingEnd.encode', E.ident('p')),
            ),
            E.app('WalkingEnd.encode_comp', E.ident('p'), E.ident('q')),
          ),
        ),
        T.exact(
          E.app(
            'List.replicate_add',
            E.app('WalkingEnd.encode', E.ident('q')),
            E.app('WalkingEnd.encode', E.ident('p')),
            E.tt(),
          ),
        ),
      ],
    });
  });

  // --------------------------------------------------------------------------
  // Bridge 2 (`Grpd` half): `List α ≃ Σ (n : Nat), Tuple α n`
  // --------------------------------------------------------------------------

  elabDef(env, {
    name: 'Tuple',
    binders: [E.exp('α', E.grpd(0)), E.exp('n', E.nat())],
    ty: E.grpd(0),
    body: compileMatch1({
      scrutinee: E.ident('n'),
      scrutineeType: MType.nat(),
      returnTy: E.grpd(0),
      ihName: 'ihTup',
      clauses: [
        { pat: P.zero(), body: E.unit() },
        { pat: P.succ('_k'), body: E.app('Prod', E.ident('α'), E.ident('ihTup')) },
      ],
    }),
  });

  env.withNamespace('List', () => {
    const sigmaTupleSurface = E.sigma('n', E.nat(), E.app('Tuple', E.ident('α'), E.ident('n')));

    elabDef(env, {
      name: 'toSigmaTuple',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: sigmaTupleSurface,
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: sigmaTupleSurface,
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.pair(E.natLit(0), E.tt()) },
          {
            pat: P.cons('x', '_t'),
            body: E.pair(
              E.app('Nat.succ', E.proj(E.ident('ih'), 'fst')),
              E.pair(E.ident('x'), E.proj(E.ident('ih'), 'snd')),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'fromTuple',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('n', E.nat()),
        E.exp('tup', E.app('Tuple', E.ident('α'), E.ident('n'))),
      ],
      ty: E.list(E.ident('α')),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('n'),
          scrutineeType: MType.nat(),
          returnTy: (k) => E.arrow(E.app('Tuple', E.ident('α'), k), E.list(E.ident('α'))),
          ihName: 'ihFrom',
          clauses: [
            { pat: P.zero(), body: E.fn(['_u'], E.app('List.nil')) },
            {
              pat: P.succ('_k'),
              body: E.fn(['p'],
                E.app(
                  'List.cons',
                  E.proj(E.ident('p'), 'fst'),
                  E.app(E.ident('ihFrom'), E.proj(E.ident('p'), 'snd')),
                ),
              ),
            },
          ],
        }),
        E.ident('tup'),
      ),
    });

    elabDef(env, {
      name: 'fromSigmaTuple',
      binders: [E.imp('α', E.grpd(0)), E.exp('s', sigmaTupleSurface)],
      ty: E.list(E.ident('α')),
      body: E.app('List.fromTuple', E.proj(E.ident('s'), 'fst'), E.proj(E.ident('s'), 'snd')),
    });

    elabTacticTheorem(env, {
      name: 'fromSigmaTuple_toSigmaTuple',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(E.app('List.fromSigmaTuple', E.app('List.toSigmaTuple', E.ident('xs'))), E.ident('xs')),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (x, _xs1, ih) => [
          T.congrArg(E.app('List.cons', E.ident(x))),
          T.exact(ih),
        ],
      }),
    });

    elabDef(env, {
      name: 'sigmaTupleCons',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('x', E.ident('α')),
        E.exp('s', sigmaTupleSurface),
      ],
      ty: sigmaTupleSurface,
      body: E.pair(
        E.app('Nat.succ', E.proj(E.ident('s'), 'fst')),
        E.pair(E.ident('x'), E.proj(E.ident('s'), 'snd')),
      ),
    });

    elabTacticTheorem(env, {
      name: 'toSigmaTuple_fromTuple',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('n', E.nat()),
        E.exp('tup', E.app('Tuple', E.ident('α'), E.ident('n'))),
      ],
      ty: E.eq(
        E.app('List.toSigmaTuple', E.app('List.fromTuple', E.ident('n'), E.ident('tup'))),
        E.ann(E.pair(E.ident('n'), E.ident('tup')), sigmaTupleSurface),
      ),
      proof: T.induction('n', {
        zero: T.rfl(),
        succ: (k, ih) =>
          T.exact(
            E.app(
              E.explicitRef('congrArg'),
              sigmaTupleSurface,
              sigmaTupleSurface,
              E.app('List.sigmaTupleCons', E.proj(E.ident('tup'), 'fst')),
              E.app('List.toSigmaTuple', E.app('List.fromTuple', E.ident(k), E.proj(E.ident('tup'), 'snd'))),
              E.ann(E.pair(E.ident(k), E.proj(E.ident('tup'), 'snd')), sigmaTupleSurface),
              E.app(ih, E.proj(E.ident('tup'), 'snd')),
            ),
          ),
      }),
    });

    elabTacticTheorem(env, {
      name: 'toSigmaTuple_fromSigmaTuple',
      binders: [E.imp('α', E.grpd(0)), E.exp('s', sigmaTupleSurface)],
      ty: E.eq(E.app('List.toSigmaTuple', E.app('List.fromSigmaTuple', E.ident('s'))), E.ident('s')),
      proof: T.exact(
        E.app('List.toSigmaTuple_fromTuple', E.proj(E.ident('s'), 'fst'), E.proj(E.ident('s'), 'snd')),
      ),
    });

    elabDef(env, {
      name: 'sigmaTupleEquiv',
      binders: [E.exp('α', E.grpd(0))],
      ty: E.core(
        lamG('A', { tag: 'grpd-u', level: 0 }, (A) =>
          inverseDataG(
            listG(A),
            sigmaG('n', natG, (n) => appG(globalRef('Tuple'), A, n)),
          ),
        ),
      ).tag === 'e-core'
        ? E.app(
            E.core(
              lamG('A', { tag: 'grpd-u', level: 0 }, (A) =>
                inverseDataG(
                  listG(A),
                  sigmaG('n', natG, (n) => appG(globalRef('Tuple'), A, n)),
                ),
              ),
            ),
            E.ident('α'),
          )
        : E.grpd(0),
      body: E.app(
        E.core(
          lamG('A', { tag: 'grpd-u', level: 0 }, (A) => {
            const LA = listG(A);
            const ST = sigmaG('n', natG, (n) => appG(globalRef('Tuple'), A, n));
            return mkInverseData(
              LA,
              ST,
              appG(globalRef('List.toSigmaTuple'), A),
              appG(globalRef('List.fromSigmaTuple'), A),
              appG(globalRef('List.fromSigmaTuple_toSigmaTuple'), A),
              appG(globalRef('List.toSigmaTuple_fromSigmaTuple'), A),
            );
          }),
        ),
        E.ident('α'),
      ),
    });
  });

  // Silence unused `lamFun` import if unused
  void lamFun;

  return env;
}
