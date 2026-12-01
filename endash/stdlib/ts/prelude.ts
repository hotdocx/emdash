/**
 * Lean 4-Style Prelude for `endash` (`endash/src/stdlib/prelude.ts`).
 *
 * Establishes the core classical/functional programming baseline inside
 * `endash`'s `Grpd(0)` / `Grpd(1)` universe:
 *   - Logic & h-propositions: `Not`, `Ne`, `Iff`, `IsProp`, `IsSetGrpd`,
 *     `Empty.isProp`, `Unit.isProp`, `Not.isProp`
 *   - Algebraic & dependent data types: `Prod`, `Subtype` (+ `Subtype.ext`
 *     requiring explicit `IsProp`), `Option := Sum Unit α`, `Bool` ops,
 *     `Nat` arithmetic & recursive `Nat.leProp` / `Nat.ltProp`, `Fin n`,
 *     `Int := Sum Nat Nat`, and `Decidable P := Sum (Not P) P` (`ite`)
 *   - Core typeclasses: `Inhabited`, `BEq`, `ReflBEq`, `LawfulBEq`,
 *     `DecidableEq`, `LE`, `LT`, `Append`, `Functor`, `Monad`
 *   - Standard instances for `Unit`, `Bool`, `Nat`, `Int`, `Option`, `Prod`,
 *     `Sum`, `Subtype`, and `Fin`.
 */

import {
  emptyElim,
  eqAp,
  eqJ,
  fstG,
  lamG,
  pairG,
  piG,
  sigmaG,
  sndG,
  v as varRef,
} from '../../prebuilt/types/builders';
import { E, ElabTerm } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  MType,
  P,
  buildInlSurface,
  buildInrSurface,
  buildNatSuccSurface,
  compileMatch1,
  compileMatch2,
} from '../../prebuilt/types/elab/match';
import { declareClass, declareStructure } from '../../prebuilt/types/elab/structure';
// Ensure default typeclass synthesizer is registered whenever `prelude` is loaded
import '../elab/typeclass';

export function installPrelude(env: ElabEnv): ElabEnv {
  // ==========================================================================
  // 1. Logic, Equality Helpers & Explicit `IsProp` / `IsSetGrpd`
  // ==========================================================================

  elabDef(env, {
    name: 'Not',
    binders: [E.exp('P', E.grpd(0))],
    ty: E.grpd(0),
    body: E.arrow(E.ident('P'), E.empty()),
  });

  elabDef(env, {
    name: 'Ne',
    binders: [E.imp('α', E.grpd(0)), E.exp('a', E.ident('α')), E.exp('b', E.ident('α'))],
    ty: E.grpd(0),
    body: E.app('Not', E.eq(E.ident('a'), E.ident('b'), E.ident('α'))),
  });

  elabDef(env, {
    name: 'absurd',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.exp('h', E.ident('α')),
      E.exp('hn', E.app('Not', E.ident('α'))),
    ],
    ty: E.ident('β'),
    body: E.app(
      E.core(
        lamG('B', { tag: 'grpd-u', level: 0 }, (B) =>
          lamG('e', { tag: 'empty-grpd' }, (e) => emptyElim('_', () => B, e)),
        ),
      ),
      E.ident('β'),
      E.app(E.ident('hn'), E.ident('h')),
    ),
  });

  elabDef(env, {
    name: 'IsProp',
    binders: [E.exp('P', E.grpd(0))],
    ty: E.grpd(0),
    body: E.pi([E.exp('x', E.ident('P')), E.exp('y', E.ident('P'))], E.eq(E.ident('x'), E.ident('y'))),
  });

  elabDef(env, {
    name: 'IsSetGrpd',
    binders: [E.exp('A', E.grpd(0))],
    ty: E.grpd(0),
    body: E.pi(
      [E.exp('x', E.ident('A')), E.exp('y', E.ident('A'))],
      E.app('IsProp', E.eq(E.ident('x'), E.ident('y'), E.ident('A'))),
    ),
  });

  elabTheorem(env, {
    name: 'Empty.isProp',
    ty: E.app('IsProp', E.empty()),
    proof: E.core(
      lamG('x', { tag: 'empty-grpd' }, (x) =>
        lamG('y', { tag: 'empty-grpd' }, (y) =>
          emptyElim('_', () => ({ tag: 'eq-grpd', ty: { tag: 'empty-grpd' }, lhs: x, rhs: y }), x),
        ),
      ),
    ),
  });

  elabTheorem(env, {
    name: 'Unit.isProp',
    ty: E.app('IsProp', E.unit()),
    proof: E.fn(['x', 'y'], E.rfl()),
  });

  // General congruence `congrArg : {α β : Type} -> (f : α -> β) -> {a1 a2 : α} -> a1 = a2 -> f a1 = f a2`
  elabDef(env, {
    name: 'congrArg',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
      E.imp('a1', E.ident('α')),
      E.imp('a2', E.ident('α')),
      E.exp('h', E.eq(E.ident('a1'), E.ident('a2'), E.ident('α'))),
    ],
    ty: E.eq(E.app(E.ident('f'), E.ident('a1')), E.app(E.ident('f'), E.ident('a2')), E.ident('β')),
    body: E.app(
      E.core(
        lamG('A', { tag: 'grpd-u', level: 0 }, (A) =>
          lamG('B', { tag: 'grpd-u', level: 0 }, (B) =>
            lamG('f', piG('_', A, () => B), (f) =>
              lamG('x', A, (x) =>
                lamG('y', A, (y) =>
                  lamG('p', { tag: 'eq-grpd', ty: A, lhs: x, rhs: y }, (p) =>
                    eqAp(A, B, f, x, y, p),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
      E.ident('α'),
      E.ident('β'),
      E.ident('f'),
      E.ident('a1'),
      E.ident('a2'),
      E.ident('h'),
    ),
  });

  declareStructure(env, {
    name: 'Iff',
    params: [E.exp('A', E.grpd(0)), E.exp('B', E.grpd(0))],
    nominal: true,
    fields: [
      { name: 'mp', ty: E.arrow(E.ident('A'), E.ident('B')) },
      { name: 'mpr', ty: E.arrow(E.ident('B'), E.ident('A')) },
    ],
  });

  // ==========================================================================
  // 2. `Prod` & `Subtype` (+ `Subtype.ext` Guarded by `IsProp`)
  // ==========================================================================

  declareStructure(env, {
    name: 'Prod',
    params: [E.exp('α', E.grpd(0)), E.exp('β', E.grpd(0))],
    nominal: false,
    fields: [
      { name: 'fst', ty: E.ident('α') },
      { name: 'snd', ty: E.ident('β') },
    ],
  });

  declareStructure(env, {
    name: 'Subtype',
    params: [E.imp('α', E.grpd(0)), E.exp('P', E.arrow(E.ident('α'), E.grpd(0)))],
    nominal: false,
    fields: [
      { name: 'val', ty: E.ident('α') },
      { name: 'property', ty: E.app(E.ident('P'), E.ident('val')) },
    ],
  });

  // `Subtype.ext`: requires an explicit `hProp : Π x, IsProp (P x)` proof!
  // Without `IsProp`, non-propositional fibres in `Grpd(0)` (e.g. `Nat` or `Bool`)
  // genuinely distinguish pairs with different second components!
  const subtypeExtCoreTerm = (() => {
    return lamG('A', { tag: 'grpd-u', level: 0 }, (A) =>
      lamG('P', piG('x', A, () => ({ tag: 'grpd-u', level: 0 })), (P) => {
        const subTy = sigmaG('x', A, (x) => ({ tag: 'app-grpd', fn: P, arg: x }));
        const isPropP = piG('x', A, (x) => {
          const Px = { tag: 'app-grpd' as const, fn: P, arg: x };
          return piG('p1', Px, (p1) => piG('p2', Px, (p2) => ({ tag: 'eq-grpd', ty: Px, lhs: p1, rhs: p2 })));
        });
        return lamG('hProp', isPropP, (hProp) =>
          lamG('u', subTy, (u) =>
            lamG('v', subTy, (vSub) =>
              lamG('hVal', { tag: 'eq-grpd', ty: A, lhs: fstG(u), rhs: fstG(vSub) }, (hVal) => {
                const step = eqJ(
                  A,
                  fstG(u),
                  ['y', 'p'],
                  (y) =>
                    piG('py', { tag: 'app-grpd', fn: P, arg: y }, (py) => ({
                      tag: 'eq-grpd',
                      ty: subTy,
                      lhs: u,
                      rhs: pairG('x', A, (x) => ({ tag: 'app-grpd', fn: P, arg: x }), y, py),
                    })),
                  lamG('pu', { tag: 'app-grpd', fn: P, arg: fstG(u) }, (pu) =>
                    eqAp(
                      { tag: 'app-grpd', fn: P, arg: fstG(u) },
                      subTy,
                      lamG('q', { tag: 'app-grpd', fn: P, arg: fstG(u) }, (q) =>
                        pairG('x', A, (x) => ({ tag: 'app-grpd', fn: P, arg: x }), fstG(u), q),
                      ),
                      sndG(u),
                      pu,
                      {
                        tag: 'app-grpd',
                        fn: {
                          tag: 'app-grpd',
                          fn: { tag: 'app-grpd', fn: hProp, arg: fstG(u) },
                          arg: sndG(u),
                        },
                        arg: pu,
                      },
                    ),
                  ),
                  fstG(vSub),
                  hVal,
                );
                return { tag: 'app-grpd', fn: step, arg: sndG(vSub) };
              }),
            ),
          ),
        );
      }),
    );
  })();
  void varRef;

  elabTheorem(env, {
    name: 'Subtype.ext',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('P', E.arrow(E.ident('α'), E.grpd(0))),
      E.exp('hProp', E.pi([E.exp('x', E.ident('α'))], E.app('IsProp', E.app(E.ident('P'), E.ident('x'))))),
      E.imp('u', E.app('Subtype', E.ident('P'))),
      E.imp('v', E.app('Subtype', E.ident('P'))),
      E.exp(
        'hVal',
        E.eq(E.proj(E.ident('u'), 'val'), E.proj(E.ident('v'), 'val'), E.ident('α')),
      ),
    ],
    ty: E.eq(E.ident('u'), E.ident('v'), E.app('Subtype', E.ident('P'))),
    proof: E.app(
      E.core(subtypeExtCoreTerm),
      E.ident('α'),
      E.ident('P'),
      E.ident('hProp'),
      E.ident('u'),
      E.ident('v'),
      E.ident('hVal'),
    ),
  });

  // ==========================================================================
  // 3. `Option α := Sum Unit α` & `Bool` Operations
  // ==========================================================================

  elabDef(env, {
    name: 'Option',
    binders: [E.exp('α', E.grpd(0))],
    ty: E.grpd(0),
    body: E.sum(E.unit(), E.ident('α')),
  });

  env.withNamespace('Option', () => {
    elabDef(env, {
      name: 'none',
      binders: [E.imp('α', E.grpd(0))],
      ty: E.app('Option', E.ident('α')),
      body: buildInlSurface(E.unit(), E.ident('α'), E.tt()),
    });

    elabDef(env, {
      name: 'some',
      binders: [E.imp('α', E.grpd(0)), E.exp('val', E.ident('α'))],
      ty: E.app('Option', E.ident('α')),
      body: buildInrSurface(E.unit(), E.ident('α'), E.ident('val')),
    });

    elabDef(env, {
      name: 'isSome',
      binders: [E.imp('α', E.grpd(0)), E.exp('o', E.app('Option', E.ident('α')))],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('o'),
        scrutineeType: MType.option(E.ident('α')),
        returnTy: E.bool(),
        clauses: [
          { pat: P.none(), body: E.boolLit(false) },
          { pat: P.some('_'), body: E.boolLit(true) },
        ],
      }),
    });

    elabDef(env, {
      name: 'isNone',
      binders: [E.imp('α', E.grpd(0)), E.exp('o', E.app('Option', E.ident('α')))],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('o'),
        scrutineeType: MType.option(E.ident('α')),
        returnTy: E.bool(),
        clauses: [
          { pat: P.none(), body: E.boolLit(true) },
          { pat: P.some('_'), body: E.boolLit(false) },
        ],
      }),
    });

    elabDef(env, {
      name: 'getD',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('o', E.app('Option', E.ident('α'))),
        E.exp('fallback', E.ident('α')),
      ],
      ty: E.ident('α'),
      body: compileMatch1({
        scrutinee: E.ident('o'),
        scrutineeType: MType.option(E.ident('α')),
        returnTy: E.ident('α'),
        clauses: [
          { pat: P.none(), body: E.ident('fallback') },
          { pat: P.some('x'), body: E.ident('x') },
        ],
      }),
    });

    elabDef(env, {
      name: 'map',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
        E.exp('o', E.app('Option', E.ident('α'))),
      ],
      ty: E.app('Option', E.ident('β')),
      body: compileMatch1({
        scrutinee: E.ident('o'),
        scrutineeType: MType.option(E.ident('α')),
        returnTy: E.app('Option', E.ident('β')),
        clauses: [
          { pat: P.none(), body: E.app('Option.none') },
          { pat: P.some('x'), body: E.app('Option.some', E.app(E.ident('f'), E.ident('x'))) },
        ],
      }),
    });

    elabDef(env, {
      name: 'bind',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('o', E.app('Option', E.ident('α'))),
        E.exp('f', E.arrow(E.ident('α'), E.app('Option', E.ident('β')))),
      ],
      ty: E.app('Option', E.ident('β')),
      body: compileMatch1({
        scrutinee: E.ident('o'),
        scrutineeType: MType.option(E.ident('α')),
        returnTy: E.app('Option', E.ident('β')),
        clauses: [
          { pat: P.none(), body: E.app('Option.none') },
          { pat: P.some('x'), body: E.app(E.ident('f'), E.ident('x')) },
        ],
      }),
    });
  });

  env.withNamespace('Bool', () => {
    elabDef(env, {
      name: 'not',
      binders: [E.exp('b', E.bool())],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('b'),
        scrutineeType: MType.bool(),
        returnTy: E.bool(),
        clauses: [
          { pat: P.bool(false), body: E.boolLit(true) },
          { pat: P.bool(true), body: E.boolLit(false) },
        ],
      }),
    });

    elabDef(env, {
      name: 'and',
      binders: [E.exp('a', E.bool()), E.exp('b', E.bool())],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('a'),
        scrutineeType: MType.bool(),
        returnTy: E.bool(),
        clauses: [
          { pat: P.bool(false), body: E.boolLit(false) },
          { pat: P.bool(true), body: E.ident('b') },
        ],
      }),
    });

    elabDef(env, {
      name: 'or',
      binders: [E.exp('a', E.bool()), E.exp('b', E.bool())],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('a'),
        scrutineeType: MType.bool(),
        returnTy: E.bool(),
        clauses: [
          { pat: P.bool(false), body: E.ident('b') },
          { pat: P.bool(true), body: E.boolLit(true) },
        ],
      }),
    });

    elabDef(env, {
      name: 'beq',
      binders: [E.exp('a', E.bool()), E.exp('b', E.bool())],
      ty: E.bool(),
      body: compileMatch2({
        scrutinee1: E.ident('a'),
        type1: MType.bool(),
        scrutinee2: E.ident('b'),
        type2: MType.bool(),
        returnTy: E.bool(),
        clauses: [
          { pat1: P.bool(false), pat2: P.bool(false), body: E.boolLit(true) },
          { pat1: P.bool(false), pat2: P.bool(true), body: E.boolLit(false) },
          { pat1: P.bool(true), pat2: P.bool(false), body: E.boolLit(false) },
          { pat1: P.bool(true), pat2: P.bool(true), body: E.boolLit(true) },
        ],
      }),
    });
  });

  // ==========================================================================
  // 4. `Nat` Arithmetic, Order (`Nat.leProp`, `Nat.ltProp`), `Fin`, & `Int`
  // ==========================================================================

  env.withNamespace('Nat', () => {
    elabDef(env, {
      name: 'zero',
      ty: E.nat(),
      body: E.natLit(0),
    });

    elabDef(env, {
      name: 'succ',
      binders: [E.exp('n', E.nat())],
      ty: E.nat(),
      body: buildNatSuccSurface(E.ident('n')),
    });

    elabDef(env, {
      name: 'pred',
      binders: [E.exp('n', E.nat())],
      ty: E.nat(),
      body: compileMatch1({
        scrutinee: E.ident('n'),
        scrutineeType: MType.nat(),
        returnTy: E.nat(),
        clauses: [
          { pat: P.zero(), body: E.natLit(0) },
          { pat: P.succ('k'), body: E.ident('k') },
        ],
      }),
    });

    elabDef(env, {
      name: 'add',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.nat(),
      body: compileMatch1({
        scrutinee: E.ident('m'),
        scrutineeType: MType.nat(),
        returnTy: E.nat(),
        ihName: 'ih',
        clauses: [
          { pat: P.zero(), body: E.ident('n') },
          { pat: P.succ('_'), body: E.app('Nat.succ', E.ident('ih')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'sub',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.nat(),
      body: compileMatch2({
        scrutinee1: E.ident('n'),
        type1: MType.nat(),
        scrutinee2: E.ident('m'),
        type2: MType.nat(),
        returnTy: E.nat(),
        ih1Name: 'ihSub',
        clauses: [
          { pat1: P.zero(), pat2: P.wild('x'), body: E.ident('x') },
          { pat1: P.succ('_'), pat2: P.zero(), body: E.natLit(0) },
          { pat1: P.succ('_'), pat2: P.succ('x'), body: E.app(E.ident('ihSub'), E.ident('x')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'mul',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.nat(),
      body: compileMatch1({
        scrutinee: E.ident('m'),
        scrutineeType: MType.nat(),
        returnTy: E.nat(),
        ihName: 'ih',
        clauses: [
          { pat: P.zero(), body: E.natLit(0) },
          { pat: P.succ('_'), body: E.app('Nat.add', E.ident('n'), E.ident('ih')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'beq',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.bool(),
      body: compileMatch2({
        scrutinee1: E.ident('m'),
        type1: MType.nat(),
        scrutinee2: E.ident('n'),
        type2: MType.nat(),
        returnTy: E.bool(),
        ih1Name: 'ihBeq',
        clauses: [
          { pat1: P.zero(), pat2: P.zero(), body: E.boolLit(true) },
          { pat1: P.zero(), pat2: P.succ('_'), body: E.boolLit(false) },
          { pat1: P.succ('_'), pat2: P.zero(), body: E.boolLit(false) },
          {
            pat1: P.succ('_'),
            pat2: P.succ('nPred'),
            body: E.app(E.ident('ihBeq'), E.ident('nPred')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'ble',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.bool(),
      body: compileMatch2({
        scrutinee1: E.ident('m'),
        type1: MType.nat(),
        scrutinee2: E.ident('n'),
        type2: MType.nat(),
        returnTy: E.bool(),
        ih1Name: 'ihBle',
        clauses: [
          { pat1: P.zero(), pat2: P.wild(), body: E.boolLit(true) },
          { pat1: P.succ('_'), pat2: P.zero(), body: E.boolLit(false) },
          {
            pat1: P.succ('_'),
            pat2: P.succ('nPred'),
            body: E.app(E.ident('ihBle'), E.ident('nPred')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'min',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.nat(),
      body: E.ifBool(E.app('Nat.ble', E.ident('m'), E.ident('n')), E.ident('m'), E.ident('n')),
    });

    elabDef(env, {
      name: 'max',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.nat(),
      body: E.ifBool(E.app('Nat.ble', E.ident('m'), E.ident('n')), E.ident('n'), E.ident('m')),
    });

    // Recursive `Grpd(0)` order `Nat.leProp`: reduces to `Unit` / `Empty` on numerals!
    elabDef(env, {
      name: 'leProp',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.grpd(0),
      body: compileMatch2({
        scrutinee1: E.ident('m'),
        type1: MType.nat(),
        scrutinee2: E.ident('n'),
        type2: MType.nat(),
        returnTy: E.grpd(0),
        ih1Name: 'ihLe',
        clauses: [
          { pat1: P.zero(), pat2: P.wild(), body: E.unit() },
          { pat1: P.succ('_'), pat2: P.zero(), body: E.empty() },
          {
            pat1: P.succ('_'),
            pat2: P.succ('nPred'),
            body: E.app(E.ident('ihLe'), E.ident('nPred')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'ltProp',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.grpd(0),
      body: E.app('Nat.leProp', E.app('Nat.succ', E.ident('m')), E.ident('n')),
    });
  });

  // `Fin n := Subtype (fun i => Nat.ltProp i n)`
  elabDef(env, {
    name: 'Fin',
    binders: [E.exp('n', E.nat())],
    ty: E.grpd(0),
    body: E.app('Subtype', E.lam([E.exp('i', E.nat())], E.app('Nat.ltProp', E.ident('i'), E.ident('n')))),
  });

  // `Int := Sum Nat Nat` (`ofNat n := inl n`, `negSucc n := inr n`, matching Lean 4 `Init/Prelude.lean`)
  elabDef(env, {
    name: 'Int',
    ty: E.grpd(0),
    body: E.sum(E.nat(), E.nat()),
  });

  env.withNamespace('Int', () => {
    elabDef(env, {
      name: 'ofNat',
      binders: [E.exp('n', E.nat())],
      ty: E.ident('Int'),
      body: buildInlSurface(E.nat(), E.nat(), E.ident('n')),
    });

    elabDef(env, {
      name: 'negSucc',
      binders: [E.exp('n', E.nat())],
      ty: E.ident('Int'),
      body: buildInrSurface(E.nat(), E.nat(), E.ident('n')),
    });

    elabDef(env, {
      name: 'negOfNat',
      binders: [E.exp('n', E.nat())],
      ty: E.ident('Int'),
      body: compileMatch1({
        scrutinee: E.ident('n'),
        scrutineeType: MType.nat(),
        returnTy: E.ident('Int'),
        clauses: [
          { pat: P.zero(), body: E.app('Int.ofNat', E.natLit(0)) },
          { pat: P.succ('k'), body: E.app('Int.negSucc', E.ident('k')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'neg',
      binders: [E.exp('z', E.ident('Int'))],
      ty: E.ident('Int'),
      body: compileMatch1({
        scrutinee: E.ident('z'),
        scrutineeType: MType.sum(E.nat(), E.nat()),
        returnTy: E.ident('Int'),
        clauses: [
          { pat: P.inl('n'), body: E.app('Int.negOfNat', E.ident('n')) },
          { pat: P.inr('n'), body: E.app('Int.ofNat', E.app('Nat.succ', E.ident('n'))) },
        ],
      }),
    });

    elabDef(env, {
      name: 'subNatNat',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.ident('Int'),
      body: compileMatch1({
        scrutinee: E.app('Nat.sub', E.ident('n'), E.ident('m')),
        scrutineeType: MType.nat(),
        returnTy: E.ident('Int'),
        clauses: [
          { pat: P.zero(), body: E.app('Int.ofNat', E.app('Nat.sub', E.ident('m'), E.ident('n'))) },
          { pat: P.succ('k'), body: E.app('Int.negSucc', E.ident('k')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'add',
      binders: [E.exp('a', E.ident('Int')), E.exp('b', E.ident('Int'))],
      ty: E.ident('Int'),
      body: compileMatch2({
        scrutinee1: E.ident('a'),
        type1: MType.sum(E.nat(), E.nat()),
        scrutinee2: E.ident('b'),
        type2: MType.sum(E.nat(), E.nat()),
        returnTy: E.ident('Int'),
        clauses: [
          {
            pat1: P.inl('m'),
            pat2: P.inl('n'),
            body: E.app('Int.ofNat', E.app('Nat.add', E.ident('m'), E.ident('n'))),
          },
          {
            pat1: P.inl('m'),
            pat2: P.inr('n'),
            body: E.app('Int.subNatNat', E.ident('m'), E.app('Nat.succ', E.ident('n'))),
          },
          {
            pat1: P.inr('m'),
            pat2: P.inl('n'),
            body: E.app('Int.subNatNat', E.ident('n'), E.app('Nat.succ', E.ident('m'))),
          },
          {
            pat1: P.inr('m'),
            pat2: P.inr('n'),
            body: E.app(
              'Int.negSucc',
              E.app('Nat.succ', E.app('Nat.add', E.ident('m'), E.ident('n'))),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'sub',
      binders: [E.exp('a', E.ident('Int')), E.exp('b', E.ident('Int'))],
      ty: E.ident('Int'),
      body: E.app('Int.add', E.ident('a'), E.app('Int.neg', E.ident('b'))),
    });

    elabDef(env, {
      name: 'natAbs',
      binders: [E.exp('a', E.ident('Int'))],
      ty: E.nat(),
      body: compileMatch1({
        scrutinee: E.ident('a'),
        scrutineeType: MType.sum(E.nat(), E.nat()),
        returnTy: E.nat(),
        clauses: [
          { pat: P.inl('n'), body: E.ident('n') },
          { pat: P.inr('n'), body: E.app('Nat.succ', E.ident('n')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'beq',
      binders: [E.exp('a', E.ident('Int')), E.exp('b', E.ident('Int'))],
      ty: E.bool(),
      body: compileMatch2({
        scrutinee1: E.ident('a'),
        type1: MType.sum(E.nat(), E.nat()),
        scrutinee2: E.ident('b'),
        type2: MType.sum(E.nat(), E.nat()),
        returnTy: E.bool(),
        clauses: [
          { pat1: P.inl('m'), pat2: P.inl('n'), body: E.app('Nat.beq', E.ident('m'), E.ident('n')) },
          { pat1: P.inl('_'), pat2: P.inr('_'), body: E.boolLit(false) },
          { pat1: P.inr('_'), pat2: P.inl('_'), body: E.boolLit(false) },
          { pat1: P.inr('m'), pat2: P.inr('n'), body: E.app('Nat.beq', E.ident('m'), E.ident('n')) },
        ],
      }),
    });
  });

  // ==========================================================================
  // 5. `Decidable P := Sum (Not P) P` & `ite` / `dite`
  // ==========================================================================

  elabDef(env, {
    name: 'Decidable',
    binders: [E.exp('P', E.grpd(0))],
    ty: E.grpd(0),
    body: E.sum(E.app('Not', E.ident('P')), E.ident('P')),
  });

  env.withNamespace('Decidable', () => {
    elabDef(env, {
      name: 'isFalse',
      binders: [E.imp('P', E.grpd(0)), E.exp('h', E.app('Not', E.ident('P')))],
      ty: E.app('Decidable', E.ident('P')),
      body: buildInlSurface(E.app('Not', E.ident('P')), E.ident('P'), E.ident('h')),
    });

    elabDef(env, {
      name: 'isTrue',
      binders: [E.imp('P', E.grpd(0)), E.exp('h', E.ident('P'))],
      ty: E.app('Decidable', E.ident('P')),
      body: buildInrSurface(E.app('Not', E.ident('P')), E.ident('P'), E.ident('h')),
    });
  });

  // ==========================================================================
  // 6. Core Typeclasses (`Inhabited`, `BEq`, `ReflBEq`, `LawfulBEq`, `DecidableEq`, ...)
  // ==========================================================================

  declareClass(env, {
    name: 'Inhabited',
    params: [E.exp('α', E.grpd(0))],
    fields: [{ name: 'default', ty: E.ident('α') }],
  });

  declareClass(env, {
    name: 'BEq',
    params: [E.exp('α', E.grpd(0))],
    fields: [{ name: 'beq', ty: E.arrow(E.ident('α'), E.ident('α'), E.bool()) }],
  });

  declareClass(env, {
    name: 'ReflBEq',
    params: [E.exp('α', E.grpd(0)), E.inst('instBEq', E.app('BEq', E.ident('α')))],
    fields: [
      {
        name: 'rfl',
        ty: E.pi(
          [E.exp('a', E.ident('α'))],
          E.eq(E.app('BEq.beq', E.ident('a'), E.ident('a')), E.boolLit(true)),
        ),
      },
    ],
  });

  declareClass(env, {
    name: 'LawfulBEq',
    params: [E.exp('α', E.grpd(0)), E.inst('instBEq', E.app('BEq', E.ident('α')))],
    extends: [{ className: 'ReflBEq', ty: E.app('ReflBEq', E.ident('α')) }],
    fields: [
      {
        name: 'eq_of_beq',
        ty: E.pi(
          [E.imp('a', E.ident('α')), E.imp('b', E.ident('α'))],
          E.arrow(
            E.eq(E.app('BEq.beq', E.ident('a'), E.ident('b')), E.boolLit(true)),
            E.eq(E.ident('a'), E.ident('b'), E.ident('α')),
          ),
        ),
      },
    ],
  });

  declareClass(env, {
    name: 'DecidableEq',
    params: [E.exp('α', E.grpd(0))],
    fields: [
      {
        name: 'decEq',
        ty: E.pi(
          [E.exp('a', E.ident('α')), E.exp('b', E.ident('α'))],
          E.app('Decidable', E.eq(E.ident('a'), E.ident('b'), E.ident('α'))),
        ),
      },
    ],
  });

  declareClass(env, {
    name: 'LE',
    params: [E.exp('α', E.grpd(0))],
    fields: [{ name: 'le', ty: E.arrow(E.ident('α'), E.ident('α'), E.grpd(0)) }],
  });

  declareClass(env, {
    name: 'LT',
    params: [E.exp('α', E.grpd(0))],
    fields: [{ name: 'lt', ty: E.arrow(E.ident('α'), E.ident('α'), E.grpd(0)) }],
  });

  declareClass(env, {
    name: 'Append',
    params: [E.exp('α', E.grpd(0))],
    fields: [{ name: 'append', ty: E.arrow(E.ident('α'), E.ident('α'), E.ident('α')) }],
  });

  declareClass(env, {
    name: 'Functor',
    params: [E.exp('F', E.arrow(E.grpd(0), E.grpd(0)))],
    fields: [
      {
        name: 'map',
        ty: E.pi(
          [
            E.imp('α', E.grpd(0)),
            E.imp('β', E.grpd(0)),
            E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
            E.exp('fa', E.app(E.ident('F'), E.ident('α'))),
          ],
          E.app(E.ident('F'), E.ident('β')),
        ),
      },
    ],
  });

  declareClass(env, {
    name: 'Monad',
    params: [E.exp('M', E.arrow(E.grpd(0), E.grpd(0)))],
    extends: [{ className: 'Functor', ty: E.app('Functor', E.ident('M')) }],
    fields: [
      {
        name: 'pure',
        ty: E.pi(
          [E.imp('α', E.grpd(0)), E.exp('a', E.ident('α'))],
          E.app(E.ident('M'), E.ident('α')),
        ),
      },
      {
        name: 'bind',
        ty: E.pi(
          [
            E.imp('α', E.grpd(0)),
            E.imp('β', E.grpd(0)),
            E.exp('ma', E.app(E.ident('M'), E.ident('α'))),
            E.exp('f', E.arrow(E.ident('α'), E.app(E.ident('M'), E.ident('β')))),
          ],
          E.app(E.ident('M'), E.ident('β')),
        ),
      },
    ],
  });

  // ==========================================================================
  // 7. Standard Prelude Typeclass Instances
  // ==========================================================================

  // --- `Inhabited` instances ---
  elabDef(env, {
    name: 'instInhabitedUnit',
    ty: E.app('Inhabited', E.unit()),
    body: E.app('Inhabited.mk', E.tt()),
    isInstance: true,
    instanceClass: 'Inhabited',
  });
  elabDef(env, {
    name: 'instInhabitedBool',
    ty: E.app('Inhabited', E.bool()),
    body: E.app('Inhabited.mk', E.boolLit(false)),
    isInstance: true,
    instanceClass: 'Inhabited',
  });
  elabDef(env, {
    name: 'instInhabitedNat',
    ty: E.app('Inhabited', E.nat()),
    body: E.app('Inhabited.mk', E.natLit(0)),
    isInstance: true,
    instanceClass: 'Inhabited',
  });
  elabDef(env, {
    name: 'instInhabitedInt',
    ty: E.app('Inhabited', E.ident('Int')),
    body: E.app('Inhabited.mk', E.app('Int.ofNat', E.natLit(0))),
    isInstance: true,
    instanceClass: 'Inhabited',
  });
  elabDef(env, {
    name: 'instInhabitedOption',
    binders: [E.imp('α', E.grpd(0))],
    ty: E.app('Inhabited', E.app('Option', E.ident('α'))),
    body: E.app('Inhabited.mk', E.app('Option.none')),
    isInstance: true,
    instanceClass: 'Inhabited',
  });
  elabDef(env, {
    name: 'instInhabitedProd',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.inst('ia', E.app('Inhabited', E.ident('α'))),
      E.inst('ib', E.app('Inhabited', E.ident('β'))),
    ],
    ty: E.app('Inhabited', E.app('Prod', E.ident('α'), E.ident('β'))),
    body: E.app('Inhabited.mk', E.pair(E.ident('Inhabited.default'), E.ident('Inhabited.default'))),
    isInstance: true,
    instanceClass: 'Inhabited',
  });
  elabDef(env, {
    name: 'instInhabitedSumLeft',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.inst('ia', E.app('Inhabited', E.ident('α'))),
    ],
    ty: E.app('Inhabited', E.sum(E.ident('α'), E.ident('β'))),
    body: E.app(
      'Inhabited.mk',
      buildInlSurface(E.ident('α'), E.ident('β'), E.ident('Inhabited.default')),
    ),
    isInstance: true,
    instanceClass: 'Inhabited',
  });

  // --- `BEq` instances ---
  elabDef(env, {
    name: 'instBEqUnit',
    ty: E.app('BEq', E.unit()),
    body: E.app('BEq.mk', E.fn(['_a', '_b'], E.boolLit(true))),
    isInstance: true,
    instanceClass: 'BEq',
  });
  elabDef(env, {
    name: 'instBEqBool',
    ty: E.app('BEq', E.bool()),
    body: E.app('BEq.mk', E.ident('Bool.beq')),
    isInstance: true,
    instanceClass: 'BEq',
  });
  elabDef(env, {
    name: 'instBEqNat',
    ty: E.app('BEq', E.nat()),
    body: E.app('BEq.mk', E.ident('Nat.beq')),
    isInstance: true,
    instanceClass: 'BEq',
  });
  elabDef(env, {
    name: 'instBEqInt',
    ty: E.app('BEq', E.ident('Int')),
    body: E.app('BEq.mk', E.ident('Int.beq')),
    isInstance: true,
    instanceClass: 'BEq',
  });
  elabDef(env, {
    name: 'instBEqOption',
    binders: [E.imp('α', E.grpd(0)), E.inst('eqA', E.app('BEq', E.ident('α')))],
    ty: E.app('BEq', E.app('Option', E.ident('α'))),
    body: E.app(
      'BEq.mk',
      E.lam(
        [
          E.exp('o1', E.app('Option', E.ident('α'))),
          E.exp('o2', E.app('Option', E.ident('α'))),
        ],
        compileMatch2({
          scrutinee1: E.ident('o1'),
          type1: MType.option(E.ident('α')),
          scrutinee2: E.ident('o2'),
          type2: MType.option(E.ident('α')),
          returnTy: E.bool(),
          clauses: [
            { pat1: P.none(), pat2: P.none(), body: E.boolLit(true) },
            { pat1: P.none(), pat2: P.some('_'), body: E.boolLit(false) },
            { pat1: P.some('_'), pat2: P.none(), body: E.boolLit(false) },
            {
              pat1: P.some('a'),
              pat2: P.some('b'),
              body: E.app('BEq.beq', E.ident('a'), E.ident('b')),
            },
          ],
        }),
      ),
    ),
    isInstance: true,
    instanceClass: 'BEq',
  });
  elabDef(env, {
    name: 'instBEqProd',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.inst('eqA', E.app('BEq', E.ident('α'))),
      E.inst('eqB', E.app('BEq', E.ident('β'))),
    ],
    ty: E.app('BEq', E.app('Prod', E.ident('α'), E.ident('β'))),
    body: E.app(
      'BEq.mk',
      E.fn(['p1', 'p2'],
        E.app(
          'Bool.and',
          E.app('BEq.beq', E.proj(E.ident('p1'), 'fst'), E.proj(E.ident('p2'), 'fst')),
          E.app('BEq.beq', E.proj(E.ident('p1'), 'snd'), E.proj(E.ident('p2'), 'snd')),
        ),
      ),
    ),
    isInstance: true,
    instanceClass: 'BEq',
  });
  elabDef(env, {
    name: 'instBEqSum',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.inst('eqA', E.app('BEq', E.ident('α'))),
      E.inst('eqB', E.app('BEq', E.ident('β'))),
    ],
    ty: E.app('BEq', E.sum(E.ident('α'), E.ident('β'))),
    body: E.app(
      'BEq.mk',
      E.lam(
        [
          E.exp('s1', E.sum(E.ident('α'), E.ident('β'))),
          E.exp('s2', E.sum(E.ident('α'), E.ident('β'))),
        ],
        compileMatch2({
          scrutinee1: E.ident('s1'),
          type1: MType.sum(E.ident('α'), E.ident('β')),
          scrutinee2: E.ident('s2'),
          type2: MType.sum(E.ident('α'), E.ident('β')),
          returnTy: E.bool(),
          clauses: [
            { pat1: P.inl('a1'), pat2: P.inl('a2'), body: E.app('BEq.beq', E.ident('a1'), E.ident('a2')) },
            { pat1: P.inl('_'), pat2: P.inr('_'), body: E.boolLit(false) },
            { pat1: P.inr('_'), pat2: P.inl('_'), body: E.boolLit(false) },
            { pat1: P.inr('b1'), pat2: P.inr('b2'), body: E.app('BEq.beq', E.ident('b1'), E.ident('b2')) },
          ],
        }),
      ),
    ),
    isInstance: true,
    instanceClass: 'BEq',
  });
  elabDef(env, {
    name: 'instBEqFin',
    binders: [E.imp('n', E.nat())],
    ty: E.app('BEq', E.app('Fin', E.ident('n'))),
    body: E.app(
      'BEq.mk',
      E.fn(['i', 'j'], E.app('Nat.beq', E.proj(E.ident('i'), 'val'), E.proj(E.ident('j'), 'val'))),
    ),
    isInstance: true,
    instanceClass: 'BEq',
  });

  // --- `LE` & `LT` on `Nat` ---
  elabDef(env, {
    name: 'instLENat',
    ty: E.app('LE', E.nat()),
    body: E.app('LE.mk', E.ident('Nat.leProp')),
    isInstance: true,
    instanceClass: 'LE',
  });
  elabDef(env, {
    name: 'instLTNat',
    ty: E.app('LT', E.nat()),
    body: E.app('LT.mk', E.ident('Nat.ltProp')),
    isInstance: true,
    instanceClass: 'LT',
  });

  // --- `Functor` & `Monad` on `Option` (`Monad Option` auto-provides `Functor Option` via `extends`!) ---
  elabDef(env, {
    name: 'instFunctorOption',
    ty: E.app('Functor', E.ident('Option')),
    body: E.app('Functor.mk', E.explicitRef('Option.map')),
    isInstance: true,
    instanceClass: 'Functor',
  });
  elabDef(env, {
    name: 'instMonadOption',
    ty: E.app('Monad', E.ident('Option')),
    body: E.app('Monad.mk', E.explicitRef('Option.some'), E.explicitRef('Option.bind')),
    isInstance: true,
    instanceClass: 'Monad',
  });

  return env;
}

// Re-export helper type silence
export type { ElabTerm };
