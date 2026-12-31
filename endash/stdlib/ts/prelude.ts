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

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  arrG,
  boolG,
  boolTrue,
  coeG,
  emptyElim,
  emptyG,
  eqAp,
  eqG,
  eqJ,
  eqSym,
  eqTrans,
  fstG,
  grpdU,
  inl,
  inr,
  lamG,
  natElim,
  natG,
  pairG,
  piFunext,
  piG,
  piHapply,
  pushoutG,
  pushoutGlue,
  pushoutInd,
  pushoutInl,
  pushoutInr,
  refl,
  sigmaG,
  sndG,
  succ,
  sumElim,
  sumG,
  trunc0G,
  trunc0In,
  trunc0Ind,
  trunc0IsSet,
  truncG,
  truncIn,
  truncInd,
  truncIsTrunc,
  tt,
  uaG,
  unitG,
  v as varRef,
  wElim,
  wSup,
  wTypeG,
  zero,
} from '../../prebuilt/types/builders';
import { E, ElabTerm } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { installEquivalenceOperations } from './equivalence_api';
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
import { installComputabilityTacticsOnly } from '../../prebuilt/types/cas/computability_realizability';
// Ensure default typeclass synthesizer is registered whenever `prelude` is loaded
import '../../prebuilt/types/elab/typeclass';

export function installPrelude(env: ElabEnv): ElabEnv {
  installEquivalenceOperations(env);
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

  // In the ordinary profile Unit is the outgoing total at true.
  const unitPath = (x: Term) => eqJ(boolG, boolTrue, ['b', 'p'], (b, p) =>
    eqG(unitG, tt, pairG('y', boolG, y => eqG(boolG, boolTrue, y), b, p)),
    refl(unitG, tt), fstG(x), sndG(x));
  elabTheorem(env, {
    name: 'Unit.isProp',
    ty: E.app('IsProp', E.unit()),
    proof: env.globals.ordinary ? E.core(lamG('x', unitG, x => lamG('y', unitG, y =>
      eqTrans(unitG, x, tt, y, unitPath(y), eqSym(unitG, tt, x, unitPath(x)))))) : E.fn(['x', 'y'], E.rfl()),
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

  // Init.Ordinary provides data through integers. In particular no
  // truncation or legacy universe operation is installed in this profile.
  if (env.globals.ordinary) return env;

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

  // ==========================================================================
  // 7. Kernel v2.1.0: Uniform `Nat`-Indexed HoTT Truncation (`IsTruncFromProp`,
  //    `Trunc`, `PropTrunc` / `Merely`), Well-Founded Trees (`WType`), &
  //    Homotopy Coequalizers / Set Quotients (`Coeq`, `SetQuot`) (`0` Axioms)
  // ==========================================================================

  const isTruncCoreBody = lamG('d', natG, (d) =>
    lamG('A', grpdU(0), (A) =>
      appG(
        natElim(
          '_n',
          () => arrG(grpdU(0), grpdU(0)),
          lamG('X', grpdU(0), (X) =>
            piG('x', X, (x) => piG('y', X, (y) => eqG(X, x, y))),
          ),
          ['_k', 'ih'],
          (_k, ih) =>
            lamG('X', grpdU(0), (X) =>
              piG('x', X, (x) => piG('y', X, (y) => appG(ih, eqG(X, x, y)))),
            ),
          d,
        ),
        A,
      ),
    ),
  );

  elabDef(env, {
    name: 'IsTruncFromProp',
    binders: [E.exp('d', E.nat()), E.exp('A', E.grpd(0))],
    ty: E.grpd(0),
    body: E.app(E.core(isTruncCoreBody), E.ident('d'), E.ident('A')),
    transparency: 'reducible',
  });

  elabDef(env, {
    name: 'Trunc',
    binders: [E.exp('d', E.nat()), E.exp('A', E.grpd(0))],
    ty: E.grpd(0),
    body: E.app(
      E.core(lamG('d', natG, (d) => lamG('A', grpdU(0), (A) => truncG(d, A)))),
      E.ident('d'),
      E.ident('A'),
    ),
    transparency: 'reducible',
  });

  env.withNamespace('Trunc', () => {
    elabDef(env, {
      name: 'in',
      binders: [E.exp('d', E.nat()), E.exp('A', E.grpd(0)), E.exp('a', E.ident('A'))],
      ty: E.app('Trunc', E.ident('d'), E.ident('A')),
      body: E.app(
        E.core(
          lamG('d', natG, (d) =>
            lamG('A', grpdU(0), (A) => lamG('a', A, (a) => truncIn(d, A, a))),
          ),
        ),
        E.ident('d'),
        E.ident('A'),
        E.ident('a'),
      ),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'mk',
      binders: [E.imp('d', E.nat()), E.imp('A', E.grpd(0)), E.exp('a', E.ident('A'))],
      ty: E.app('Trunc', E.ident('d'), E.ident('A')),
      body: E.app('Trunc.in', E.ident('d'), E.ident('A'), E.ident('a')),
      transparency: 'reducible',
    });

    elabTheorem(env, {
      name: 'isTrunc',
      binders: [E.exp('d', E.nat()), E.exp('A', E.grpd(0))],
      ty: E.app('IsTruncFromProp', E.ident('d'), E.app('Trunc', E.ident('d'), E.ident('A'))),
      proof: E.app(
        E.core(lamG('d', natG, (d) => lamG('A', grpdU(0), (A) => truncIsTrunc(d, A)))),
        E.ident('d'),
        E.ident('A'),
      ),
    });

    const truncIndCore = lamG('d', natG, (d) =>
      lamG('A', grpdU(0), (A) =>
        lamG('P', arrG(truncG(d, A), grpdU(0)), (P) =>
          lamG(
            'hTrunc',
            piG('u', truncG(d, A), (u) => appG(isTruncCoreBody, d, appG(P, u))),
            (hTrunc) =>
              lamG(
                'inCase',
                piG('x', A, (x) => appG(P, truncIn(d, A, x))),
                (inCase) =>
                  lamG('u', truncG(d, A), (u) =>
                    truncInd(0, d, A, 'z', (z) => appG(P, z), hTrunc, 'x', (x) => appG(inCase, x), u),
                  ),
              ),
          ),
        ),
      ),
    );

    elabDef(env, {
      name: 'ind',
      binders: [
        E.exp('d', E.nat()),
        E.exp('A', E.grpd(0)),
        E.exp('P', E.arrow(E.app('Trunc', E.ident('d'), E.ident('A')), E.grpd(0))),
        E.exp(
          'hTrunc',
          E.pi(
            [E.exp('u', E.app('Trunc', E.ident('d'), E.ident('A')))],
            E.app('IsTruncFromProp', E.ident('d'), E.app(E.ident('P'), E.ident('u'))),
          ),
        ),
        E.exp(
          'inCase',
          E.pi(
            [E.exp('x', E.ident('A'))],
            E.app(E.ident('P'), E.app('Trunc.in', E.ident('d'), E.ident('A'), E.ident('x'))),
          ),
        ),
        E.exp('u', E.app('Trunc', E.ident('d'), E.ident('A'))),
      ],
      ty: E.app(E.ident('P'), E.ident('u')),
      body: E.app(
        E.core(truncIndCore),
        E.ident('d'),
        E.ident('A'),
        E.ident('P'),
        E.ident('hTrunc'),
        E.ident('inCase'),
        E.ident('u'),
      ),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'rec',
      binders: [
        E.exp('d', E.nat()),
        E.exp('A', E.grpd(0)),
        E.exp('B', E.grpd(0)),
        E.exp('hTrunc', E.app('IsTruncFromProp', E.ident('d'), E.ident('B'))),
        E.exp('f', E.arrow(E.ident('A'), E.ident('B'))),
        E.exp('u', E.app('Trunc', E.ident('d'), E.ident('A'))),
      ],
      ty: E.ident('B'),
      body: E.app(
        'Trunc.ind',
        E.ident('d'),
        E.ident('A'),
        E.lam([E.exp('_', E.app('Trunc', E.ident('d'), E.ident('A')))], E.ident('B')),
        E.lam([E.exp('_', E.app('Trunc', E.ident('d'), E.ident('A')))], E.ident('hTrunc')),
        E.ident('f'),
        E.ident('u'),
      ),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'map',
      binders: [
        E.exp('d', E.nat()),
        E.exp('A', E.grpd(0)),
        E.exp('B', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('A'), E.ident('B'))),
        E.exp('u', E.app('Trunc', E.ident('d'), E.ident('A'))),
      ],
      ty: E.app('Trunc', E.ident('d'), E.ident('B')),
      body: E.app(
        'Trunc.rec',
        E.ident('d'),
        E.ident('A'),
        E.app('Trunc', E.ident('d'), E.ident('B')),
        E.app('Trunc.isTrunc', E.ident('d'), E.ident('B')),
        E.lam(
          [E.exp('x', E.ident('A'))],
          E.app('Trunc.in', E.ident('d'), E.ident('B'), E.app(E.ident('f'), E.ident('x'))),
        ),
        E.ident('u'),
      ),
      transparency: 'reducible',
    });

    // Equivalence maps between `Trunc 1 A` and `Trunc0 A` (`0` axioms)
    const oneTerm = succ(zero);
    elabDef(env, {
      name: 'toTrunc0',
      binders: [E.exp('A', E.grpd(0)), E.exp('u', E.app('Trunc', E.natLit(1), E.ident('A')))],
      ty: E.core(trunc0G(varRef({ id: -999999, name: 'unused' }))).tag === 'e-core'
        ? E.app(E.core(lamG('X', grpdU(0), (X) => trunc0G(X))), E.ident('A'))
        : E.grpd(0),
      body: E.app(
        E.core(
          lamG('A', grpdU(0), (A) =>
            lamG('u', truncG(oneTerm, A), (u) =>
              truncInd(
                0,
                oneTerm,
                A,
                '_u',
                () => trunc0G(A),
                lamG('_u', truncG(oneTerm, A), () => trunc0IsSet(A)),
                'x',
                (x) => trunc0In(A, x),
                u,
              ),
            ),
          ),
        ),
        E.ident('A'),
        E.ident('u'),
      ),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'ofTrunc0',
      binders: [
        E.exp(
          'A',
          E.grpd(0),
        ),
        E.exp(
          'v',
          E.app(E.core(lamG('X', grpdU(0), (X) => trunc0G(X))), E.ident('A')),
        ),
      ],
      ty: E.app('Trunc', E.natLit(1), E.ident('A')),
      body: E.app(
        E.core(
          lamG('A', grpdU(0), (A) =>
            lamG('v', trunc0G(A), (v) =>
              trunc0Ind(
                0,
                A,
                '_v',
                () => truncG(oneTerm, A),
                lamG('_v', trunc0G(A), () => truncIsTrunc(oneTerm, A)),
                'x',
                (x) => truncIn(oneTerm, A, x),
                v,
              ),
            ),
          ),
        ),
        E.ident('A'),
        E.ident('v'),
      ),
      transparency: 'reducible',
    });
  });

  // Propositional truncation `PropTrunc A := Trunc 0 A` (alias `Merely`)
  elabDef(env, {
    name: 'PropTrunc',
    binders: [E.exp('A', E.grpd(0))],
    ty: E.grpd(0),
    body: E.app('Trunc', E.natLit(0), E.ident('A')),
    transparency: 'reducible',
  });

  elabDef(env, {
    name: 'Merely',
    binders: [E.exp('A', E.grpd(0))],
    ty: E.grpd(0),
    body: E.app('PropTrunc', E.ident('A')),
    transparency: 'reducible',
  });

  env.withNamespace('PropTrunc', () => {
    elabDef(env, {
      name: 'in',
      binders: [E.exp('A', E.grpd(0)), E.exp('a', E.ident('A'))],
      ty: E.app('PropTrunc', E.ident('A')),
      body: E.app('Trunc.in', E.natLit(0), E.ident('A'), E.ident('a')),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'mk',
      binders: [E.imp('A', E.grpd(0)), E.exp('a', E.ident('A'))],
      ty: E.app('PropTrunc', E.ident('A')),
      body: E.app('Trunc.in', E.natLit(0), E.ident('A'), E.ident('a')),
      transparency: 'reducible',
    });

    elabTheorem(env, {
      name: 'isProp',
      binders: [E.exp('A', E.grpd(0))],
      ty: E.app('IsProp', E.app('PropTrunc', E.ident('A'))),
      proof: E.app('Trunc.isTrunc', E.natLit(0), E.ident('A')),
    });

    elabDef(env, {
      name: 'ind',
      binders: [
        E.exp('A', E.grpd(0)),
        E.exp('P', E.arrow(E.app('PropTrunc', E.ident('A')), E.grpd(0))),
        E.exp(
          'hProp',
          E.pi(
            [E.exp('u', E.app('PropTrunc', E.ident('A')))],
            E.app('IsProp', E.app(E.ident('P'), E.ident('u'))),
          ),
        ),
        E.exp(
          'inCase',
          E.pi(
            [E.exp('x', E.ident('A'))],
            E.app(E.ident('P'), E.app('PropTrunc.in', E.ident('A'), E.ident('x'))),
          ),
        ),
        E.exp('u', E.app('PropTrunc', E.ident('A'))),
      ],
      ty: E.app(E.ident('P'), E.ident('u')),
      body: E.app(
        'Trunc.ind',
        E.natLit(0),
        E.ident('A'),
        E.ident('P'),
        E.ident('hProp'),
        E.ident('inCase'),
        E.ident('u'),
      ),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'rec',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('P', E.grpd(0)),
        E.exp('hProp', E.app('IsProp', E.ident('P'))),
        E.exp('f', E.arrow(E.ident('A'), E.ident('P'))),
        E.exp('u', E.app('PropTrunc', E.ident('A'))),
      ],
      ty: E.ident('P'),
      body: E.app(
        'Trunc.rec',
        E.natLit(0),
        E.ident('A'),
        E.ident('P'),
        E.ident('hProp'),
        E.ident('f'),
        E.ident('u'),
      ),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'map',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('B', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('A'), E.ident('B'))),
        E.exp('u', E.app('PropTrunc', E.ident('A'))),
      ],
      ty: E.app('PropTrunc', E.ident('B')),
      body: E.app('Trunc.map', E.natLit(0), E.ident('A'), E.ident('B'), E.ident('f'), E.ident('u')),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'bind',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('B', E.grpd(0)),
        E.exp('u', E.app('PropTrunc', E.ident('A'))),
        E.exp('f', E.arrow(E.ident('A'), E.app('PropTrunc', E.ident('B')))),
      ],
      ty: E.app('PropTrunc', E.ident('B')),
      body: E.app(
        'PropTrunc.rec',
        E.app('PropTrunc.isProp', E.ident('B')),
        E.ident('f'),
        E.ident('u'),
      ),
      transparency: 'reducible',
    });

    elabTheorem(env, {
      name: 'empty_elim',
      binders: [E.exp('u', E.app('PropTrunc', E.empty()))],
      ty: E.empty(),
      proof: E.app('PropTrunc.rec', E.ident('Empty.isProp'), E.fn(['x'], E.ident('x')), E.ident('u')),
    });
  });

  // Uniform `Nat`-indexed `IsTruncFromProp` closure laws (`0` axioms!)
  // 1. Transport along type equality `A = B`
  const isTruncTransportCore = lamG('d', natG, (d) =>
    lamG('A', grpdU(0), (A) =>
      lamG('B', grpdU(0), (B) =>
        lamG('p', eqG(grpdU(0), A, B), (p) =>
          lamG('h', appG(isTruncCoreBody, d, A), (h) =>
            coeG(
              0,
              appG(isTruncCoreBody, d, A),
              appG(isTruncCoreBody, d, B),
              eqAp(grpdU(0), grpdU(0), lamG('X', grpdU(0), (X) => appG(isTruncCoreBody, d, X)), A, B, p),
              h,
            ),
          ),
        ),
      ),
    ),
  );

  elabTheorem(env, {
    name: 'IsTruncFromProp.transport_eq',
    binders: [
      E.exp('d', E.nat()),
      E.exp('A', E.grpd(0)),
      E.exp('B', E.grpd(0)),
      E.exp('p', E.eq(E.ident('A'), E.ident('B'), E.grpd(0))),
      E.exp('h', E.app('IsTruncFromProp', E.ident('d'), E.ident('A'))),
    ],
    ty: E.app('IsTruncFromProp', E.ident('d'), E.ident('B')),
    proof: E.app(
      E.core(isTruncTransportCore),
      E.ident('d'),
      E.ident('A'),
      E.ident('B'),
      E.ident('p'),
      E.ident('h'),
    ),
  });

  // 2. Monotone upward step `IsTruncFromProp d A -> IsTruncFromProp (d + 1) A`
  const propIsSetCore = lamG('A', grpdU(0), (A) =>
    lamG('hProp', piG('x', A, (x) => piG('y', A, (y) => eqG(A, x, y))), (hProp) =>
      lamG('x', A, (x) => {
        const nu = (z: import('../../prebuilt/types/ast').Term) => appG(hProp, x, z);
        const cap = (z: import('../../prebuilt/types/ast').Term) => eqTrans(A, x, x, z, nu(z), eqSym(A, x, x, nu(x)));
        const leftInv = (
          u: import('../../prebuilt/types/ast').Term,
          v: import('../../prebuilt/types/ast').Term,
          r: import('../../prebuilt/types/ast').Term,
        ) =>
          eqJ(
            A,
            u,
            ['w2', 'rw'],
            (w2, rw) =>
              eqG(eqG(A, w2, w2), eqTrans(A, w2, u, w2, rw, eqSym(A, u, w2, rw)), refl(A, w2)),
            refl(eqG(A, u, u), refl(A, u)),
            v,
            r,
          );
        const capId = (z: import('../../prebuilt/types/ast').Term, q: import('../../prebuilt/types/ast').Term) =>
          eqJ(
            A,
            x,
            ['w', 'qw'],
            (w, qw) => eqG(eqG(A, x, w), cap(w), qw),
            leftInv(x, x, nu(x)),
            z,
            q,
          );
        return lamG('y', A, (y) =>
          lamG('p', eqG(A, x, y), (p) =>
            lamG('q', eqG(A, x, y), (q) =>
              eqTrans(
                eqG(A, x, y),
                p,
                cap(y),
                q,
                capId(y, q),
                eqSym(eqG(A, x, y), cap(y), p, capId(y, p)),
              ),
            ),
          ),
        );
      }),
    ),
  );

  const isTruncSuccCore = lamG('d', natG, (d) =>
    natElim(
      'n',
      (n) =>
        piG('X', grpdU(0), (X) =>
          arrG(appG(isTruncCoreBody, n, X), appG(isTruncCoreBody, succ(n), X)),
        ),
      propIsSetCore,
      ['k', 'ih'],
      (k, ih) =>
        lamG('X', grpdU(0), (X) =>
          lamG('h', appG(isTruncCoreBody, succ(k), X), (h) =>
            lamG('x', X, (x) =>
              lamG('y', X, (y) => appG(ih, eqG(X, x, y), appG(h, x, y))),
            ),
          ),
        ),
      d,
    ),
  );

  elabTheorem(env, {
    name: 'IsTruncFromProp.succ',
    binders: [
      E.exp('d', E.nat()),
      E.exp('A', E.grpd(0)),
      E.exp('h', E.app('IsTruncFromProp', E.ident('d'), E.ident('A'))),
    ],
    ty: E.app('IsTruncFromProp', E.app('Nat.succ', E.ident('d')), E.ident('A')),
    proof: E.app(E.core(isTruncSuccCore), E.ident('d'), E.ident('A'), E.ident('h')),
  });

  // 3. `IsTruncFromProp d Unit` for all `d : Nat`
  const isTruncUnitCore = lamG('d', natG, (d) =>
    natElim(
      'n',
      (n) => appG(isTruncCoreBody, n, unitG),
      lamG('x', unitG, (x) => lamG('y', unitG, (y) => refl(unitG, x).tag === 'refl' ? refl(unitG, tt) : refl(unitG, y))),
      ['k', 'ih'],
      (k, ih) =>
        lamG('x', unitG, (x) =>
          lamG('y', unitG, (y) => {
            const eqUU = eqG(unitG, x, y);
            const toFn = lamG('_p', eqUU, () => tt);
            const fromFn = lamG('_u', unitG, () => refl(unitG, tt));
            const retr = lamG('_u', unitG, () => refl(unitG, tt));
            const sect = lamG('p', eqUU, (p) =>
              eqJ(
                unitG,
                x,
                ['z', 'pz'],
                (z, pz) => eqG(eqG(unitG, x, z), refl(unitG, tt), pz),
                refl(eqG(unitG, x, x), refl(unitG, tt)),
                y,
                p,
              ),
            );
            const uaEq = uaG(0, unitG, eqUU, fromFn, toFn, retr, sect);
            return appG(isTruncTransportCore, k, unitG, eqUU, uaEq, ih);
          }),
        ),
      d,
    ),
  );

  elabTheorem(env, {
    name: 'IsTruncFromProp.unit',
    binders: [E.exp('d', E.nat())],
    ty: E.app('IsTruncFromProp', E.ident('d'), E.unit()),
    proof: E.app(E.core(isTruncUnitCore), E.ident('d')),
  });

  // 4. `IsTruncFromProp.pi`: dependent product closure for all `d : Nat` via `ua` + `pi-funext`
  const isTruncPiCore = lamG('d', natG, (d) =>
    natElim(
      'n',
      (n) =>
        piG('A', grpdU(0), (A) =>
          piG('B', arrG(A, grpdU(0)), (B) =>
            arrG(
              piG('x', A, (x) => appG(isTruncCoreBody, n, appG(B, x))),
              appG(isTruncCoreBody, n, piG('x', A, (x) => appG(B, x))),
            ),
          ),
        ),
      lamG('A', grpdU(0), (A) =>
        lamG('B', arrG(A, grpdU(0)), (B) =>
          lamG('hB', piG('x', A, (x) => appG(isTruncCoreBody, zero, appG(B, x))), (hB) => {
            const piAB = piG('x', A, (x) => appG(B, x));
            return lamG('f', piAB, (f) =>
              lamG('g', piAB, (g) =>
                piFunext('x', A, (x) => appG(B, x), f, g, lamG('x', A, (x) => appG(hB, x, appG(f, x), appG(g, x)))),
              ),
            );
          }),
        ),
      ),
      ['k', 'ih'],
      (k, ih) =>
        lamG('A', grpdU(0), (A) =>
          lamG('B', arrG(A, grpdU(0)), (B) =>
            lamG('hB', piG('x', A, (x) => appG(isTruncCoreBody, succ(k), appG(B, x))), (hB) => {
              const piAB = piG('x', A, (x) => appG(B, x));
              return lamG('f', piAB, (f) =>
                lamG('g', piAB, (g) => {
                  const homTy = piG('x', A, (x) => eqG(appG(B, x), appG(f, x), appG(g, x)));
                  const eqFG = eqG(piAB, f, g);
                  const toFn = lamG('h', homTy, (h) => piFunext('x', A, (x) => appG(B, x), f, g, h));
                  const fromFn = lamG('p', eqFG, (p) =>
                    lamG('x', A, (x) => piHapply('x', A, (x2) => appG(B, x2), f, g, p, x)),
                  );
                  const retr = lamG('h', homTy, (h) => refl(homTy, h));
                  const sect = lamG('p', eqFG, (p) =>
                    eqJ(
                      piAB,
                      f,
                      ['g2', 'p2'],
                      (g2, p2) =>
                        eqG(
                          eqG(piAB, f, g2),
                          piFunext(
                            'x',
                            A,
                            (x) => appG(B, x),
                            f,
                            g2,
                            lamG('x', A, (x) => piHapply('x', A, (x2) => appG(B, x2), f, g2, p2, x)),
                          ),
                          p2,
                        ),
                      refl(eqG(piAB, f, f), refl(piAB, f)),
                      g,
                      p,
                    ),
                  );
                  const uaPath = uaG(0, homTy, eqFG, toFn, fromFn, retr, sect);
                  const homTrunc = appG(
                    ih,
                    A,
                    lamG('x', A, (x) => eqG(appG(B, x), appG(f, x), appG(g, x))),
                    lamG('x', A, (x) => appG(hB, x, appG(f, x), appG(g, x))),
                  );
                  return appG(isTruncTransportCore, k, homTy, eqFG, uaPath, homTrunc);
                }),
              );
            }),
          ),
        ),
      d,
    ),
  );

  elabTheorem(env, {
    name: 'IsTruncFromProp.pi',
    binders: [
      E.exp('d', E.nat()),
      E.exp('A', E.grpd(0)),
      E.exp('B', E.arrow(E.ident('A'), E.grpd(0))),
      E.exp(
        'hB',
        E.pi([E.exp('x', E.ident('A'))], E.app('IsTruncFromProp', E.ident('d'), E.app(E.ident('B'), E.ident('x')))),
      ),
    ],
    ty: E.app(
      'IsTruncFromProp',
      E.ident('d'),
      E.pi([E.exp('x', E.ident('A'))], E.app(E.ident('B'), E.ident('x'))),
    ),
    proof: E.app(E.core(isTruncPiCore), E.ident('d'), E.ident('A'), E.ident('B'), E.ident('hB')),
  });

  // 5. `IsTruncFromProp.sigma`: dependent sum closure for all `d : Nat`
  const sigmaPathCodeOf = (
    A: import('../../prebuilt/types/ast').Term,
    B: import('../../prebuilt/types/ast').Term,
    u: import('../../prebuilt/types/ast').Term,
    v: import('../../prebuilt/types/ast').Term,
  ): import('../../prebuilt/types/ast').Term =>
    sigmaG('p', eqG(A, fstG(u), fstG(v)), (p) =>
      eqG(
        appG(B, fstG(v)),
        coeG(
          0,
          appG(B, fstG(u)),
          appG(B, fstG(v)),
          eqAp(A, grpdU(0), B, fstG(u), fstG(v), p),
          sndG(u),
        ),
        sndG(v),
      ),
    );

  const sigmaPathDecodeOf = (
    A: import('../../prebuilt/types/ast').Term,
    B: import('../../prebuilt/types/ast').Term,
    u: import('../../prebuilt/types/ast').Term,
    v: import('../../prebuilt/types/ast').Term,
    pq: import('../../prebuilt/types/ast').Term,
  ): import('../../prebuilt/types/ast').Term => {
    const Sig = sigmaG('x', A, (x) => appG(B, x));
    const stepOnP = eqJ(
      A,
      fstG(u),
      ['x2', 'p2'],
      (x2, p2) =>
        piG('y2', appG(B, x2), (y2) =>
          arrG(
            eqG(
              appG(B, x2),
              coeG(0, appG(B, fstG(u)), appG(B, x2), eqAp(A, grpdU(0), B, fstG(u), x2, p2), sndG(u)),
              y2,
            ),
            eqG(Sig, u, pairG('x', A, (x) => appG(B, x), x2, y2)),
          ),
        ),
      lamG('y2', appG(B, fstG(u)), (y2) =>
        lamG('q2', eqG(appG(B, fstG(u)), sndG(u), y2), (q2) =>
          eqJ(
            appG(B, fstG(u)),
            sndG(u),
            ['z2', '_qz'],
            (z2) => eqG(Sig, u, pairG('x', A, (x) => appG(B, x), fstG(u), z2)),
            refl(Sig, u),
            y2,
            q2,
          ),
        ),
      ),
      fstG(v),
      fstG(pq),
    );
    return appG(stepOnP, sndG(v), sndG(pq));
  };

  const sigmaPathEncodeOf = (
    A: import('../../prebuilt/types/ast').Term,
    B: import('../../prebuilt/types/ast').Term,
    u: import('../../prebuilt/types/ast').Term,
    v: import('../../prebuilt/types/ast').Term,
    e: import('../../prebuilt/types/ast').Term,
  ): import('../../prebuilt/types/ast').Term => {
    const Sig = sigmaG('x', A, (x) => appG(B, x));
    return eqJ(
      Sig,
      u,
      ['z', '_ez'],
      (z) => sigmaPathCodeOf(A, B, u, z),
      pairG(
        'p',
        eqG(A, fstG(u), fstG(u)),
        (p) =>
          eqG(
            appG(B, fstG(u)),
            coeG(0, appG(B, fstG(u)), appG(B, fstG(u)), eqAp(A, grpdU(0), B, fstG(u), fstG(u), p), sndG(u)),
            sndG(u),
          ),
        refl(A, fstG(u)),
        refl(appG(B, fstG(u)), sndG(u)),
      ),
      v,
      e,
    );
  };

  const isTruncSigmaCore = lamG('d', natG, (d) =>
    natElim(
      'n',
      (n) =>
        piG('A', grpdU(0), (A) =>
          piG('B', arrG(A, grpdU(0)), (B) =>
            arrG(
              appG(isTruncCoreBody, n, A),
              arrG(
                piG('x', A, (x) => appG(isTruncCoreBody, n, appG(B, x))),
                appG(isTruncCoreBody, n, sigmaG('x', A, (x) => appG(B, x))),
              ),
            ),
          ),
        ),
      lamG('A', grpdU(0), (A) =>
        lamG('B', arrG(A, grpdU(0)), (B) =>
          lamG('hA', appG(isTruncCoreBody, zero, A), (hA) =>
            lamG('hB', piG('x', A, (x) => appG(isTruncCoreBody, zero, appG(B, x))), (hB) => {
              const Sig = sigmaG('x', A, (x) => appG(B, x));
              return lamG('u', Sig, (u) =>
                lamG('v', Sig, (v) => {
                  const pBase = appG(hA, fstG(u), fstG(v));
                  const transportedU2 = coeG(
                    0,
                    appG(B, fstG(u)),
                    appG(B, fstG(v)),
                    eqAp(A, grpdU(0), B, fstG(u), fstG(v), pBase),
                    sndG(u),
                  );
                  const qFib = appG(hB, fstG(v), transportedU2, sndG(v));
                  const pq = pairG(
                    'p',
                    eqG(A, fstG(u), fstG(v)),
                    (p) =>
                      eqG(
                        appG(B, fstG(v)),
                        coeG(0, appG(B, fstG(u)), appG(B, fstG(v)), eqAp(A, grpdU(0), B, fstG(u), fstG(v), p), sndG(u)),
                        sndG(v),
                      ),
                    pBase,
                    qFib,
                  );
                  return sigmaPathDecodeOf(A, B, u, v, pq);
                }),
              );
            }),
          ),
        ),
      ),
      ['k', 'ih'],
      (k, ih) =>
        lamG('A', grpdU(0), (A) =>
          lamG('B', arrG(A, grpdU(0)), (B) =>
            lamG('hA', appG(isTruncCoreBody, succ(k), A), (hA) =>
              lamG('hB', piG('x', A, (x) => appG(isTruncCoreBody, succ(k), appG(B, x))), (hB) => {
                const Sig = sigmaG('x', A, (x) => appG(B, x));
                return lamG('u', Sig, (u) =>
                  lamG('v', Sig, (v) => {
                    const codeTy = sigmaPathCodeOf(A, B, u, v);
                    const eqUV = eqG(Sig, u, v);
                    const toFn = lamG('pq', codeTy, (pq) => sigmaPathDecodeOf(A, B, u, v, pq));
                    const fromFn = lamG('e', eqUV, (e) => sigmaPathEncodeOf(A, B, u, v, e));
                    const sect = lamG('e', eqUV, (e) =>
                      eqJ(
                        Sig,
                        u,
                        ['z', 'ez'],
                        (z, ez) =>
                          eqG(
                            eqG(Sig, u, z),
                            sigmaPathDecodeOf(A, B, u, z, sigmaPathEncodeOf(A, B, u, z, ez)),
                            ez,
                          ),
                        refl(eqG(Sig, u, u), refl(Sig, u)),
                        v,
                        e,
                      ),
                    );
                    const retr = lamG('pq', codeTy, (pq) => {
                      const stepP = eqJ(
                        A,
                        fstG(u),
                        ['x2', 'p2'],
                        (x2, p2) =>
                          piG('y2', appG(B, x2), (y2) =>
                            piG(
                              'q2',
                              eqG(
                                appG(B, x2),
                                coeG(0, appG(B, fstG(u)), appG(B, x2), eqAp(A, grpdU(0), B, fstG(u), x2, p2), sndG(u)),
                                y2,
                              ),
                              (q2) => {
                                const v2 = pairG('x', A, (x) => appG(B, x), x2, y2);
                                const pq2 = pairG(
                                  'p',
                                  eqG(A, fstG(u), x2),
                                  (p) =>
                                    eqG(
                                      appG(B, x2),
                                      coeG(0, appG(B, fstG(u)), appG(B, x2), eqAp(A, grpdU(0), B, fstG(u), x2, p), sndG(u)),
                                      y2,
                                    ),
                                  p2,
                                  q2,
                                );
                                return eqG(
                                  sigmaPathCodeOf(A, B, u, v2),
                                  sigmaPathEncodeOf(A, B, u, v2, sigmaPathDecodeOf(A, B, u, v2, pq2)),
                                  pq2,
                                );
                              },
                            ),
                          ),
                        lamG('y2', appG(B, fstG(u)), (y2) =>
                          lamG('q2', eqG(appG(B, fstG(u)), sndG(u), y2), (q2) =>
                            eqJ(
                              appG(B, fstG(u)),
                              sndG(u),
                              ['z2', 'qz'],
                              (z2, qz) => {
                                const vz = pairG('x', A, (x) => appG(B, x), fstG(u), z2);
                                const pqz = pairG(
                                  'p',
                                  eqG(A, fstG(u), fstG(u)),
                                  (p) =>
                                    eqG(
                                      appG(B, fstG(u)),
                                      coeG(0, appG(B, fstG(u)), appG(B, fstG(u)), eqAp(A, grpdU(0), B, fstG(u), fstG(u), p), sndG(u)),
                                      z2,
                                    ),
                                  refl(A, fstG(u)),
                                  qz,
                                );
                                return eqG(
                                  sigmaPathCodeOf(A, B, u, vz),
                                  sigmaPathEncodeOf(A, B, u, vz, sigmaPathDecodeOf(A, B, u, vz, pqz)),
                                  pqz,
                                );
                              },
                              refl(
                                sigmaPathCodeOf(A, B, u, u),
                                pairG(
                                  'p',
                                  eqG(A, fstG(u), fstG(u)),
                                  (p) =>
                                    eqG(
                                      appG(B, fstG(u)),
                                      coeG(0, appG(B, fstG(u)), appG(B, fstG(u)), eqAp(A, grpdU(0), B, fstG(u), fstG(u), p), sndG(u)),
                                      sndG(u),
                                    ),
                                  refl(A, fstG(u)),
                                  refl(appG(B, fstG(u)), sndG(u)),
                                ),
                              ),
                              y2,
                              q2,
                            ),
                          ),
                        ),
                        fstG(v),
                        fstG(pq),
                      );
                      return appG(stepP, sndG(v), sndG(pq));
                    });
                    const uaCode = uaG(0, codeTy, eqUV, toFn, fromFn, retr, sect);
                    const codeTrunc = appG(
                      ih,
                      eqG(A, fstG(u), fstG(v)),
                      lamG('p', eqG(A, fstG(u), fstG(v)), (p) =>
                        eqG(
                          appG(B, fstG(v)),
                          coeG(0, appG(B, fstG(u)), appG(B, fstG(v)), eqAp(A, grpdU(0), B, fstG(u), fstG(v), p), sndG(u)),
                          sndG(v),
                        ),
                      ),
                      appG(hA, fstG(u), fstG(v)),
                      lamG('p', eqG(A, fstG(u), fstG(v)), (p) =>
                        appG(
                          hB,
                          fstG(v),
                          coeG(0, appG(B, fstG(u)), appG(B, fstG(v)), eqAp(A, grpdU(0), B, fstG(u), fstG(v), p), sndG(u)),
                          sndG(v),
                        ),
                      ),
                    );
                    return appG(isTruncTransportCore, k, codeTy, eqUV, uaCode, codeTrunc);
                  }),
                );
              }),
            ),
          ),
        ),
      d,
    ),
  );

  elabTheorem(env, {
    name: 'IsTruncFromProp.sigma',
    binders: [
      E.exp('d', E.nat()),
      E.exp('A', E.grpd(0)),
      E.exp('B', E.arrow(E.ident('A'), E.grpd(0))),
      E.exp('hA', E.app('IsTruncFromProp', E.ident('d'), E.ident('A'))),
      E.exp(
        'hB',
        E.pi([E.exp('x', E.ident('A'))], E.app('IsTruncFromProp', E.ident('d'), E.app(E.ident('B'), E.ident('x')))),
      ),
    ],
    ty: E.app(
      'IsTruncFromProp',
      E.ident('d'),
      E.sigma('x', E.ident('A'), E.app(E.ident('B'), E.ident('x'))),
    ),
    proof: E.app(
      E.core(isTruncSigmaCore),
      E.ident('d'),
      E.ident('A'),
      E.ident('B'),
      E.ident('hA'),
      E.ident('hB'),
    ),
  });

  // Martin-Löf Well-Founded Trees `WType (A : Type) (B : A -> Type) : Type`
  elabDef(env, {
    name: 'WType',
    binders: [E.exp('A', E.grpd(0)), E.exp('B', E.arrow(E.ident('A'), E.grpd(0)))],
    ty: E.grpd(0),
    body: E.app(
      E.core(
        lamG('A', grpdU(0), (A) =>
          lamG('B', arrG(A, grpdU(0)), (B) => wTypeG('a', A, (a) => appG(B, a))),
        ),
      ),
      E.ident('A'),
      E.ident('B'),
    ),
    transparency: 'reducible',
  });

  env.withNamespace('WType', () => {
    elabDef(env, {
      name: 'sup',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('B', E.arrow(E.ident('A'), E.grpd(0))),
        E.exp('a', E.ident('A')),
        E.exp('f', E.arrow(E.app(E.ident('B'), E.ident('a')), E.app('WType', E.ident('A'), E.ident('B')))),
      ],
      ty: E.app('WType', E.ident('A'), E.ident('B')),
      body: E.app(
        E.core(
          lamG('A', grpdU(0), (A) =>
            lamG('B', arrG(A, grpdU(0)), (B) =>
              lamG('a', A, (a) =>
                lamG('f', arrG(appG(B, a), wTypeG('x', A, (x) => appG(B, x))), (f) =>
                  wSup('x', A, (x) => appG(B, x), a, f),
                ),
              ),
            ),
          ),
        ),
        E.ident('A'),
        E.ident('B'),
        E.ident('a'),
        E.ident('f'),
      ),
      transparency: 'reducible',
    });

    const wElimCore = lamG('A', grpdU(0), (A) =>
      lamG('B', arrG(A, grpdU(0)), (B) => {
        const W = wTypeG('x', A, (x) => appG(B, x));
        return lamG('P', arrG(W, grpdU(0)), (P) =>
          lamG(
            'step',
            piG('a', A, (a) =>
              piG('f', arrG(appG(B, a), W), (f) =>
                arrG(
                  piG('b', appG(B, a), (b) => appG(P, appG(f, b))),
                  appG(P, wSup('x', A, (x) => appG(B, x), a, f)),
                ),
              ),
            ),
            (step) =>
              lamG('w', W, (w) =>
                wElim(
                  0,
                  'x',
                  A,
                  (x) => appG(B, x),
                  'z',
                  (z) => appG(P, z),
                  ['a', 'f', 'ih'],
                  (a, f, ih) => appG(step, a, f, ih),
                  w,
                ),
              ),
          ),
        );
      }),
    );

    elabDef(env, {
      name: 'rec',
      binders: [
        E.exp('A', E.grpd(0)),
        E.exp('B', E.arrow(E.ident('A'), E.grpd(0))),
        E.exp('P', E.arrow(E.app('WType', E.ident('A'), E.ident('B')), E.grpd(0))),
        E.exp(
          'step',
          E.pi(
            [
              E.exp('a', E.ident('A')),
              E.exp('f', E.arrow(E.app(E.ident('B'), E.ident('a')), E.app('WType', E.ident('A'), E.ident('B')))),
              E.exp(
                'ih',
                E.pi(
                  [E.exp('b', E.app(E.ident('B'), E.ident('a')))],
                  E.app(E.ident('P'), E.app(E.ident('f'), E.ident('b'))),
                ),
              ),
            ],
            E.app(E.ident('P'), E.app('WType.sup', E.ident('a'), E.ident('f'))),
          ),
        ),
        E.exp('w', E.app('WType', E.ident('A'), E.ident('B'))),
      ],
      ty: E.app(E.ident('P'), E.ident('w')),
      body: E.app(E.core(wElimCore), E.ident('A'), E.ident('B'), E.ident('P'), E.ident('step'), E.ident('w')),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'node',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('B', E.arrow(E.ident('A'), E.grpd(0))),
        E.exp('w', E.app('WType', E.ident('A'), E.ident('B'))),
      ],
      ty: E.ident('A'),
      body: E.app(
        'WType.rec',
        E.ident('A'),
        E.ident('B'),
        E.lam([E.exp('_', E.app('WType', E.ident('A'), E.ident('B')))], E.ident('A')),
        E.lam(
          [
            E.exp('a', E.ident('A')),
            E.exp('_f', E.arrow(E.app(E.ident('B'), E.ident('a')), E.app('WType', E.ident('A'), E.ident('B')))),
            E.exp('_ih', E.arrow(E.app(E.ident('B'), E.ident('a')), E.ident('A'))),
          ],
          E.ident('a'),
        ),
        E.ident('w'),
      ),
      transparency: 'reducible',
    });

    elabDef(env, {
      name: 'subtrees',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('B', E.arrow(E.ident('A'), E.grpd(0))),
        E.exp('w', E.app('WType', E.ident('A'), E.ident('B'))),
      ],
      ty: E.arrow(
        E.app(E.ident('B'), E.app('WType.node', E.ident('w'))),
        E.app('WType', E.ident('A'), E.ident('B')),
      ),
      body: E.app(
        'WType.rec',
        E.ident('A'),
        E.ident('B'),
        E.lam(
          [E.exp('u', E.app('WType', E.ident('A'), E.ident('B')))],
          E.arrow(
            E.app(E.ident('B'), E.app('WType.node', E.ident('u'))),
            E.app('WType', E.ident('A'), E.ident('B')),
          ),
        ),
        E.lam(
          [
            E.exp('a', E.ident('A')),
            E.exp('f', E.arrow(E.app(E.ident('B'), E.ident('a')), E.app('WType', E.ident('A'), E.ident('B')))),
            E.exp(
              '_ih',
              E.pi(
                [E.exp('b', E.app(E.ident('B'), E.ident('a')))],
                E.arrow(
                  E.app(E.ident('B'), E.app('WType.node', E.app(E.ident('f'), E.ident('b')))),
                  E.app('WType', E.ident('A'), E.ident('B')),
                ),
              ),
            ),
          ],
          E.ident('f'),
        ),
        E.ident('w'),
      ),
      transparency: 'reducible',
    });
  });

  // Homotopy Coequalizer `Coeq (C A : Type) (f g : C -> A) : Type` & Set Quotient `SetQuot`
  const coeqCoreOf = (
    C: import('../../prebuilt/types/ast').Term,
    A: import('../../prebuilt/types/ast').Term,
    f: import('../../prebuilt/types/ast').Term,
    g: import('../../prebuilt/types/ast').Term,
  ) => {
    const span = sumG(C, A);
    const lMap = lamG('s', span, (s) => sumElim(C, A, '_s', () => A, 'c', (c) => appG(f, c), 'a', (a) => a, s));
    const rMap = lamG('s', span, (s) => sumElim(C, A, '_s', () => A, 'c', (c) => appG(g, c), 'a', (a) => a, s));
    return { span, lMap, rMap, ty: pushoutG(A, A, span, lMap, rMap) };
  };

  elabDef(env, {
    name: 'Coeq',
    binders: [
      E.exp('C', E.grpd(0)),
      E.exp('A', E.grpd(0)),
      E.exp('f', E.arrow(E.ident('C'), E.ident('A'))),
      E.exp('g', E.arrow(E.ident('C'), E.ident('A'))),
    ],
    ty: E.grpd(0),
    body: E.app(
      E.core(
        lamG('C', grpdU(0), (C) =>
          lamG('A', grpdU(0), (A) =>
            lamG('f', arrG(C, A), (f) => lamG('g', arrG(C, A), (g) => coeqCoreOf(C, A, f, g).ty)),
          ),
        ),
      ),
      E.ident('C'),
      E.ident('A'),
      E.ident('f'),
      E.ident('g'),
    ),
    transparency: 'reducible',
  });

  env.withNamespace('Coeq', () => {
    elabDef(env, {
      name: 'in',
      binders: [
        E.imp('C', E.grpd(0)),
        E.imp('A', E.grpd(0)),
        E.imp('f', E.arrow(E.ident('C'), E.ident('A'))),
        E.imp('g', E.arrow(E.ident('C'), E.ident('A'))),
        E.exp('a', E.ident('A')),
      ],
      ty: E.app('Coeq', E.ident('C'), E.ident('A'), E.ident('f'), E.ident('g')),
      body: E.app(
        E.core(
          lamG('C', grpdU(0), (C) =>
            lamG('A', grpdU(0), (A) =>
              lamG('f', arrG(C, A), (f) =>
                lamG('g', arrG(C, A), (g) =>
                  lamG('a', A, (a) => {
                    const c = coeqCoreOf(C, A, f, g);
                    return pushoutInl(A, A, c.span, c.lMap, c.rMap, a);
                  }),
                ),
              ),
            ),
          ),
        ),
        E.ident('C'),
        E.ident('A'),
        E.ident('f'),
        E.ident('g'),
        E.ident('a'),
      ),
      transparency: 'reducible',
    });

    elabTheorem(env, {
      name: 'glue',
      binders: [
        E.imp('C', E.grpd(0)),
        E.imp('A', E.grpd(0)),
        E.imp('f', E.arrow(E.ident('C'), E.ident('A'))),
        E.imp('g', E.arrow(E.ident('C'), E.ident('A'))),
        E.exp('c', E.ident('C')),
      ],
      ty: E.eq(
        E.app(E.explicitRef('Coeq.in'), E.ident('C'), E.ident('A'), E.ident('f'), E.ident('g'), E.app(E.ident('f'), E.ident('c'))),
        E.app(E.explicitRef('Coeq.in'), E.ident('C'), E.ident('A'), E.ident('f'), E.ident('g'), E.app(E.ident('g'), E.ident('c'))),
        E.app('Coeq', E.ident('C'), E.ident('A'), E.ident('f'), E.ident('g')),
      ),
      proof: E.app(
        E.core(
          lamG('C', grpdU(0), (C) =>
            lamG('A', grpdU(0), (A) =>
              lamG('f', arrG(C, A), (f) =>
                lamG('g', arrG(C, A), (g) =>
                  lamG('x', C, (x) => {
                    const co = coeqCoreOf(C, A, f, g);
                    const gLeft = pushoutGlue(A, A, co.span, co.lMap, co.rMap, inl(C, A, x));
                    const gRight = pushoutGlue(A, A, co.span, co.lMap, co.rMap, inr(C, A, appG(g, x)));
                    return eqTrans(
                      co.ty,
                      pushoutInl(A, A, co.span, co.lMap, co.rMap, appG(f, x)),
                      pushoutInr(A, A, co.span, co.lMap, co.rMap, appG(g, x)),
                      pushoutInl(A, A, co.span, co.lMap, co.rMap, appG(g, x)),
                      eqSym(
                        co.ty,
                        pushoutInl(A, A, co.span, co.lMap, co.rMap, appG(g, x)),
                        pushoutInr(A, A, co.span, co.lMap, co.rMap, appG(g, x)),
                        gRight,
                      ),
                      gLeft,
                    );
                  }),
                ),
              ),
            ),
          ),
        ),
        E.ident('C'),
        E.ident('A'),
        E.ident('f'),
        E.ident('g'),
        E.ident('c'),
      ),
    });
  });

  // Set Quotient `SetQuot (A : Type) (R : A -> A -> Type) : Type := Trunc 1 (Coeq (Σ x y, R x y) A fst snd)`
  elabDef(env, {
    name: 'SetQuot',
    binders: [
      E.exp('A', E.grpd(0)),
      E.exp('R', E.arrow(E.ident('A'), E.arrow(E.ident('A'), E.grpd(0)))),
    ],
    ty: E.grpd(0),
    body: E.app(
      'Trunc',
      E.natLit(1),
      E.app(
        'Coeq',
        E.sigma(
          'x',
          E.ident('A'),
          E.sigma('y', E.ident('A'), E.app(E.ident('R'), E.ident('x'), E.ident('y'))),
        ),
        E.ident('A'),
        E.lam(
          [
            E.exp(
              't',
              E.sigma(
                'x',
                E.ident('A'),
                E.sigma('y', E.ident('A'), E.app(E.ident('R'), E.ident('x'), E.ident('y'))),
              ),
            ),
          ],
          E.proj(E.ident('t'), 'fst'),
        ),
        E.lam(
          [
            E.exp(
              't',
              E.sigma(
                'x',
                E.ident('A'),
                E.sigma('y', E.ident('A'), E.app(E.ident('R'), E.ident('x'), E.ident('y'))),
              ),
            ),
          ],
          E.proj(E.proj(E.ident('t'), 'snd'), 'fst'),
        ),
      ),
    ),
    transparency: 'reducible',
  });

  env.withNamespace('SetQuot', () => {
    elabDef(env, {
      name: 'mk',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('R', E.arrow(E.ident('A'), E.arrow(E.ident('A'), E.grpd(0)))),
        E.exp('a', E.ident('A')),
      ],
      ty: E.app('SetQuot', E.ident('A'), E.ident('R')),
      body: E.app(
        'Trunc.in',
        E.natLit(1),
        E.hole(),
        E.app('Coeq.in', E.ident('a')),
      ),
      transparency: 'reducible',
    });

    elabTheorem(env, {
      name: 'isSet',
      binders: [
        E.exp('A', E.grpd(0)),
        E.exp('R', E.arrow(E.ident('A'), E.arrow(E.ident('A'), E.grpd(0)))),
      ],
      ty: E.app('IsSetGrpd', E.app('SetQuot', E.ident('A'), E.ident('R'))),
      proof: E.app('Trunc.isTrunc', E.natLit(1), E.hole()),
    });

    elabTheorem(env, {
      name: 'sound',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('R', E.arrow(E.ident('A'), E.arrow(E.ident('A'), E.grpd(0)))),
        E.imp('a', E.ident('A')),
        E.imp('b', E.ident('A')),
        E.exp('r', E.app(E.ident('R'), E.ident('a'), E.ident('b'))),
      ],
      ty: E.eq(
        E.app(E.explicitRef('SetQuot.mk'), E.ident('A'), E.ident('R'), E.ident('a')),
        E.app(E.explicitRef('SetQuot.mk'), E.ident('A'), E.ident('R'), E.ident('b')),
        E.app('SetQuot', E.ident('A'), E.ident('R')),
      ),
      proof: E.app(
        E.core(
          lamG('A', grpdU(0), (A) =>
            lamG('R', arrG(A, arrG(A, grpdU(0))), (R) =>
              lamG('a', A, (a) =>
                lamG('b', A, (b) =>
                  lamG('r', appG(R, a, b), (r) => {
                    const relTot = sigmaG('x', A, (x) => sigmaG('y', A, (y) => appG(R, x, y)));
                    const fstMap = lamG('t', relTot, (t) => fstG(t));
                    const sndMap = lamG('t', relTot, (t) => fstG(sndG(t)));
                    const co = coeqCoreOf(relTot, A, fstMap, sndMap);
                    const triple = pairG(
                      'x',
                      A,
                      (x) => sigmaG('y', A, (y) => appG(R, x, y)),
                      a,
                      pairG('y', A, (y) => appG(R, a, y), b, r),
                    );
                    const gLeft = pushoutGlue(A, A, co.span, co.lMap, co.rMap, inl(relTot, A, triple));
                    const gRight = pushoutGlue(A, A, co.span, co.lMap, co.rMap, inr(relTot, A, b));
                    const coGlue = eqTrans(
                      co.ty,
                      pushoutInl(A, A, co.span, co.lMap, co.rMap, a),
                      pushoutInr(A, A, co.span, co.lMap, co.rMap, b),
                      pushoutInl(A, A, co.span, co.lMap, co.rMap, b),
                      eqSym(
                        co.ty,
                        pushoutInl(A, A, co.span, co.lMap, co.rMap, b),
                        pushoutInr(A, A, co.span, co.lMap, co.rMap, b),
                        gRight,
                      ),
                      gLeft,
                    );
                    return eqAp(
                      co.ty,
                      truncG(succ(zero), co.ty),
                      lamG('q', co.ty, (q) => truncIn(succ(zero), co.ty, q)),
                      pushoutInl(A, A, co.span, co.lMap, co.rMap, a),
                      pushoutInl(A, A, co.span, co.lMap, co.rMap, b),
                      coGlue,
                    );
                  }),
                ),
              ),
            ),
          ),
        ),
        E.ident('A'),
        E.ident('R'),
        E.ident('a'),
        E.ident('b'),
        E.ident('r'),
      ),
    });

    const setQuotRecCore = lamG('A', grpdU(0), (A) =>
      lamG('R', arrG(A, arrG(A, grpdU(0))), (R) =>
        lamG('B', grpdU(0), (B) =>
          lamG('hSetB', appG(isTruncCoreBody, succ(zero), B), (hSetB) =>
            lamG('f', arrG(A, B), (f) =>
              lamG(
                'hResp',
                piG('x', A, (x) =>
                  piG('y', A, (y) => arrG(appG(R, x, y), eqG(B, appG(f, x), appG(f, y)))),
                ),
                (hResp) => {
                  const relTot = sigmaG('x', A, (x) => sigmaG('y', A, (y) => appG(R, x, y)));
                  const fstMap = lamG('t', relTot, (t) => fstG(t));
                  const sndMap = lamG('t', relTot, (t) => fstG(sndG(t)));
                  const co = coeqCoreOf(relTot, A, fstMap, sndMap);
                  const sqTy = truncG(succ(zero), co.ty);
                  return lamG('q', sqTy, (q) =>
                    truncInd(
                      0,
                      succ(zero),
                      co.ty,
                      '_q',
                      () => B,
                      lamG('_q', sqTy, () => hSetB),
                      'c',
                      (c) =>
                        pushoutInd(
                          0,
                          A,
                          A,
                          co.span,
                          co.lMap,
                          co.rMap,
                          '_c',
                          () => B,
                          'a1',
                          (a1) => appG(f, a1),
                          'a2',
                          (a2) => appG(f, a2),
                          's',
                          (s) =>
                            sumElim(
                              relTot,
                              A,
                              's0',
                              (s0) =>
                                eqG(
                                  B,
                                  coeG(
                                    0,
                                    B,
                                    B,
                                    eqAp(
                                      co.ty,
                                      grpdU(0),
                                      lamG('_z', co.ty, () => B),
                                      pushoutInl(A, A, co.span, co.lMap, co.rMap, appG(co.lMap, s0)),
                                      pushoutInr(A, A, co.span, co.lMap, co.rMap, appG(co.rMap, s0)),
                                      pushoutGlue(A, A, co.span, co.lMap, co.rMap, s0),
                                    ),
                                    appG(f, appG(co.lMap, s0)),
                                  ),
                                  appG(f, appG(co.rMap, s0)),
                                ),
                              't',
                              (t) => appG(hResp, fstG(t), fstG(sndG(t)), sndG(sndG(t))),
                              'a',
                              (a) => refl(B, appG(f, a)),
                              s,
                            ),
                          c,
                        ),
                      q,
                    ),
                  );
                },
              ),
            ),
          ),
        ),
      ),
    );

    elabDef(env, {
      name: 'rec',
      binders: [
        E.imp('A', E.grpd(0)),
        E.imp('R', E.arrow(E.ident('A'), E.arrow(E.ident('A'), E.grpd(0)))),
        E.imp('B', E.grpd(0)),
        E.exp('hSetB', E.app('IsSetGrpd', E.ident('B'))),
        E.exp('f', E.arrow(E.ident('A'), E.ident('B'))),
        E.exp(
          'hResp',
          E.pi(
            [
              E.exp('x', E.ident('A')),
              E.exp('y', E.ident('A')),
              E.exp('r', E.app(E.ident('R'), E.ident('x'), E.ident('y'))),
            ],
            E.eq(E.app(E.ident('f'), E.ident('x')), E.app(E.ident('f'), E.ident('y')), E.ident('B')),
          ),
        ),
        E.exp('q', E.app('SetQuot', E.ident('A'), E.ident('R'))),
      ],
      ty: E.ident('B'),
      body: E.app(
        E.core(setQuotRecCore),
        E.ident('A'),
        E.ident('R'),
        E.ident('B'),
        E.ident('hSetB'),
        E.ident('f'),
        E.ident('hResp'),
        E.ident('q'),
      ),
      transparency: 'reducible',
    });
  });

  installComputabilityTacticsOnly(env);
  return env;
}

// Re-export helper type silence
export type { ElabTerm };
