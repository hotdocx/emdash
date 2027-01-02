/**
 * Core `Bool`, `Nat`, `Option`, `Sum`, `Prod`, `Int` & `Fin` Lemmas (`nat_lemmas.ts`).
 *
 * Proves the foundational `@[simp]` rewrite base, order properties, and
 * `[ReflBEq]` / `[LawfulBEq]` / `[DecidableEq]` instances via `elabTacticTheorem`
 * (`T.*`), every single one re-verified by the trusted kernel (`declareTheorem`).
 */

import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  MType,
  P,
  buildInlSurface,
  buildInrSurface,
  compileMatch1,
  compileMatch2,
} from '../../prebuilt/types/elab/match';
import { T, elabTacticTheorem } from '../../prebuilt/types/elab/tactics';

export function installNatLemmas(env: ElabEnv): ElabEnv {
  // ==========================================================================
  // 1. `Bool` `@[simp]` Lemmas, `LawfulBEq Bool`, & `DecidableEq Bool`
  // ==========================================================================

  env.withNamespace('Bool', () => {
    elabTacticTheorem(env, {
      name: 'not_not',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.not', E.app('Bool.not', E.ident('b'))), E.ident('b')),
      proof: T.cases('b', { false: T.rfl(), true: T.rfl() }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'and_true',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.and', E.ident('b'), E.boolLit(true)), E.ident('b')),
      proof: T.cases('b', { false: T.rfl(), true: T.rfl() }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'true_and',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.and', E.boolLit(true), E.ident('b')), E.ident('b')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'and_false',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.and', E.ident('b'), E.boolLit(false)), E.boolLit(false)),
      proof: T.cases('b', { false: T.rfl(), true: T.rfl() }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'false_and',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.and', E.boolLit(false), E.ident('b')), E.boolLit(false)),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'or_false',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.or', E.ident('b'), E.boolLit(false)), E.ident('b')),
      proof: T.cases('b', { false: T.rfl(), true: T.rfl() }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'false_or',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.or', E.boolLit(false), E.ident('b')), E.ident('b')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'or_true',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.or', E.ident('b'), E.boolLit(true)), E.boolLit(true)),
      proof: T.cases('b', { false: T.rfl(), true: T.rfl() }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'true_or',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.or', E.boolLit(true), E.ident('b')), E.boolLit(true)),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'and_eq_true_left',
      binders: [E.imp('a', E.bool()), E.imp('b', E.bool())],
      ty: E.arrow(
        E.eq(E.app('Bool.and', E.ident('a'), E.ident('b')), E.boolLit(true)),
        E.eq(E.ident('a'), E.boolLit(true)),
      ),
      proof: [
        T.intro('h'),
        T.cases('a', {
          false: T.contradiction(),
          true: T.rfl(),
        }),
      ],
    });

    elabTacticTheorem(env, {
      name: 'and_eq_true_right',
      binders: [E.imp('a', E.bool()), E.imp('b', E.bool())],
      ty: E.arrow(
        E.eq(E.app('Bool.and', E.ident('a'), E.ident('b')), E.boolLit(true)),
        E.eq(E.ident('b'), E.boolLit(true)),
      ),
      proof: [
        T.intro('h'),
        T.cases('a', {
          false: T.contradiction(),
          true: T.assumption(),
        }),
      ],
    });

    elabTacticTheorem(env, {
      name: 'beq_refl',
      binders: [E.exp('b', E.bool())],
      ty: E.eq(E.app('Bool.beq', E.ident('b'), E.ident('b')), E.boolLit(true)),
      proof: T.cases('b', { false: T.rfl(), true: T.rfl() }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'eq_of_beq',
      binders: [E.imp('a', E.bool()), E.imp('b', E.bool())],
      ty: E.arrow(
        E.eq(E.app('Bool.beq', E.ident('a'), E.ident('b')), E.boolLit(true)),
        E.eq(E.ident('a'), E.ident('b')),
      ),
      proof: [
        T.intro('h'),
        T.cases('a', {
          false: T.cases('b', { false: T.rfl(), true: T.contradiction() }),
          true: T.cases('b', { false: T.contradiction(), true: T.rfl() }),
        }),
      ],
    });

    elabTacticTheorem(env, {
      name: 'false_ne_true',
      ty: E.app('Not', E.eq(E.boolLit(false), E.boolLit(true))),
      proof: [T.intro('h'), T.contradiction()],
    });

    elabTacticTheorem(env, {
      name: 'true_ne_false',
      ty: E.app('Not', E.eq(E.boolLit(true), E.boolLit(false))),
      proof: [T.intro('h'), T.contradiction()],
    });

    elabDef(env, {
      name: 'decEq',
      binders: [E.exp('a', E.bool()), E.exp('b', E.bool())],
      ty: E.app('Decidable', E.eq(E.ident('a'), E.ident('b'))),
      body: compileMatch2({
        scrutinee1: E.ident('a'),
        type1: MType.bool(),
        scrutinee2: E.ident('b'),
        type2: MType.bool(),
        returnTy: (x, y) => E.app('Decidable', E.eq(x, y, E.bool())),
        clauses: [
          { pat1: P.bool(false), pat2: P.bool(false), body: E.app('Decidable.isTrue', E.rfl()) },
          {
            pat1: P.bool(false),
            pat2: P.bool(true),
            body: E.app('Decidable.isFalse', E.ident('Bool.false_ne_true')),
          },
          {
            pat1: P.bool(true),
            pat2: P.bool(false),
            body: E.app('Decidable.isFalse', E.ident('Bool.true_ne_false')),
          },
          { pat1: P.bool(true), pat2: P.bool(true), body: E.app('Decidable.isTrue', E.rfl()) },
        ],
      }),
    });
  });

  elabDef(env, {
    name: 'instReflBEqBool',
    ty: E.app('ReflBEq', E.bool()),
    body: E.app('ReflBEq.mk', E.ident('Bool.beq_refl')),
    isInstance: true,
    instanceClass: 'ReflBEq',
  });
  elabDef(env, {
    name: 'instLawfulBEqBool',
    ty: E.app('LawfulBEq', E.bool()),
    body: E.app('LawfulBEq.mk', E.explicitRef('Bool.eq_of_beq')),
    isInstance: true,
    instanceClass: 'LawfulBEq',
  });
  elabDef(env, {
    name: 'instDecidableEqUnit',
    ty: E.app('DecidableEq', E.unit()),
    body: E.app('DecidableEq.mk', E.fn(['_a', '_b'], E.app('Decidable.isTrue',
      E.app('Unit.isProp', E.ident('_a'), E.ident('_b'))))),
    isInstance: true,
    instanceClass: 'DecidableEq',
  });
  elabDef(env, {
    name: 'instDecidableEqBool',
    ty: E.app('DecidableEq', E.bool()),
    body: E.app('DecidableEq.mk', E.ident('Bool.decEq')),
    isInstance: true,
    instanceClass: 'DecidableEq',
  });

  // ==========================================================================
  // 2. `Nat` Arithmetic, Order, `LawfulBEq Nat`, & `DecidableEq Nat`
  // ==========================================================================

  env.withNamespace('Nat', () => {
    elabTacticTheorem(env, {
      name: 'zero_add',
      binders: [E.exp('n', E.nat())],
      ty: E.eq(E.app('Nat.add', E.natLit(0), E.ident('n')), E.ident('n')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'succ_add',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.eq(
        E.app('Nat.add', E.app('Nat.succ', E.ident('m')), E.ident('n')),
        E.app('Nat.succ', E.app('Nat.add', E.ident('m'), E.ident('n'))),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'add_zero',
      binders: [E.exp('n', E.nat())],
      ty: E.eq(E.app('Nat.add', E.ident('n'), E.natLit(0)), E.ident('n')),
      proof: T.induction('n', {
        zero: T.rfl(),
        succ: (_k, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'add_succ',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.eq(
        E.app('Nat.add', E.ident('m'), E.app('Nat.succ', E.ident('n'))),
        E.app('Nat.succ', E.app('Nat.add', E.ident('m'), E.ident('n'))),
      ),
      proof: T.induction('m', {
        zero: T.rfl(),
        succ: (_k, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'add_assoc',
      binders: [E.exp('a', E.nat()), E.exp('b', E.nat()), E.exp('c', E.nat())],
      ty: E.eq(
        E.app('Nat.add', E.app('Nat.add', E.ident('a'), E.ident('b')), E.ident('c')),
        E.app('Nat.add', E.ident('a'), E.app('Nat.add', E.ident('b'), E.ident('c'))),
      ),
      proof: T.induction('a', {
        zero: T.rfl(),
        succ: (_k, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'add_comm',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.eq(E.app('Nat.add', E.ident('m'), E.ident('n')), E.app('Nat.add', E.ident('n'), E.ident('m'))),
      proof: T.induction('m', {
        zero: T.simp(),
        succ: (_k, ih) => T.simp([ih]),
      }),
    });

    elabTacticTheorem(env, {
      name: 'sub_zero',
      binders: [E.exp('n', E.nat())],
      ty: E.eq(E.app('Nat.sub', E.ident('n'), E.natLit(0)), E.ident('n')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'zero_sub',
      binders: [E.exp('n', E.nat())],
      ty: E.eq(E.app('Nat.sub', E.natLit(0), E.ident('n')), E.natLit(0)),
      proof: T.cases('n', {
        zero: T.rfl(),
        succ: () => T.rfl(),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'succ_sub_succ',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.eq(
        E.app('Nat.sub', E.app('Nat.succ', E.ident('m')), E.app('Nat.succ', E.ident('n'))),
        E.app('Nat.sub', E.ident('m'), E.ident('n')),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'zero_ne_succ',
      binders: [E.exp('n', E.nat())],
      ty: E.app('Not', E.eq(E.natLit(0), E.app('Nat.succ', E.ident('n')))),
      proof: [T.intro('h'), T.contradiction()],
    });

    elabTacticTheorem(env, {
      name: 'succ_ne_zero',
      binders: [E.exp('n', E.nat())],
      ty: E.app('Not', E.eq(E.app('Nat.succ', E.ident('n')), E.natLit(0))),
      proof: [T.intro('h'), T.contradiction()],
    });

    elabTacticTheorem(env, {
      name: 'succ_inj',
      binders: [E.imp('m', E.nat()), E.imp('n', E.nat())],
      ty: E.arrow(
        E.eq(E.app('Nat.succ', E.ident('m')), E.app('Nat.succ', E.ident('n'))),
        E.eq(E.ident('m'), E.ident('n')),
      ),
      proof: [T.intro('h'), T.injection('h', ['hm']), T.exact('hm')],
    });

    // Order properties on `Nat.leProp`
    elabTacticTheorem(env, {
      name: 'zero_le',
      binders: [E.exp('n', E.nat())],
      ty: E.app('Nat.leProp', E.natLit(0), E.ident('n')),
      proof: T.exact(E.tt()),
    });

    elabTacticTheorem(env, {
      name: 'le_refl',
      binders: [E.exp('n', E.nat())],
      ty: E.app('Nat.leProp', E.ident('n'), E.ident('n')),
      proof: T.induction('n', {
        zero: T.exact(E.tt()),
        succ: (_k, ih) => T.exact(ih),
      }),
    });

    elabTacticTheorem(env, {
      name: 'le_step',
      binders: [E.imp('m', E.nat()), E.imp('n', E.nat())],
      ty: E.arrow(
        E.app('Nat.leProp', E.ident('m'), E.ident('n')),
        E.app('Nat.leProp', E.ident('m'), E.app('Nat.succ', E.ident('n'))),
      ),
      proof: T.induction('m', {
        generalizing: ['n'],
        zero: [T.intro('_'), T.exact(E.tt())],
        succ: (_m1, ih) =>
          T.cases('n', {
            zero: [T.intro('h'), T.contradiction()],
            succ: (n1) => [T.intro('h'), T.exact(E.app(ih, E.impArg(E.ident(n1)), E.ident('h')))],
          }),
      }),
    });

    elabTacticTheorem(env, {
      name: 'le_trans',
      binders: [E.imp('a', E.nat()), E.imp('b', E.nat()), E.imp('c', E.nat())],
      ty: E.arrow(
        E.app('Nat.leProp', E.ident('a'), E.ident('b')),
        E.app('Nat.leProp', E.ident('b'), E.ident('c')),
        E.app('Nat.leProp', E.ident('a'), E.ident('c')),
      ),
      proof: T.induction('a', {
        generalizing: ['b', 'c'],
        zero: [T.intros('_h1', '_h2'), T.exact(E.tt())],
        succ: (_a1, ih) =>
          T.cases('b', {
            zero: [T.intros('h1', '_h2'), T.contradiction()],
            succ: (b1) =>
              T.cases('c', {
                zero: [T.intros('_h1', 'h2'), T.contradiction()],
                succ: (c1) => [
                  T.intros('h1', 'h2'),
                  T.exact(
                    E.app(ih, E.impArg(E.ident(b1)), E.impArg(E.ident(c1)), E.ident('h1'), E.ident('h2')),
                  ),
                ],
              }),
          }),
      }),
    });

    elabTacticTheorem(env, {
      name: 'succ_le_succ',
      binders: [E.imp('m', E.nat()), E.imp('n', E.nat())],
      ty: E.arrow(
        E.app('Nat.leProp', E.ident('m'), E.ident('n')),
        E.app('Nat.leProp', E.app('Nat.succ', E.ident('m')), E.app('Nat.succ', E.ident('n'))),
      ),
      proof: [T.intro('h'), T.exact('h')],
    });

    elabTacticTheorem(env, {
      name: 'leProp_isProp',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.app('IsProp', E.app('Nat.leProp', E.ident('m'), E.ident('n'))),
      proof: T.induction('m', {
        generalizing: ['n'],
        zero: T.exact('Unit.isProp'),
        succ: (_m1, ih) =>
          T.cases('n', {
            zero: [T.intros('x', 'y'), T.contradiction()],
            succ: (n1) => T.exact(E.app(ih, E.ident(n1))),
          }),
      }),
    });

    // Boolean equality reflection on `Nat`
    elabTacticTheorem(env, {
      name: 'beq_refl',
      binders: [E.exp('n', E.nat())],
      ty: E.eq(E.app('Nat.beq', E.ident('n'), E.ident('n')), E.boolLit(true)),
      proof: T.induction('n', {
        zero: T.rfl(),
        succ: (_k, ih) => T.exact(ih),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'eq_of_beq',
      binders: [E.imp('m', E.nat()), E.imp('n', E.nat())],
      ty: E.arrow(
        E.eq(E.app('Nat.beq', E.ident('m'), E.ident('n')), E.boolLit(true)),
        E.eq(E.ident('m'), E.ident('n')),
      ),
      proof: T.induction('m', {
        generalizing: ['n'],
        zero: T.cases('n', {
          zero: [T.intro('_'), T.rfl()],
          succ: () => [T.intro('h'), T.contradiction()],
        }),
        succ: (_m1, ih) =>
          T.cases('n', {
            zero: [T.intro('h'), T.contradiction()],
            succ: (n1) => [
              T.intro('h'),
              T.congrArg('Nat.succ'),
              T.exact(E.app(ih, E.impArg(E.ident(n1)), E.ident('h'))),
            ],
          }),
      }),
    });

    // Constructive `Nat.decEq : Π (m n : Nat), Decidable (m = n)`
    elabDef(env, {
      name: 'decEq',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.app('Decidable', E.eq(E.ident('m'), E.ident('n'))),
      body: compileMatch2({
        scrutinee1: E.ident('m'),
        type1: MType.nat(),
        scrutinee2: E.ident('n'),
        type2: MType.nat(),
        returnTy: (x, y) => E.app('Decidable', E.eq(x, y, E.nat())),
        ih1Name: 'ihDec',
        clauses: [
          { pat1: P.zero(), pat2: P.zero(), body: E.app('Decidable.isTrue', E.rfl()) },
          {
            pat1: P.zero(),
            pat2: P.succ('k'),
            body: E.app('Decidable.isFalse', E.app('Nat.zero_ne_succ', E.ident('k'))),
          },
          {
            pat1: P.succ('k'),
            pat2: P.zero(),
            body: E.app('Decidable.isFalse', E.app('Nat.succ_ne_zero', E.ident('k'))),
          },
          {
            pat1: P.succ('m1'),
            pat2: P.succ('n1'),
            body: compileMatch1({
              scrutinee: E.app(E.ident('ihDec'), E.ident('n1')),
              scrutineeType: MType.sum(
                E.app('Not', E.eq(E.ident('m1'), E.ident('n1'), E.nat())),
                E.eq(E.ident('m1'), E.ident('n1'), E.nat()),
              ),
              returnTy: E.app(
                'Decidable',
                E.eq(E.app('Nat.succ', E.ident('m1')), E.app('Nat.succ', E.ident('n1')), E.nat()),
              ),
              clauses: [
                {
                  pat: P.inl('hne'),
                  body: E.app(
                    'Decidable.isFalse',
                    E.fn(['hs'], E.app(E.ident('hne'), E.app('Nat.succ_inj', E.ident('hs')))),
                  ),
                },
                {
                  pat: P.inr('heq'),
                  body: E.app('Decidable.isTrue', E.app('congrArg', E.ident('Nat.succ'), E.ident('heq'))),
                },
              ],
            }),
          },
        ],
      }),
    });
  });

  // `Fin.ext` via `Subtype.ext` + `Nat.leProp_isProp`
  env.withNamespace('Fin', () => {
    elabTacticTheorem(env, {
      name: 'ext',
      binders: [
        E.imp('n', E.nat()),
        E.imp('i', E.app('Fin', E.ident('n'))),
        E.imp('j', E.app('Fin', E.ident('n'))),
        E.exp('h', E.eq(E.proj(E.ident('i'), 'val'), E.proj(E.ident('j'), 'val'))),
      ],
      ty: E.eq(E.ident('i'), E.ident('j')),
      proof: T.exact(
        E.app(
          'Subtype.ext',
          E.fn(['x'], E.app('Nat.leProp_isProp', E.app('Nat.succ', E.ident('x')), E.ident('n'))),
          E.ident('h'),
        ),
      ),
    });
  });

  elabDef(env, {
    name: 'instReflBEqNat',
    ty: E.app('ReflBEq', E.nat()),
    body: E.app('ReflBEq.mk', E.ident('Nat.beq_refl')),
    isInstance: true,
    instanceClass: 'ReflBEq',
  });
  elabDef(env, {
    name: 'instLawfulBEqNat',
    ty: E.app('LawfulBEq', E.nat()),
    body: E.app('LawfulBEq.mk', E.explicitRef('Nat.eq_of_beq')),
    isInstance: true,
    instanceClass: 'LawfulBEq',
  });
  elabDef(env, {
    name: 'instDecidableEqNat',
    ty: E.app('DecidableEq', E.nat()),
    body: E.app('DecidableEq.mk', E.ident('Nat.decEq')),
    isInstance: true,
    instanceClass: 'DecidableEq',
  });

  // ==========================================================================
  // 3. `Sum`, `Option`, `Int`, & `Prod` Lemmas & `DecidableEq` Instances
  // ==========================================================================

  env.withNamespace('Sum', () => {
    elabDef(env, {
      name: 'inl',
      binders: [E.imp('α', E.grpd(0)), E.imp('β', E.grpd(0)), E.exp('a', E.ident('α'))],
      ty: E.sum(E.ident('α'), E.ident('β')),
      body: buildInlSurface(E.ident('α'), E.ident('β'), E.ident('a')),
    });

    elabDef(env, {
      name: 'inr',
      binders: [E.imp('α', E.grpd(0)), E.imp('β', E.grpd(0)), E.exp('b', E.ident('β'))],
      ty: E.sum(E.ident('α'), E.ident('β')),
      body: buildInrSurface(E.ident('α'), E.ident('β'), E.ident('b')),
    });

    elabTacticTheorem(env, {
      name: 'inl_ne_inr',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('a', E.ident('α')),
        E.exp('b', E.ident('β')),
      ],
      ty: E.app(
        'Not',
        E.eq(
          E.app('Sum.inl', E.ident('a')),
          E.app('Sum.inr', E.ident('b')),
          E.sum(E.ident('α'), E.ident('β')),
        ),
      ),
      proof: [T.intro('h'), T.contradiction()],
    });

    elabTacticTheorem(env, {
      name: 'inr_ne_inl',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('b', E.ident('β')),
        E.exp('a', E.ident('α')),
      ],
      ty: E.app(
        'Not',
        E.eq(
          E.app('Sum.inr', E.ident('b')),
          E.app('Sum.inl', E.ident('a')),
          E.sum(E.ident('α'), E.ident('β')),
        ),
      ),
      proof: [T.intro('h'), T.contradiction()],
    });

    elabTacticTheorem(env, {
      name: 'inl_inj',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.imp('a1', E.ident('α')),
        E.imp('a2', E.ident('α')),
      ],
      ty: E.arrow(
        E.eq(
          E.app('Sum.inl', E.ident('a1')),
          E.app('Sum.inl', E.ident('a2')),
          E.sum(E.ident('α'), E.ident('β')),
        ),
        E.eq(E.ident('a1'), E.ident('a2')),
      ),
      proof: [T.intro('h'), T.injection('h', ['ha']), T.exact('ha')],
    });

    elabTacticTheorem(env, {
      name: 'inr_inj',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.imp('b1', E.ident('β')),
        E.imp('b2', E.ident('β')),
      ],
      ty: E.arrow(
        E.eq(
          E.app('Sum.inr', E.ident('b1')),
          E.app('Sum.inr', E.ident('b2')),
          E.sum(E.ident('α'), E.ident('β')),
        ),
        E.eq(E.ident('b1'), E.ident('b2')),
      ),
      proof: [T.intro('h'), T.injection('h', ['hb']), T.exact('hb')],
    });

    elabDef(env, {
      name: 'decEq',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.inst('da', E.app('DecidableEq', E.ident('α'))),
        E.inst('db', E.app('DecidableEq', E.ident('β'))),
        E.exp('s1', E.sum(E.ident('α'), E.ident('β'))),
        E.exp('s2', E.sum(E.ident('α'), E.ident('β'))),
      ],
      ty: E.app('Decidable', E.eq(E.ident('s1'), E.ident('s2'))),
      body: compileMatch2({
        scrutinee1: E.ident('s1'),
        type1: MType.sum(E.ident('α'), E.ident('β')),
        scrutinee2: E.ident('s2'),
        type2: MType.sum(E.ident('α'), E.ident('β')),
        returnTy: (x, y) => E.app('Decidable', E.eq(x, y, E.sum(E.ident('α'), E.ident('β')))),
        clauses: [
          {
            pat1: P.inl('a1'),
            pat2: P.inl('a2'),
            body: compileMatch1({
              scrutinee: E.app('DecidableEq.decEq', E.ident('a1'), E.ident('a2')),
              scrutineeType: MType.sum(
                E.app('Not', E.eq(E.ident('a1'), E.ident('a2'))),
                E.eq(E.ident('a1'), E.ident('a2')),
              ),
              returnTy: E.app(
                'Decidable',
                E.eq(
                  E.app('Sum.inl', E.ident('a1')),
                  E.app('Sum.inl', E.ident('a2')),
                  E.sum(E.ident('α'), E.ident('β')),
                ),
              ),
              clauses: [
                {
                  pat: P.inl('hne'),
                  body: E.app(
                    'Decidable.isFalse',
                    E.fn(['hs'], E.app(E.ident('hne'), E.app('Sum.inl_inj', E.ident('hs')))),
                  ),
                },
                {
                  pat: P.inr('heq'),
                  body: E.app(
                    'Decidable.isTrue',
                    E.app(
                      'congrArg',
                      E.fn(['x'], E.ann(E.app('Sum.inl', E.ident('x')), E.sum(E.ident('α'), E.ident('β')))),
                      E.ident('heq'),
                    ),
                  ),
                },
              ],
            }),
          },
          {
            pat1: P.inl('a1'),
            pat2: P.inr('b2'),
            body: E.app('Decidable.isFalse', E.app('Sum.inl_ne_inr', E.ident('a1'), E.ident('b2'))),
          },
          {
            pat1: P.inr('b1'),
            pat2: P.inl('a2'),
            body: E.app('Decidable.isFalse', E.app('Sum.inr_ne_inl', E.ident('b1'), E.ident('a2'))),
          },
          {
            pat1: P.inr('b1'),
            pat2: P.inr('b2'),
            body: compileMatch1({
              scrutinee: E.app('DecidableEq.decEq', E.ident('b1'), E.ident('b2')),
              scrutineeType: MType.sum(
                E.app('Not', E.eq(E.ident('b1'), E.ident('b2'))),
                E.eq(E.ident('b1'), E.ident('b2')),
              ),
              returnTy: E.app(
                'Decidable',
                E.eq(
                  E.app('Sum.inr', E.ident('b1')),
                  E.app('Sum.inr', E.ident('b2')),
                  E.sum(E.ident('α'), E.ident('β')),
                ),
              ),
              clauses: [
                {
                  pat: P.inl('hne'),
                  body: E.app(
                    'Decidable.isFalse',
                    E.fn(['hs'], E.app(E.ident('hne'), E.app('Sum.inr_inj', E.ident('hs')))),
                  ),
                },
                {
                  pat: P.inr('heq'),
                  body: E.app(
                    'Decidable.isTrue',
                    E.app(
                      'congrArg',
                      E.fn(['y'], E.ann(E.app('Sum.inr', E.ident('y')), E.sum(E.ident('α'), E.ident('β')))),
                      E.ident('heq'),
                    ),
                  ),
                },
              ],
            }),
          },
        ],
      }),
    });
  });

  elabDef(env, {
    name: 'instDecidableEqSum',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.inst('da', E.app('DecidableEq', E.ident('α'))),
      E.inst('db', E.app('DecidableEq', E.ident('β'))),
    ],
    ty: E.app('DecidableEq', E.sum(E.ident('α'), E.ident('β'))),
    body: E.app('DecidableEq.mk', E.ident('Sum.decEq')),
    isInstance: true,
    instanceClass: 'DecidableEq',
  });

  // `Option α := Sum Unit α` and `Int := Sum Nat Nat` get `DecidableEq` right from `Sum.decEq`!
  elabDef(env, {
    name: 'instDecidableEqOption',
    binders: [E.imp('α', E.grpd(0)), E.inst('da', E.app('DecidableEq', E.ident('α')))],
    ty: E.app('DecidableEq', E.app('Option', E.ident('α'))),
    body: E.app('DecidableEq.mk', E.ident('Sum.decEq')),
    isInstance: true,
    instanceClass: 'DecidableEq',
    priority: 110,
  });

  elabDef(env, {
    name: 'instDecidableEqInt',
    ty: E.app('DecidableEq', E.ident('Int')),
    body: E.app('DecidableEq.mk', E.ident('Sum.decEq')),
    isInstance: true,
    instanceClass: 'DecidableEq',
    priority: 110,
  });

  // `Prod.ext` & `instDecidableEqProd`
  env.withNamespace('Prod', () => {
    elabTacticTheorem(env, {
      name: 'ext',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.imp('p', E.app('Prod', E.ident('α'), E.ident('β'))),
        E.imp('q', E.app('Prod', E.ident('α'), E.ident('β'))),
        E.exp('h1', E.eq(E.proj(E.ident('p'), 'fst'), E.proj(E.ident('q'), 'fst'))),
        E.exp('h2', E.eq(E.proj(E.ident('p'), 'snd'), E.proj(E.ident('q'), 'snd'))),
      ],
      ty: E.eq(E.ident('p'), E.ident('q')),
      proof: [
        T.cases('p', {
          pair: (_pa, _pb) =>
            T.cases('q', {
              pair: (_qa, _qb) => [T.rw('h1'), T.rw('h2'), T.rfl()],
            }),
        }),
      ],
    });

    elabDef(env, {
      name: 'decEq',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.inst('da', E.app('DecidableEq', E.ident('α'))),
        E.inst('db', E.app('DecidableEq', E.ident('β'))),
        E.exp('p', E.app('Prod', E.ident('α'), E.ident('β'))),
        E.exp('q', E.app('Prod', E.ident('α'), E.ident('β'))),
      ],
      ty: E.app('Decidable', E.eq(E.ident('p'), E.ident('q'))),
      body: compileMatch1({
        scrutinee: E.app('DecidableEq.decEq', E.proj(E.ident('p'), 'fst'), E.proj(E.ident('q'), 'fst')),
        scrutineeType: MType.sum(
          E.app('Not', E.eq(E.proj(E.ident('p'), 'fst'), E.proj(E.ident('q'), 'fst'))),
          E.eq(E.proj(E.ident('p'), 'fst'), E.proj(E.ident('q'), 'fst')),
        ),
        returnTy: E.app('Decidable', E.eq(E.ident('p'), E.ident('q'))),
        clauses: [
          {
            pat: P.inl('hne1'),
            body: E.app(
              'Decidable.isFalse',
              E.fn(['hpq'],
                E.app(
                  E.ident('hne1'),
                  E.app(
                    'congrArg',
                    E.lam([E.exp('r', E.app('Prod', E.ident('α'), E.ident('β')))], E.proj(E.ident('r'), 'fst')),
                    E.ident('hpq'),
                  ),
                ),
              ),
            ),
          },
          {
            pat: P.inr('heq1'),
            body: compileMatch1({
              scrutinee: E.app('DecidableEq.decEq', E.proj(E.ident('p'), 'snd'), E.proj(E.ident('q'), 'snd')),
              scrutineeType: MType.sum(
                E.app('Not', E.eq(E.proj(E.ident('p'), 'snd'), E.proj(E.ident('q'), 'snd'))),
                E.eq(E.proj(E.ident('p'), 'snd'), E.proj(E.ident('q'), 'snd')),
              ),
              returnTy: E.app('Decidable', E.eq(E.ident('p'), E.ident('q'))),
              clauses: [
                {
                  pat: P.inl('hne2'),
                  body: E.app(
                    'Decidable.isFalse',
                    E.fn(['hpq'],
                      E.app(
                        E.ident('hne2'),
                        E.app(
                          'congrArg',
                          E.lam([E.exp('r', E.app('Prod', E.ident('α'), E.ident('β')))], E.proj(E.ident('r'), 'snd')),
                          E.ident('hpq'),
                        ),
                      ),
                    ),
                  ),
                },
                {
                  pat: P.inr('heq2'),
                  body: E.app('Decidable.isTrue', E.app('Prod.ext', E.ident('heq1'), E.ident('heq2'))),
                },
              ],
            }),
          },
        ],
      }),
    });
  });

  elabDef(env, {
    name: 'instDecidableEqProd',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.inst('da', E.app('DecidableEq', E.ident('α'))),
      E.inst('db', E.app('DecidableEq', E.ident('β'))),
    ],
    ty: E.app('DecidableEq', E.app('Prod', E.ident('α'), E.ident('β'))),
    body: E.app('DecidableEq.mk', E.ident('Prod.decEq')),
    isInstance: true,
    instanceClass: 'DecidableEq',
  });

  return env;
}
