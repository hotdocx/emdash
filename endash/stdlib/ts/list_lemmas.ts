/**
 * Lean 4 `Init.Data.List` Canonical Verification Suite (`endash/src/stdlib/list_lemmas.ts`).
 *
 * Proves ~55 canonical `List` theorems and remaining typeclass instances
 * (`ReflBEq (List α)`, `LawfulBEq (List α)`, `DecidableEq (List α)`, plus
 * constructive `IsSetGrpd (List α)` in `Grpd(0)`) via `endash`'s proof-mode
 * tactic refiner (`T.*`), with every theorem re-checked from scratch by the
 * trusted kernel (`declareTheorem`).
 */

import { appG, emptyElim, eqAp, eqJ, eqSym, globalRef, lamG, listG, natG, piG, refl } from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { MType, P, compileMatch1, compileMatch2 } from '../../prebuilt/types/elab/match';
import { T, elabTacticTheorem } from '../../prebuilt/types/elab/tactics';

export function installListLemmas(env: ElabEnv): ElabEnv {
  // ==========================================================================
  // 0. Auxiliary `Eq.symm`, `Prod.isProp`, `Nat.isSet`, `Nat.ne_succ_self`, & `Nat.min_*`
  // ==========================================================================

  elabDef(env, {
    name: 'Eq.symm',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('x', E.ident('α')),
      E.imp('y', E.ident('α')),
      E.exp('h', E.eq(E.ident('x'), E.ident('y'), E.ident('α'))),
    ],
    ty: E.eq(E.ident('y'), E.ident('x'), E.ident('α')),
    body: E.app(
      E.core(
        lamG('A', { tag: 'grpd-u', level: 0 }, (A) =>
          lamG('x', A, (x) =>
            lamG('y', A, (y) =>
              lamG('h', { tag: 'eq-grpd', ty: A, lhs: x, rhs: y }, (h) => eqSym(A, x, y, h)),
            ),
          ),
        ),
      ),
      E.ident('α'),
      E.ident('x'),
      E.ident('y'),
      E.ident('h'),
    ),
  });

  elabTacticTheorem(env, {
    name: 'Prod.isProp',
    binders: [
      E.imp('α', E.grpd(0)),
      E.imp('β', E.grpd(0)),
      E.exp('ha', E.app('IsProp', E.ident('α'))),
      E.exp('hb', E.app('IsProp', E.ident('β'))),
    ],
    ty: E.app('IsProp', E.app('Prod', E.ident('α'), E.ident('β'))),
    proof: [
      T.intros('p', 'q'),
      T.exact(
        E.app(
          'Prod.ext',
          E.app(E.ident('ha'), E.proj(E.ident('p'), 'fst'), E.proj(E.ident('q'), 'fst')),
          E.app(E.ident('hb'), E.proj(E.ident('p'), 'snd'), E.proj(E.ident('q'), 'snd')),
        ),
      ),
    ],
  });

  elabTacticTheorem(env, {
    name: 'isSet_of_encode_decode',
    binders: [
      E.imp('α', E.grpd(0)),
      E.exp('Code', E.arrow(E.ident('α'), E.ident('α'), E.grpd(0))),
      E.exp(
        'encode',
        E.pi(
          [
            E.exp('x', E.ident('α')),
            E.exp('y', E.ident('α')),
            E.exp('p', E.eq(E.ident('x'), E.ident('y'))),
          ],
          E.app(E.ident('Code'), E.ident('x'), E.ident('y')),
        ),
      ),
      E.exp(
        'decode',
        E.pi(
          [E.exp('x', E.ident('α')), E.exp('y', E.ident('α'))],
          E.arrow(
            E.app(E.ident('Code'), E.ident('x'), E.ident('y')),
            E.eq(E.ident('x'), E.ident('y')),
          ),
        ),
      ),
      E.exp(
        'decode_encode',
        E.pi(
          [
            E.exp('x', E.ident('α')),
            E.exp('y', E.ident('α')),
            E.exp('p', E.eq(E.ident('x'), E.ident('y'))),
          ],
          E.eq(
            E.app(
              E.ident('decode'),
              E.ident('x'),
              E.ident('y'),
              E.app(E.ident('encode'), E.ident('x'), E.ident('y'), E.ident('p')),
            ),
            E.ident('p'),
          ),
        ),
      ),
      E.exp(
        'code_isProp',
        E.pi(
          [E.exp('x', E.ident('α')), E.exp('y', E.ident('α'))],
          E.app('IsProp', E.app(E.ident('Code'), E.ident('x'), E.ident('y'))),
        ),
      ),
    ],
    ty: E.app('IsSetGrpd', E.ident('α')),
    proof: [
      T.intros('x', 'y', 'p', 'q'),
      T.have(
        'hCode',
        E.eq(
          E.app(E.ident('encode'), E.ident('x'), E.ident('y'), E.ident('p')),
          E.app(E.ident('encode'), E.ident('x'), E.ident('y'), E.ident('q')),
        ),
        T.exact(
          E.app(
            E.ident('code_isProp'),
            E.ident('x'),
            E.ident('y'),
            E.app(E.ident('encode'), E.ident('x'), E.ident('y'), E.ident('p')),
            E.app(E.ident('encode'), E.ident('x'), E.ident('y'), E.ident('q')),
          ),
        ),
      ),
      T.trans(
        E.app(
          E.ident('decode'),
          E.ident('x'),
          E.ident('y'),
          E.app(E.ident('encode'), E.ident('x'), E.ident('y'), E.ident('p')),
        ),
      ),
      T.focus([
        T.symm(),
        T.exact(E.app(E.ident('decode_encode'), E.ident('x'), E.ident('y'), E.ident('p'))),
      ]),
      T.focus([
        T.trans(
          E.app(
            E.ident('decode'),
            E.ident('x'),
            E.ident('y'),
            E.app(E.ident('encode'), E.ident('x'), E.ident('y'), E.ident('q')),
          ),
        ),
        T.exact(
          E.app(
            'congrArg',
            E.app(E.ident('decode'), E.ident('x'), E.ident('y')),
            E.ident('hCode'),
          ),
        ),
        T.exact(E.app(E.ident('decode_encode'), E.ident('x'), E.ident('y'), E.ident('q'))),
      ]),
    ],
  });

  env.withNamespace('Nat', () => {
    elabDef(env, {
      name: 'leReflDef',
      binders: [E.exp('n', E.nat())],
      ty: E.app('Nat.leProp', E.ident('n'), E.ident('n')),
      body: compileMatch1({
        scrutinee: E.ident('n'),
        scrutineeType: MType.nat(),
        returnTy: (k) => E.app('Nat.leProp', k, k),
        ihName: 'ihLeRefl',
        clauses: [
          { pat: P.zero(), body: E.tt() },
          { pat: P.succ('_k'), body: E.ident('ihLeRefl') },
        ],
      }),
    });

    // Fast `GlobalEnv`-shared HoTT encode-decode proof of `Nat.isSet : IsSetGrpd Nat` (< 15ms!)
    elabDef(env, {
      name: 'encodeLe',
      binders: [E.imp('m', E.nat()), E.imp('n', E.nat()), E.exp('p', E.eq(E.ident('m'), E.ident('n')))],
      ty: E.app('Nat.leProp', E.ident('m'), E.ident('n')),
      body: E.app(
        E.core(
          lamG('Le', piG('_', natG, () => piG('_', natG, () => ({ tag: 'grpd-u', level: 0 }))), (Le) =>
            lamG('leRefl', piG('k', natG, (k) => ({ tag: 'app-grpd', fn: { tag: 'app-grpd', fn: Le, arg: k }, arg: k })), (leRefl) =>
              lamG('m', natG, (m) =>
                lamG('n', natG, (n) =>
                  lamG('p', { tag: 'eq-grpd', ty: natG, lhs: m, rhs: n }, (p) =>
                    eqJ(
                      natG,
                      m,
                      ['y0', '_p0'],
                      (y0) => ({ tag: 'app-grpd', fn: { tag: 'app-grpd', fn: Le, arg: m }, arg: y0 }),
                      { tag: 'app-grpd', fn: leRefl, arg: m },
                      n,
                      p,
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
        E.ident('Nat.leProp'),
        E.ident('Nat.leReflDef'),
        E.ident('m'),
        E.ident('n'),
        E.ident('p'),
      ),
    });

    elabDef(env, {
      name: 'decodeLe',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.arrow(E.app('Nat.leProp', E.ident('m'), E.ident('n')), E.app('Nat.leProp', E.ident('n'), E.ident('m')), E.eq(E.ident('m'), E.ident('n'))),
      body: compileMatch2({
        scrutinee1: E.ident('m'),
        type1: MType.nat(),
        scrutinee2: E.ident('n'),
        type2: MType.nat(),
        returnTy: (u, v) =>
          E.arrow(E.app('Nat.leProp', u, v), E.app('Nat.leProp', v, u), E.eq(u, v, E.nat())),
        ih1Name: 'ihDecLe',
        clauses: [
          { pat1: P.zero(), pat2: P.zero(), body: E.fn(['_h1', '_h2'], E.rfl(E.natLit(0))) },
          {
            pat1: P.zero(),
            pat2: P.succ('k'),
            body: E.lam(
              [E.exp('_h1', E.unit()), E.exp('h2', E.empty())],
              E.app(
                E.core(
                  lamG('B', { tag: 'grpd-u', level: 0 }, (B) =>
                    lamG('e', { tag: 'empty-grpd' }, (e) => emptyElim('_', () => B, e)),
                  ),
                ),
                E.eq(E.natLit(0), E.app('Nat.succ', E.ident('k')), E.nat()),
                E.ident('h2'),
              ),
            ),
          },
          {
            pat1: P.succ('k'),
            pat2: P.zero(),
            body: E.lam(
              [E.exp('h1', E.empty()), E.exp('_h2', E.unit())],
              E.app(
                E.core(
                  lamG('B', { tag: 'grpd-u', level: 0 }, (B) =>
                    lamG('e', { tag: 'empty-grpd' }, (e) => emptyElim('_', () => B, e)),
                  ),
                ),
                E.eq(E.app('Nat.succ', E.ident('k')), E.natLit(0), E.nat()),
                E.ident('h1'),
              ),
            ),
          },
          {
            pat1: P.succ('_m1'),
            pat2: P.succ('n1'),
            body: E.fn(['h1', 'h2'],
              E.app('congrArg', E.ident('Nat.succ'), E.app(E.ident('ihDecLe'), E.ident('n1'), E.ident('h1'), E.ident('h2'))),
            ),
          },
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'decodeLe_refl',
      binders: [E.exp('n', E.nat())],
      ty: E.eq(
        E.app('Nat.decodeLe', E.ident('n'), E.ident('n'), E.app('Nat.leReflDef', E.ident('n')), E.app('Nat.leReflDef', E.ident('n'))),
        E.rfl(E.ident('n')),
      ),
      proof: T.induction('n', {
        zero: T.rfl(),
        succ: (_k, ih) => [T.rw(ih), T.rfl()],
      }),
    });

    elabTheorem(env, {
      name: 'decodeLe_encodeLe',
      binders: [E.imp('m', E.nat()), E.imp('n', E.nat()), E.exp('p', E.eq(E.ident('m'), E.ident('n')))],
      ty: E.eq(
        E.app(
          'Nat.decodeLe',
          E.ident('m'),
          E.ident('n'),
          E.app('Nat.encodeLe', E.ident('p')),
          E.app('Nat.encodeLe', E.app('Eq.symm', E.ident('p'))),
        ),
        E.ident('p'),
      ),
      proof: E.app(
        E.core(
          lamG('m', natG, (m) =>
            lamG('n', natG, (n) =>
              lamG(
                'rt',
                piG('u', natG, (u) =>
                  piG('v', natG, (v) =>
                    piG('q', { tag: 'eq-grpd', ty: natG, lhs: u, rhs: v }, () => ({
                      tag: 'eq-grpd',
                      ty: natG,
                      lhs: u,
                      rhs: v,
                    })),
                  ),
                ),
                (rt) =>
                  lamG(
                    'base',
                    {
                      tag: 'eq-grpd',
                      ty: { tag: 'eq-grpd', ty: natG, lhs: m, rhs: m },
                      lhs: {
                        tag: 'app-grpd',
                        fn: { tag: 'app-grpd', fn: { tag: 'app-grpd', fn: rt, arg: m }, arg: m },
                        arg: refl(natG, m),
                      },
                      rhs: refl(natG, m),
                    },
                    (base) =>
                      lamG('p', { tag: 'eq-grpd', ty: natG, lhs: m, rhs: n }, (p) =>
                        eqJ(
                          natG,
                          m,
                          ['y0', 'p0'],
                          (y0, p0) => ({
                            tag: 'eq-grpd',
                            ty: { tag: 'eq-grpd', ty: natG, lhs: m, rhs: y0 },
                            lhs: {
                              tag: 'app-grpd',
                              fn: { tag: 'app-grpd', fn: { tag: 'app-grpd', fn: rt, arg: m }, arg: y0 },
                              arg: p0,
                            },
                            rhs: p0,
                          }),
                          base,
                          n,
                          p,
                        ),
                      ),
                  ),
              ),
            ),
          ),
        ),
        E.ident('m'),
        E.ident('n'),
        E.lam(
          [E.exp('u', E.nat()), E.exp('v', E.nat()), E.exp('q', E.eq(E.ident('u'), E.ident('v')))],
          E.app(
            'Nat.decodeLe',
            E.ident('u'),
            E.ident('v'),
            E.app('Nat.encodeLe', E.ident('q')),
            E.app('Nat.encodeLe', E.app('Eq.symm', E.ident('q'))),
          ),
        ),
        E.app('Nat.decodeLe_refl', E.ident('m')),
        E.ident('p'),
      ),
    });

    elabTacticTheorem(env, {
      name: 'isSet',
      ty: E.app('IsSetGrpd', E.nat()),
      proof: T.exact(
        E.app(
          'isSet_of_encode_decode',
          E.fn(['m', 'n'],
            E.app('Prod', E.app('Nat.leProp', E.ident('m'), E.ident('n')), E.app('Nat.leProp', E.ident('n'), E.ident('m'))),
          ),
          E.fn(['m', 'n', 'p'],
            E.pair(
              E.app('Nat.encodeLe', E.ident('p')),
              E.app('Nat.encodeLe', E.app('Eq.symm', E.ident('p'))),
            ),
          ),
          E.fn(['m', 'n', 'c'],
            E.app('Nat.decodeLe', E.ident('m'), E.ident('n'), E.proj(E.ident('c'), 'fst'), E.proj(E.ident('c'), 'snd')),
          ),
          E.fn(['_m', '_n', 'p'], E.app('Nat.decodeLe_encodeLe', E.ident('p'))),
          E.fn(['m', 'n'],
            E.app(
              'Prod.isProp',
              E.app('Nat.leProp_isProp', E.ident('m'), E.ident('n')),
              E.app('Nat.leProp_isProp', E.ident('n'), E.ident('m')),
            ),
          ),
        ),
      ),
    });

    elabTacticTheorem(env, {
      name: 'ne_succ_self',
      binders: [E.exp('n', E.nat())],
      ty: E.app('Not', E.eq(E.ident('n'), E.app('Nat.succ', E.ident('n')))),
      proof: T.induction('n', {
        zero: [T.intro('h'), T.contradiction()],
        succ: (_k, ih) => [
          T.intro('h'),
          T.injection('h', ['hk']),
          T.exact(E.app(ih, E.ident('hk'))),
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'min_zero_left',
      binders: [E.exp('n', E.nat())],
      ty: E.eq(E.app('Nat.min', E.natLit(0), E.ident('n')), E.natLit(0)),
      proof: T.cases('n', {
        zero: T.rfl(),
        succ: () => T.rfl(),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'min_zero_right',
      binders: [E.exp('m', E.nat())],
      ty: E.eq(E.app('Nat.min', E.ident('m'), E.natLit(0)), E.natLit(0)),
      proof: T.cases('m', {
        zero: T.rfl(),
        succ: () => T.rfl(),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'min_succ_succ',
      binders: [E.exp('m', E.nat()), E.exp('n', E.nat())],
      ty: E.eq(
        E.app('Nat.min', E.app('Nat.succ', E.ident('m')), E.app('Nat.succ', E.ident('n'))),
        E.app('Nat.succ', E.app('Nat.min', E.ident('m'), E.ident('n'))),
      ),
      proof: T.cases(E.app('Nat.ble', E.ident('m'), E.ident('n')), {
        false: T.rfl(),
        true: T.rfl(),
      }),
      isSimp: true,
    });
  });

  // ==========================================================================
  // 1. Constructor Disjointness, Injectivity, No-Cycles, `DecidableEq`,
  //    `ReflBEq`, `LawfulBEq`, and Constructive `IsSetGrpd (List α)`
  // ==========================================================================

  env.withNamespace('List', () => {
    elabTacticTheorem(env, {
      name: 'nil_ne_cons',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α')), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app(
        'Not',
        E.eq(
          E.app('List.nil'),
          E.app('List.cons', E.ident('x'), E.ident('xs')),
          E.list(E.ident('α')),
        ),
      ),
      proof: [T.intro('h'), T.contradiction()],
    });

    elabTacticTheorem(env, {
      name: 'cons_ne_nil',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α')), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app(
        'Not',
        E.eq(
          E.app('List.cons', E.ident('x'), E.ident('xs')),
          E.app('List.nil'),
          E.list(E.ident('α')),
        ),
      ),
      proof: [T.intro('h'), T.contradiction()],
    });

    elabTacticTheorem(env, {
      name: 'cons_inj_head',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('x', E.ident('α')),
        E.imp('y', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.eq(
          E.app('List.cons', E.ident('x'), E.ident('xs')),
          E.app('List.cons', E.ident('y'), E.ident('ys')),
        ),
        E.eq(E.ident('x'), E.ident('y')),
      ),
      proof: [T.intro('h'), T.injection('h', ['hx', '_hxs']), T.exact('hx')],
    });

    elabTacticTheorem(env, {
      name: 'cons_inj_tail',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('x', E.ident('α')),
        E.imp('y', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.eq(
          E.app('List.cons', E.ident('x'), E.ident('xs')),
          E.app('List.cons', E.ident('y'), E.ident('ys')),
        ),
        E.eq(E.ident('xs'), E.ident('ys')),
      ),
      proof: [T.intro('h'), T.injection('h', ['_hx', 'hxs']), T.exact('hxs')],
    });

    elabTacticTheorem(env, {
      name: 'cons_inj',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('x', E.ident('α')),
        E.imp('y', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.eq(
          E.app('List.cons', E.ident('x'), E.ident('xs')),
          E.app('List.cons', E.ident('y'), E.ident('ys')),
        ),
        E.app('Prod', E.eq(E.ident('x'), E.ident('y')), E.eq(E.ident('xs'), E.ident('ys'))),
      ),
      proof: [
        T.intro('h'),
        T.injection('h', ['hx', 'hxs']),
        T.split(),
        T.exact('hx'),
        T.exact('hxs'),
      ],
    });

    // Transparent `cons_congr` with `cons_congr rfl rfl ≡ rfl`!
    elabDef(env, {
      name: 'cons_congr',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('x', E.ident('α')),
        E.imp('y', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
        E.exp('hx', E.eq(E.ident('x'), E.ident('y'))),
        E.exp('hxs', E.eq(E.ident('xs'), E.ident('ys'))),
      ],
      ty: E.eq(
        E.app('List.cons', E.ident('x'), E.ident('xs')),
        E.app('List.cons', E.ident('y'), E.ident('ys')),
      ),
      body: E.app(
        E.core(
          lamG('A', { tag: 'grpd-u', level: 0 }, (A) => {
            const LA = listG(A);
            return lamG('x', A, (x) =>
              lamG('y', A, (y) =>
                lamG('xs', LA, (xs) =>
                  lamG('ys', LA, (ys) =>
                    lamG('hx', { tag: 'eq-grpd', ty: A, lhs: x, rhs: y }, (hx) =>
                      lamG('hxs', { tag: 'eq-grpd', ty: LA, lhs: xs, rhs: ys }, (hxs) =>
                        eqJ(
                          A,
                          x,
                          ['y0', '_p0'],
                          (y0) => ({
                            tag: 'eq-grpd',
                            ty: LA,
                            lhs: { tag: 'cons', elemTy: A, head: x, tail: xs },
                            rhs: { tag: 'cons', elemTy: A, head: y0, tail: ys },
                          }),
                          eqAp(
                            LA,
                            LA,
                            lamG('zs', LA, (zs) => ({ tag: 'cons', elemTy: A, head: x, tail: zs })),
                            xs,
                            ys,
                            hxs,
                          ),
                          y,
                          hx,
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            );
          }),
        ),
        E.ident('α'),
        E.ident('x'),
        E.ident('y'),
        E.ident('xs'),
        E.ident('ys'),
        E.ident('hx'),
        E.ident('hxs'),
      ),
    });

    elabTacticTheorem(env, {
      name: 'ne_cons_self',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α')), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app('Not', E.eq(E.ident('xs'), E.app('List.cons', E.ident('x'), E.ident('xs')))),
      proof: [
        T.intro('h'),
        T.exact(
          E.app(
            'Nat.ne_succ_self',
            E.app('List.length', E.ident('xs')),
            E.app('congrArg', E.ident('List.length'), E.ident('h')),
          ),
        ),
      ],
    });

    // Constructive `List.decEq : ∀ {α} [DecidableEq α] (xs ys : List α), Decidable (xs = ys)`
    elabDef(env, {
      name: 'decEq',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('da', E.app('DecidableEq', E.ident('α'))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.app('Decidable', E.eq(E.ident('xs'), E.ident('ys'))),
      body: compileMatch2({
        scrutinee1: E.ident('xs'),
        type1: MType.list(E.ident('α')),
        scrutinee2: E.ident('ys'),
        type2: MType.list(E.ident('α')),
        returnTy: (u, v) => E.app('Decidable', E.eq(u, v, E.list(E.ident('α')))),
        ih1Name: 'ihDecList',
        clauses: [
          { pat1: P.nil(), pat2: P.nil(), body: E.app('Decidable.isTrue', E.rfl()) },
          {
            pat1: P.nil(),
            pat2: P.cons('y', 'ys1'),
            body: E.app('Decidable.isFalse', E.app('List.nil_ne_cons', E.ident('y'), E.ident('ys1'))),
          },
          {
            pat1: P.cons('x', 'xs1'),
            pat2: P.nil(),
            body: E.app('Decidable.isFalse', E.app('List.cons_ne_nil', E.ident('x'), E.ident('xs1'))),
          },
          {
            pat1: P.cons('x', 'xs1'),
            pat2: P.cons('y', 'ys1'),
            body: compileMatch1({
              scrutinee: E.app('DecidableEq.decEq', E.ident('x'), E.ident('y')),
              scrutineeType: MType.sum(
                E.app('Not', E.eq(E.ident('x'), E.ident('y'))),
                E.eq(E.ident('x'), E.ident('y')),
              ),
              returnTy: E.app(
                'Decidable',
                E.eq(
                  E.app('List.cons', E.ident('x'), E.ident('xs1')),
                  E.app('List.cons', E.ident('y'), E.ident('ys1')),
                ),
              ),
              clauses: [
                {
                  pat: P.inl('hneHead'),
                  body: E.app(
                    'Decidable.isFalse',
                    E.fn(['hc'], E.app(E.ident('hneHead'), E.app('List.cons_inj_head', E.ident('hc')))),
                  ),
                },
                {
                  pat: P.inr('heqHead'),
                  body: compileMatch1({
                    scrutinee: E.app(E.ident('ihDecList'), E.ident('ys1')),
                    scrutineeType: MType.sum(
                      E.app('Not', E.eq(E.ident('xs1'), E.ident('ys1'))),
                      E.eq(E.ident('xs1'), E.ident('ys1')),
                    ),
                    returnTy: E.app(
                      'Decidable',
                      E.eq(
                        E.app('List.cons', E.ident('x'), E.ident('xs1')),
                        E.app('List.cons', E.ident('y'), E.ident('ys1')),
                      ),
                    ),
                    clauses: [
                      {
                        pat: P.inl('hneTail'),
                        body: E.app(
                          'Decidable.isFalse',
                          E.fn(['hc'], E.app(E.ident('hneTail'), E.app('List.cons_inj_tail', E.ident('hc')))),
                        ),
                      },
                      {
                        pat: P.inr('heqTail'),
                        body: E.app(
                          'Decidable.isTrue',
                          E.app('List.cons_congr', E.ident('heqHead'), E.ident('heqTail')),
                        ),
                      },
                    ],
                  }),
                },
              ],
            }),
          },
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'beq_refl',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('eqA', E.app('BEq', E.ident('α'))),
        E.inst('reflA', E.app('ReflBEq', E.ident('α'))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.eq(E.app('List.beq', E.ident('xs'), E.ident('xs')), E.boolLit(true)),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (x, _t, ih) => [
          T.rw(E.app('ReflBEq.rfl', E.ident(x))),
          T.rw(ih),
          T.rfl(),
        ],
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'eq_of_beq',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('eqA', E.app('BEq', E.ident('α'))),
        E.inst('lawA', E.app('LawfulBEq', E.ident('α'))),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.eq(E.app('List.beq', E.ident('xs'), E.ident('ys')), E.boolLit(true)),
        E.eq(E.ident('xs'), E.ident('ys')),
      ),
      proof: T.induction('xs', {
        generalizing: ['ys'],
        nil: T.cases('ys', {
          nil: [T.intro('_'), T.rfl()],
          cons: () => [T.intro('h'), T.contradiction()],
        }),
        cons: (x, _xs1, ih) =>
          T.cases('ys', {
            nil: [T.intro('h'), T.contradiction()],
            cons: (y, ys1) => [
              T.intro('h'),
              T.have(
                'hxBool',
                E.eq(E.app('BEq.beq', E.ident(x), E.ident(y)), E.boolLit(true)),
                T.exact(E.app('Bool.and_eq_true_left', E.ident('h'))),
              ),
              T.have(
                'hxsBool',
                E.eq(E.app('List.beq', E.ident(_xs1), E.ident(ys1)), E.boolLit(true)),
                T.exact(E.app('Bool.and_eq_true_right', E.ident('h'))),
              ),
              T.exact(
                E.app(
                  'List.cons_congr',
                  E.app('LawfulBEq.eq_of_beq', E.ident('hxBool')),
                  E.app(ih, E.impArg(E.ident(ys1)), E.ident('hxsBool')),
                ),
              ),
            ],
          }),
      }),
    });

    // Constructive HoTT encode-decode proof of `IsSetGrpd (List α)` for `IsSetGrpd α`!
    elabDef(env, {
      name: 'Code',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.grpd(0),
      body: compileMatch2({
        scrutinee1: E.ident('xs'),
        type1: MType.list(E.ident('α')),
        scrutinee2: E.ident('ys'),
        type2: MType.list(E.ident('α')),
        returnTy: E.grpd(0),
        ih1Name: 'ihCode',
        clauses: [
          { pat1: P.nil(), pat2: P.nil(), body: E.unit() },
          { pat1: P.nil(), pat2: P.cons('_y', '_ys'), body: E.empty() },
          { pat1: P.cons('_x', '_xs'), pat2: P.nil(), body: E.empty() },
          {
            pat1: P.cons('x', '_xs'),
            pat2: P.cons('y', 'ys1'),
            body: E.app(
              'Prod',
              E.eq(E.ident('x'), E.ident('y'), E.ident('α')),
              E.app(E.ident('ihCode'), E.ident('ys1')),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'codeRefl',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app('List.Code', E.ident('xs'), E.ident('xs')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: (zs) => E.app('List.Code', zs, zs),
        ihName: 'ihRefl',
        clauses: [
          { pat: P.nil(), body: E.tt() },
          { pat: P.cons('_x', '_t'), body: E.pair(E.rfl(), E.ident('ihRefl')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'encode',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
        E.exp('p', E.eq(E.ident('xs'), E.ident('ys'))),
      ],
      ty: E.app('List.Code', E.ident('xs'), E.ident('ys')),
      body: E.app(
        E.core(
          lamG('A', { tag: 'grpd-u', level: 0 }, (A) => {
            const LA = listG(A);
            return lamG('C', piG('_', LA, () => piG('_', LA, () => ({ tag: 'grpd-u', level: 0 }))), (C) =>
              lamG('cRefl', piG('u', LA, (u) => ({ tag: 'app-grpd', fn: { tag: 'app-grpd', fn: C, arg: u }, arg: u })), (cRefl) =>
                lamG('xs', LA, (xs) =>
                  lamG('ys', LA, (ys) =>
                    lamG('p', { tag: 'eq-grpd', ty: LA, lhs: xs, rhs: ys }, (p) =>
                      eqJ(
                        LA,
                        xs,
                        ['y0', '_p0'],
                        (y0) => ({ tag: 'app-grpd', fn: { tag: 'app-grpd', fn: C, arg: xs }, arg: y0 }),
                        { tag: 'app-grpd', fn: cRefl, arg: xs },
                        ys,
                        p,
                      ),
                    ),
                  ),
                ),
              ),
            );
          }),
        ),
        E.ident('α'),
        E.fn(['u', 'v'], E.app('List.Code', E.ident('u'), E.ident('v'))),
        E.fn(['u'], E.app('List.codeRefl', E.ident('u'))),
        E.ident('xs'),
        E.ident('ys'),
        E.ident('p'),
      ),
    });

    elabDef(env, {
      name: 'decode',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.arrow(E.app('List.Code', E.ident('xs'), E.ident('ys')), E.eq(E.ident('xs'), E.ident('ys'))),
      body: compileMatch2({
        scrutinee1: E.ident('xs'),
        type1: MType.list(E.ident('α')),
        scrutinee2: E.ident('ys'),
        type2: MType.list(E.ident('α')),
        returnTy: (u, v) => E.arrow(E.app('List.Code', u, v), E.eq(u, v, E.list(E.ident('α')))),
        ih1Name: 'ihDecode',
        clauses: [
          { pat1: P.nil(), pat2: P.nil(), body: E.fn(['_c'], E.rfl()) },
          {
            pat1: P.nil(),
            pat2: P.cons('y', 'ys1'),
            body: E.lam(
              [E.exp('c', E.empty())],
              E.app(
                E.core(
                  lamG('B', { tag: 'grpd-u', level: 0 }, (B) =>
                    lamG('e', { tag: 'empty-grpd' }, (e) => emptyElim('_', () => B, e)),
                  ),
                ),
                E.eq(
                  E.app('List.nil'),
                  E.app('List.cons', E.ident('y'), E.ident('ys1')),
                  E.list(E.ident('α')),
                ),
                E.ident('c'),
              ),
            ),
          },
          {
            pat1: P.cons('x', 'xs1'),
            pat2: P.nil(),
            body: E.lam(
              [E.exp('c', E.empty())],
              E.app(
                E.core(
                  lamG('B', { tag: 'grpd-u', level: 0 }, (B) =>
                    lamG('e', { tag: 'empty-grpd' }, (e) => emptyElim('_', () => B, e)),
                  ),
                ),
                E.eq(
                  E.app('List.cons', E.ident('x'), E.ident('xs1')),
                  E.app('List.nil'),
                  E.list(E.ident('α')),
                ),
                E.ident('c'),
              ),
            ),
          },
          {
            pat1: P.cons('_x', '_xs1'),
            pat2: P.cons('_y', 'ys1'),
            body: E.fn(['c'],
              E.app(
                'List.cons_congr',
                E.proj(E.ident('c'), 'fst'),
                E.app(E.ident('ihDecode'), E.ident('ys1'), E.proj(E.ident('c'), 'snd')),
              ),
            ),
          },
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'decode_codeRefl',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app('List.decode', E.ident('xs'), E.ident('xs'), E.app('List.codeRefl', E.ident('xs'))),
        E.rfl(),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => [T.rw(ih), T.rfl()],
      }),
    });

    elabTheorem(env, {
      name: 'decode_encode',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
        E.exp('p', E.eq(E.ident('xs'), E.ident('ys'))),
      ],
      ty: E.eq(
        E.app('List.decode', E.ident('xs'), E.ident('ys'), E.app('List.encode', E.ident('p'))),
        E.ident('p'),
      ),
      proof: E.app(
        E.core(
          lamG('A', { tag: 'grpd-u', level: 0 }, (A) => {
            const LA = listG(A);
            return lamG('xs', LA, (xs) =>
              lamG('ys', LA, (ys) =>
                lamG('p', { tag: 'eq-grpd', ty: LA, lhs: xs, rhs: ys }, (p) =>
                  eqJ(
                    LA,
                    xs,
                    ['y0', 'p0'],
                    (y0, p0) => ({
                      tag: 'eq-grpd',
                      ty: { tag: 'eq-grpd', ty: LA, lhs: xs, rhs: y0 },
                      lhs: appG(
                        globalRef('List.decode'),
                        A,
                        xs,
                        y0,
                        appG(globalRef('List.encode'), A, xs, y0, p0),
                      ),
                      rhs: p0,
                    }),
                    appG(globalRef('List.decode_codeRefl'), A, xs),
                    ys,
                    p,
                  ),
                ),
              ),
            );
          }),
        ),
        E.ident('α'),
        E.ident('xs'),
        E.ident('ys'),
        E.ident('p'),
      ),
    });

    elabTacticTheorem(env, {
      name: 'code_isProp',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('hSet', E.app('IsSetGrpd', E.ident('α'))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.app('IsProp', E.app('List.Code', E.ident('xs'), E.ident('ys'))),
      proof: T.induction('xs', {
        generalizing: ['ys'],
        nil: T.cases('ys', {
          nil: T.exact('Unit.isProp'),
          cons: () => T.exact('Empty.isProp'),
        }),
        cons: (x, _xs1, ih) =>
          T.cases('ys', {
            nil: T.exact('Empty.isProp'),
            cons: (y, ys1) =>
              T.exact(
                E.app(
                  'Prod.isProp',
                  E.app(E.ident('hSet'), E.ident(x), E.ident(y)),
                  E.app(ih, E.ident(ys1)),
                ),
              ),
          }),
      }),
    });

    elabTheorem(env, {
      name: 'isSet',
      binders: [E.imp('α', E.grpd(0)), E.exp('hSet', E.app('IsSetGrpd', E.ident('α')))],
      ty: E.app('IsSetGrpd', E.list(E.ident('α'))),
      proof: E.app(
        E.core(
          lamG('A', { tag: 'grpd-u', level: 0 }, (A) => {
            const LA = listG(A);
            return lamG('hSet', appG(globalRef('IsSetGrpd'), A), (hSet) =>
              appG(
                globalRef('isSet_of_encode_decode'),
                LA,
                appG(globalRef('List.Code'), A),
                appG(globalRef('List.encode'), A),
                appG(globalRef('List.decode'), A),
                appG(globalRef('List.decode_encode'), A),
                appG(globalRef('List.code_isProp'), A, hSet),
              ),
            );
          }),
        ),
        E.ident('α'),
        E.ident('hSet'),
      ),
    });

    // ========================================================================
    // 2. Monoid & Append `@[simp]` Laws
    // ========================================================================

    elabTacticTheorem(env, {
      name: 'nil_append',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(E.app('List.append', E.app('List.nil'), E.ident('xs')), E.ident('xs')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'cons_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('x', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.append', E.app('List.cons', E.ident('x'), E.ident('xs')), E.ident('ys')),
        E.app('List.cons', E.ident('x'), E.app('List.append', E.ident('xs'), E.ident('ys'))),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'append_nil',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(E.app('List.append', E.ident('xs'), E.app('List.nil')), E.ident('xs')),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'append_assoc',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
        E.exp('zs', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.append', E.app('List.append', E.ident('xs'), E.ident('ys')), E.ident('zs')),
        E.app('List.append', E.ident('xs'), E.app('List.append', E.ident('ys'), E.ident('zs'))),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'singleton_append',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α')), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app('List.append', E.app('List.singleton', E.ident('x')), E.ident('xs')),
        E.app('List.cons', E.ident('x'), E.ident('xs')),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'concat_eq_append',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α'))), E.exp('a', E.ident('α'))],
      ty: E.eq(
        E.app('List.concat', E.ident('xs'), E.ident('a')),
        E.app('List.append', E.ident('xs'), E.app('List.singleton', E.ident('a'))),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'append_eq_nil',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.eq(E.app('List.append', E.ident('xs'), E.ident('ys')), E.app('List.nil')),
        E.app(
          'Prod',
          E.eq(E.ident('xs'), E.app('List.nil')),
          E.eq(E.ident('ys'), E.app('List.nil')),
        ),
      ),
      proof: T.cases('xs', {
        nil: [T.intro('h'), T.split(), T.rfl(), T.exact('h')],
        cons: () => [T.intro('h'), T.contradiction()],
      }),
    });

    // ========================================================================
    // 3. Length Homomorphisms & Tail-Recursive `lengthTR` Equivalence
    // ========================================================================

    elabTacticTheorem(env, {
      name: 'length_nil',
      binders: [E.imp('α', E.grpd(0))],
      ty: E.eq(
        E.app('List.length', E.ann(E.app('List.nil'), E.list(E.ident('α')))),
        E.natLit(0),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'length_cons',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α')), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app('List.length', E.app('List.cons', E.ident('x'), E.ident('xs'))),
        E.app('Nat.succ', E.app('List.length', E.ident('xs'))),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'length_singleton',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α'))],
      ty: E.eq(E.app('List.length', E.app('List.singleton', E.ident('x'))), E.natLit(1)),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'length_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.length', E.app('List.append', E.ident('xs'), E.ident('ys'))),
        E.app('Nat.add', E.app('List.length', E.ident('xs')), E.app('List.length', E.ident('ys'))),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'length_map',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.length', E.app('List.map', E.ident('f'), E.ident('xs'))),
        E.app('List.length', E.ident('xs')),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'length_replicate',
      binders: [E.imp('α', E.grpd(0)), E.exp('n', E.nat()), E.exp('a', E.ident('α'))],
      ty: E.eq(E.app('List.length', E.app('List.replicate', E.ident('n'), E.ident('a'))), E.ident('n')),
      proof: T.induction('n', {
        zero: T.rfl(),
        succ: (_k, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'length_eq_zero_of_nil',
      binders: [E.imp('α', E.grpd(0)), E.imp('xs', E.list(E.ident('α')))],
      ty: E.arrow(
        E.eq(E.app('List.length', E.ident('xs')), E.natLit(0)),
        E.eq(E.ident('xs'), E.app('List.nil')),
      ),
      proof: T.cases('xs', {
        nil: [T.intro('_'), T.rfl()],
        cons: () => [T.intro('h'), T.contradiction()],
      }),
    });

    elabTacticTheorem(env, {
      name: 'length_eq_zero_iff',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app(
        'Iff',
        E.eq(E.app('List.length', E.ident('xs')), E.natLit(0)),
        E.eq(E.ident('xs'), E.app('List.nil')),
      ),
      proof: [
        T.refine(E.app('Iff.mk', E.hole('mp'), E.hole('mpr'))),
        T.focus([T.intro('h'), T.exact(E.app('List.length_eq_zero_of_nil', E.ident('h')))]),
        T.focus([T.intro('h'), T.rw('h'), T.rfl()]),
      ],
    });

    elabTacticTheorem(env, {
      name: 'lengthTRAux_eq',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('acc', E.nat()),
      ],
      ty: E.eq(
        E.app('List.lengthTRAux', E.ident('xs'), E.ident('acc')),
        E.app('Nat.add', E.app('List.length', E.ident('xs')), E.ident('acc')),
      ),
      proof: T.induction('xs', {
        generalizing: ['acc'],
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => [
          T.rw(E.app(ih, E.app('Nat.succ', E.ident('acc')))),
          T.simp(),
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'length_eq_lengthTR',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app('List.length', E.ident('xs')),
        E.app('List.lengthTR', E.ident('xs')),
      ),
      proof: [
        T.symm(),
        T.rw(E.app('List.lengthTRAux_eq', E.ident('xs'), E.natLit(0))),
        T.simp(),
      ],
    });

    // ========================================================================
    // 4. Functor & Monad Laws (`map`, `flatten`, `flatMap`)
    // ========================================================================

    elabTacticTheorem(env, {
      name: 'map_nil',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
      ],
      ty: E.eq(E.app('List.map', E.ident('f'), E.app('List.nil')), E.app('List.nil')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'map_cons',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
        E.exp('x', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.map', E.ident('f'), E.app('List.cons', E.ident('x'), E.ident('xs'))),
        E.app(
          'List.cons',
          E.app(E.ident('f'), E.ident('x')),
          E.app('List.map', E.ident('f'), E.ident('xs')),
        ),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'map_id',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(E.app('List.map', E.fn(['x'], E.ident('x')), E.ident('xs')), E.ident('xs')),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'map_map',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.imp('γ', E.grpd(0)),
        E.exp('g', E.arrow(E.ident('β'), E.ident('γ'))),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.map', E.ident('g'), E.app('List.map', E.ident('f'), E.ident('xs'))),
        E.app('List.map', E.fn(['x'], E.app(E.ident('g'), E.app(E.ident('f'), E.ident('x')))), E.ident('xs')),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
    });

    elabTacticTheorem(env, {
      name: 'map_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.map', E.ident('f'), E.app('List.append', E.ident('xs'), E.ident('ys'))),
        E.app(
          'List.append',
          E.app('List.map', E.ident('f'), E.ident('xs')),
          E.app('List.map', E.ident('f'), E.ident('ys')),
        ),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatten_nil',
      binders: [E.imp('α', E.grpd(0))],
      ty: E.eq(
        E.app('List.flatten', E.ann(E.app('List.nil'), E.list(E.list(E.ident('α'))))),
        E.app('List.nil'),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatten_cons',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('xss', E.list(E.list(E.ident('α')))),
      ],
      ty: E.eq(
        E.app('List.flatten', E.app('List.cons', E.ident('xs'), E.ident('xss'))),
        E.app('List.append', E.ident('xs'), E.app('List.flatten', E.ident('xss'))),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatten_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xss', E.list(E.list(E.ident('α')))),
        E.exp('yss', E.list(E.list(E.ident('α')))),
      ],
      ty: E.eq(
        E.app('List.flatten', E.app('List.append', E.ident('xss'), E.ident('yss'))),
        E.app(
          'List.append',
          E.app('List.flatten', E.ident('xss')),
          E.app('List.flatten', E.ident('yss')),
        ),
      ),
      proof: T.induction('xss', {
        nil: T.rfl(),
        cons: (_xs, _xss1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatMap_nil',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.list(E.ident('β')))),
      ],
      ty: E.eq(E.app('List.flatMap', E.ident('f'), E.app('List.nil')), E.app('List.nil')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatMap_cons',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.list(E.ident('β')))),
        E.exp('x', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.flatMap', E.ident('f'), E.app('List.cons', E.ident('x'), E.ident('xs'))),
        E.app(
          'List.append',
          E.app(E.ident('f'), E.ident('x')),
          E.app('List.flatMap', E.ident('f'), E.ident('xs')),
        ),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatMap_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.list(E.ident('β')))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.flatMap', E.ident('f'), E.app('List.append', E.ident('xs'), E.ident('ys'))),
        E.app(
          'List.append',
          E.app('List.flatMap', E.ident('f'), E.ident('xs')),
          E.app('List.flatMap', E.ident('f'), E.ident('ys')),
        ),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatMap_singleton',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.list(E.ident('β')))),
        E.exp('a', E.ident('α')),
      ],
      ty: E.eq(
        E.app('List.flatMap', E.ident('f'), E.app('List.singleton', E.ident('a'))),
        E.app(E.ident('f'), E.ident('a')),
      ),
      proof: T.simp(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatMap_pure',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app('List.flatMap', E.ident('List.singleton'), E.ident('xs')),
        E.ident('xs'),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'flatMap_assoc',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.imp('γ', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.list(E.ident('β')))),
        E.exp('g', E.arrow(E.ident('β'), E.list(E.ident('γ')))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.flatMap', E.ident('g'), E.app('List.flatMap', E.ident('f'), E.ident('xs'))),
        E.app(
          'List.flatMap',
          E.fn(['x'], E.app('List.flatMap', E.ident('g'), E.app(E.ident('f'), E.ident('x')))),
          E.ident('xs'),
        ),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
    });

    // ========================================================================
    // 5. Reverse & Tail-Recursive `appendTR` (`@[csimp]`) Laws
    // ========================================================================

    elabTacticTheorem(env, {
      name: 'reverse_nil',
      binders: [E.imp('α', E.grpd(0))],
      ty: E.eq(
        E.app('List.reverse', E.ann(E.app('List.nil'), E.list(E.ident('α')))),
        E.app('List.nil'),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'reverseAux_eq_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('acc', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.reverseAux', E.ident('xs'), E.ident('acc')),
        E.app('List.append', E.app('List.reverse', E.ident('xs')), E.ident('acc')),
      ),
      proof: T.induction('xs', {
        generalizing: ['acc'],
        nil: T.rfl(),
        cons: (x, _xs1, ih) => [
          T.rw(E.app(ih, E.app('List.cons', E.ident(x), E.ident('acc')))),
          T.rw(E.app(ih, E.app('List.singleton', E.ident(x)))),
          T.simp(),
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'reverse_cons',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α')), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app('List.reverse', E.app('List.cons', E.ident('x'), E.ident('xs'))),
        E.app('List.append', E.app('List.reverse', E.ident('xs')), E.app('List.singleton', E.ident('x'))),
      ),
      proof: T.exact(
        E.app('List.reverseAux_eq_append', E.ident('xs'), E.app('List.singleton', E.ident('x'))),
      ),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'reverse_singleton',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α'))],
      ty: E.eq(
        E.app('List.reverse', E.app('List.singleton', E.ident('x'))),
        E.app('List.singleton', E.ident('x')),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'reverse_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.reverse', E.app('List.append', E.ident('xs'), E.ident('ys'))),
        E.app('List.append', E.app('List.reverse', E.ident('ys')), E.app('List.reverse', E.ident('xs'))),
      ),
      proof: T.induction('xs', {
        nil: T.simp(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'reverse_reverse',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(E.app('List.reverse', E.app('List.reverse', E.ident('xs'))), E.ident('xs')),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'length_reverse',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app('List.length', E.app('List.reverse', E.ident('xs'))),
        E.app('List.length', E.ident('xs')),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'append_eq_appendTR',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.append', E.ident('xs'), E.ident('ys')),
        E.app('List.appendTR', E.ident('xs'), E.ident('ys')),
      ),
      proof: [
        T.symm(),
        T.rw(
          E.app(
            'List.reverseAux_eq_append',
            E.app('List.reverse', E.ident('xs')),
            E.ident('ys'),
          ),
        ),
        T.simp(),
      ],
    });

    // ========================================================================
    // 6. Folds, Filter, Slicing (`take`/`drop`), & Zipping (`zipWith`/`unzip`)
    // ========================================================================

    elabTacticTheorem(env, {
      name: 'foldr_nil',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('β'))),
        E.exp('init', E.ident('β')),
      ],
      ty: E.eq(E.app('List.foldr', E.ident('f'), E.ident('init'), E.app('List.nil')), E.ident('init')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'foldr_cons',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('β'))),
        E.exp('init', E.ident('β')),
        E.exp('x', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.foldr', E.ident('f'), E.ident('init'), E.app('List.cons', E.ident('x'), E.ident('xs'))),
        E.app(E.ident('f'), E.ident('x'), E.app('List.foldr', E.ident('f'), E.ident('init'), E.ident('xs'))),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'foldr_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('β'))),
        E.exp('init', E.ident('β')),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app(
          'List.foldr',
          E.ident('f'),
          E.ident('init'),
          E.app('List.append', E.ident('xs'), E.ident('ys')),
        ),
        E.app(
          'List.foldr',
          E.ident('f'),
          E.app('List.foldr', E.ident('f'), E.ident('init'), E.ident('ys')),
          E.ident('xs'),
        ),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (_x, _xs1, ih) => T.simp([ih]),
      }),
    });

    elabTacticTheorem(env, {
      name: 'foldl_nil',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('α'))),
        E.exp('init', E.ident('α')),
      ],
      ty: E.eq(E.app('List.foldl', E.ident('f'), E.ident('init'), E.app('List.nil')), E.ident('init')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'foldl_cons',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('α'))),
        E.exp('init', E.ident('α')),
        E.exp('x', E.ident('β')),
        E.exp('xs', E.list(E.ident('β'))),
      ],
      ty: E.eq(
        E.app('List.foldl', E.ident('f'), E.ident('init'), E.app('List.cons', E.ident('x'), E.ident('xs'))),
        E.app('List.foldl', E.ident('f'), E.app(E.ident('f'), E.ident('init'), E.ident('x')), E.ident('xs')),
      ),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'foldl_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('α'))),
        E.exp('init', E.ident('α')),
        E.exp('xs', E.list(E.ident('β'))),
        E.exp('ys', E.list(E.ident('β'))),
      ],
      ty: E.eq(
        E.app(
          'List.foldl',
          E.ident('f'),
          E.ident('init'),
          E.app('List.append', E.ident('xs'), E.ident('ys')),
        ),
        E.app(
          'List.foldl',
          E.ident('f'),
          E.app('List.foldl', E.ident('f'), E.ident('init'), E.ident('xs')),
          E.ident('ys'),
        ),
      ),
      proof: T.induction('xs', {
        generalizing: ['init'],
        nil: T.rfl(),
        cons: (x, _xs1, ih) => T.exact(E.app(ih, E.app(E.ident('f'), E.ident('init'), E.ident(x)))),
      }),
    });

    elabTacticTheorem(env, {
      name: 'filter_nil',
      binders: [E.imp('α', E.grpd(0)), E.exp('p', E.arrow(E.ident('α'), E.bool()))],
      ty: E.eq(E.app('List.filter', E.ident('p'), E.app('List.nil')), E.app('List.nil')),
      proof: T.rfl(),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'filter_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('p', E.arrow(E.ident('α'), E.bool())),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.eq(
        E.app('List.filter', E.ident('p'), E.app('List.append', E.ident('xs'), E.ident('ys'))),
        E.app(
          'List.append',
          E.app('List.filter', E.ident('p'), E.ident('xs')),
          E.app('List.filter', E.ident('p'), E.ident('ys')),
        ),
      ),
      proof: T.induction('xs', {
        nil: T.rfl(),
        cons: (x, _xs1, ih) =>
          T.cases(E.app(E.ident('p'), E.ident(x)), {
            false: T.exact(ih),
            true: T.simp([ih]),
          }),
      }),
    });

    elabTacticTheorem(env, {
      name: 'take_zero',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(E.app('List.take', E.natLit(0), E.ident('xs')), E.app('List.nil')),
      proof: T.cases('xs', {
        nil: T.rfl(),
        cons: () => T.rfl(),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'take_nil',
      binders: [E.imp('α', E.grpd(0)), E.exp('n', E.nat())],
      ty: E.eq(
        E.app('List.take', E.ident('n'), E.ann(E.app('List.nil'), E.list(E.ident('α')))),
        E.app('List.nil'),
      ),
      proof: T.cases('n', {
        zero: T.rfl(),
        succ: () => T.rfl(),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'drop_zero',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(E.app('List.drop', E.natLit(0), E.ident('xs')), E.ident('xs')),
      proof: T.cases('xs', {
        nil: T.rfl(),
        cons: () => T.rfl(),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'drop_nil',
      binders: [E.imp('α', E.grpd(0)), E.exp('n', E.nat())],
      ty: E.eq(
        E.app('List.drop', E.ident('n'), E.ann(E.app('List.nil'), E.list(E.ident('α')))),
        E.app('List.nil'),
      ),
      proof: T.cases('n', {
        zero: T.rfl(),
        succ: () => T.rfl(),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'take_append_drop',
      binders: [E.imp('α', E.grpd(0)), E.exp('n', E.nat()), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app(
          'List.append',
          E.app('List.take', E.ident('n'), E.ident('xs')),
          E.app('List.drop', E.ident('n'), E.ident('xs')),
        ),
        E.ident('xs'),
      ),
      proof: T.induction('n', {
        generalizing: ['xs'],
        zero: T.cases('xs', {
          nil: T.rfl(),
          cons: () => T.rfl(),
        }),
        succ: (_k, ih) =>
          T.cases('xs', {
            nil: T.rfl(),
            cons: (x, t) =>
              T.exact(E.app('congrArg', E.app('List.cons', E.ident(x)), E.app(ih, E.ident(t)))),
          }),
      }),
    });

    elabTacticTheorem(env, {
      name: 'length_take',
      binders: [E.imp('α', E.grpd(0)), E.exp('n', E.nat()), E.exp('xs', E.list(E.ident('α')))],
      ty: E.eq(
        E.app('List.length', E.app('List.take', E.ident('n'), E.ident('xs'))),
        E.app('Nat.min', E.ident('n'), E.app('List.length', E.ident('xs'))),
      ),
      proof: T.induction('n', {
        generalizing: ['xs'],
        zero: T.cases('xs', {
          nil: T.rfl(),
          cons: () => T.rfl(),
        }),
        succ: (_k, ih) =>
          T.cases('xs', {
            nil: T.rfl(),
            cons: (_x, t) => [
              T.rw('Nat.min_succ_succ'),
              T.exact(E.app('congrArg', E.ident('Nat.succ'), E.app(ih, E.ident(t)))),
            ],
          }),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'length_zipWith',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.imp('γ', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('γ'))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('β'))),
      ],
      ty: E.eq(
        E.app('List.length', E.app('List.zipWith', E.ident('f'), E.ident('xs'), E.ident('ys'))),
        E.app('Nat.min', E.app('List.length', E.ident('xs')), E.app('List.length', E.ident('ys'))),
      ),
      proof: T.induction('xs', {
        generalizing: ['ys'],
        nil: T.cases('ys', {
          nil: T.rfl(),
          cons: () => T.rfl(),
        }),
        cons: (_x, _xs1, ih) =>
          T.cases('ys', {
            nil: T.rfl(),
            cons: (_y, ys1) => [
              T.rw('Nat.min_succ_succ'),
              T.exact(E.app('congrArg', E.ident('Nat.succ'), E.app(ih, E.ident(ys1)))),
            ],
          }),
      }),
      isSimp: true,
    });

    elabTacticTheorem(env, {
      name: 'unzip_zip',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('β'))),
      ],
      ty: E.arrow(
        E.eq(E.app('List.length', E.ident('xs')), E.app('List.length', E.ident('ys'))),
        E.eq(
          E.app('List.unzip', E.app('List.zip', E.ident('xs'), E.ident('ys'))),
          E.pair(E.ident('xs'), E.ident('ys')),
        ),
      ),
      proof: T.induction('xs', {
        generalizing: ['ys'],
        nil: T.cases('ys', {
          nil: [T.intro('_'), T.rfl()],
          cons: () => [T.intro('h'), T.contradiction()],
        }),
        cons: (x, xs1, ih) =>
          T.cases('ys', {
            nil: [T.intro('h'), T.contradiction()],
            cons: (y, ys1) => [
              T.intro('h'),
              T.injection('h', ['hlen']),
              T.have(
                'hih',
                E.eq(
                  E.app('List.unzip', E.app('List.zip', E.ident(xs1), E.ident(ys1))),
                  E.pair(E.ident(xs1), E.ident(ys1)),
                ),
                T.exact(E.app(ih, E.impArg(E.ident(ys1)), E.ident('hlen'))),
              ),
              T.refine(E.app('Prod.ext', E.hole('hfst'), E.hole('hsnd'))),
              T.exact(
                E.app(
                  'congrArg',
                  E.app('List.cons', E.ident(x)),
                  E.app(
                    'congrArg',
                    E.lam([E.exp('p', E.app('Prod', E.list(E.ident('α')), E.list(E.ident('β'))))], E.proj(E.ident('p'), 'fst')),
                    E.ident('hih'),
                  ),
                ),
              ),
              T.exact(
                E.app(
                  'congrArg',
                  E.app('List.cons', E.ident(y)),
                  E.app(
                    'congrArg',
                    E.lam([E.exp('p', E.app('Prod', E.list(E.ident('α')), E.list(E.ident('β'))))], E.proj(E.ident('p'), 'snd')),
                    E.ident('hih'),
                  ),
                ),
              ),
            ],
          }),
      }),
    });

    // ========================================================================
    // 7. Membership (`Mem`), Boolean Reflection (`elem`), & `Sublist` Preorder
    // ========================================================================

    elabTacticTheorem(env, {
      name: 'mem_nil_iff',
      binders: [E.imp('α', E.grpd(0)), E.exp('a', E.ident('α'))],
      ty: E.app('Iff', E.app('List.Mem', E.ident('a'), E.app('List.nil')), E.empty()),
      proof: T.exact(E.app('Iff.mk', E.fn(['h'], E.ident('h')), E.fn(['h'], E.ident('h')))),
    });

    elabTacticTheorem(env, {
      name: 'mem_cons_self',
      binders: [E.imp('α', E.grpd(0)), E.exp('x', E.ident('α')), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app('List.Mem', E.ident('x'), E.app('List.cons', E.ident('x'), E.ident('xs'))),
      proof: [T.left(), T.rfl()],
    });

    elabTacticTheorem(env, {
      name: 'mem_cons_of_mem',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('a', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
        E.exp('x', E.ident('α')),
      ],
      ty: E.arrow(
        E.app('List.Mem', E.ident('a'), E.ident('xs')),
        E.app('List.Mem', E.ident('a'), E.app('List.cons', E.ident('x'), E.ident('xs'))),
      ),
      proof: [T.intro('h'), T.right(), T.exact('h')],
    });

    elabTacticTheorem(env, {
      name: 'mem_append_mp',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('a', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.app('List.Mem', E.ident('a'), E.app('List.append', E.ident('xs'), E.ident('ys'))),
        E.sum(
          E.app('List.Mem', E.ident('a'), E.ident('xs')),
          E.app('List.Mem', E.ident('a'), E.ident('ys')),
        ),
      ),
      proof: T.induction('xs', {
        nil: [T.intro('h'), T.right(), T.exact('h')],
        cons: (_x, _xs1, ih) => [
          T.intro('h'),
          T.cases('h', {
            inl: (heq) => [T.left(), T.left(), T.exact(heq)],
            inr: (htail) => [
              T.have(
                'hSub',
                E.sum(
                  E.app('List.Mem', E.ident('a'), E.ident(_xs1)),
                  E.app('List.Mem', E.ident('a'), E.ident('ys')),
                ),
                T.exact(E.app(ih, E.ident(htail))),
              ),
              T.cases('hSub', {
                inl: (hxs) => [T.left(), T.right(), T.exact(hxs)],
                inr: (hys) => [T.right(), T.exact(hys)],
              }),
            ],
          }),
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'mem_append_mpr',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('a', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
        E.imp('ys', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.sum(
          E.app('List.Mem', E.ident('a'), E.ident('xs')),
          E.app('List.Mem', E.ident('a'), E.ident('ys')),
        ),
        E.app('List.Mem', E.ident('a'), E.app('List.append', E.ident('xs'), E.ident('ys'))),
      ),
      proof: T.induction('xs', {
        nil: [
          T.intro('h'),
          T.cases('h', {
            inl: () => T.contradiction(),
            inr: (hys) => T.exact(hys),
          }),
        ],
        cons: (_x, _xs1, ih) => [
          T.intro('h'),
          T.cases('h', {
            inl: (hcons) =>
              T.cases(hcons, {
                inl: (heq) => [T.left(), T.exact(heq)],
                inr: (hxs1) => [
                  T.right(),
                  T.exact(
                    E.app(
                      ih,
                      E.ann(
                        E.app('Sum.inl', E.ident(hxs1)),
                        E.sum(
                          E.app('List.Mem', E.ident('a'), E.ident(_xs1)),
                          E.app('List.Mem', E.ident('a'), E.ident('ys')),
                        ),
                      ),
                    ),
                  ),
                ],
              }),
            inr: (hys) => [
              T.right(),
              T.exact(
                E.app(
                  ih,
                  E.ann(
                    E.app('Sum.inr', E.ident(hys)),
                    E.sum(
                      E.app('List.Mem', E.ident('a'), E.ident(_xs1)),
                      E.app('List.Mem', E.ident('a'), E.ident('ys')),
                    ),
                  ),
                ),
              ),
            ],
          }),
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'mem_append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('a', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.app(
        'Iff',
        E.app('List.Mem', E.ident('a'), E.app('List.append', E.ident('xs'), E.ident('ys'))),
        E.sum(
          E.app('List.Mem', E.ident('a'), E.ident('xs')),
          E.app('List.Mem', E.ident('a'), E.ident('ys')),
        ),
      ),
      proof: [
        T.refine(E.app('Iff.mk', E.hole('mp'), E.hole('mpr'))),
        T.focus([T.intro('h'), T.exact(E.app('List.mem_append_mp', E.ident('h')))]),
        T.focus([T.intro('h'), T.exact(E.app('List.mem_append_mpr', E.ident('h')))]),
      ],
    });

    elabTacticTheorem(env, {
      name: 'mem_map',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
        E.imp('a', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.app('List.Mem', E.ident('a'), E.ident('xs')),
        E.app('List.Mem', E.app(E.ident('f'), E.ident('a')), E.app('List.map', E.ident('f'), E.ident('xs'))),
      ),
      proof: T.induction('xs', {
        nil: [T.intro('h'), T.contradiction()],
        cons: (_x, _xs1, ih) => [
          T.intro('h'),
          T.cases('h', {
            inl: (heq) => [T.left(), T.exact(E.app('congrArg', E.ident('f'), E.ident(heq)))],
            inr: (hm) => [T.right(), T.exact(E.app(ih, E.ident(hm)))],
          }),
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'elem_eq_true_of_mem',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('eqA', E.app('BEq', E.ident('α'))),
        E.inst('reflA', E.app('ReflBEq', E.ident('α'))),
        E.imp('a', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.app('List.Mem', E.ident('a'), E.ident('xs')),
        E.eq(E.app('List.elem', E.ident('a'), E.ident('xs')), E.boolLit(true)),
      ),
      proof: T.induction('xs', {
        nil: [T.intro('h'), T.contradiction()],
        cons: (x, _xs1, ih) => [
          T.intro('h'),
          T.cases('h', {
            inl: (heq) => [
              T.rw(heq),
              T.rw(E.app('ReflBEq.rfl', E.ident(x))),
              T.rfl(),
            ],
            inr: (hm) => [T.rw(E.app(ih, E.ident(hm))), T.simp()],
          }),
        ],
      }),
    });

    elabTacticTheorem(env, {
      name: 'mem_of_elem_eq_true',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('eqA', E.app('BEq', E.ident('α'))),
        E.inst('lawA', E.app('LawfulBEq', E.ident('α'))),
        E.imp('a', E.ident('α')),
        E.imp('xs', E.list(E.ident('α'))),
      ],
      ty: E.arrow(
        E.eq(E.app('List.elem', E.ident('a'), E.ident('xs')), E.boolLit(true)),
        E.app('List.Mem', E.ident('a'), E.ident('xs')),
      ),
      proof: T.induction('xs', {
        nil: [T.intro('h'), T.contradiction()],
        cons: (x, _xs1, ih) =>
          T.cases(E.app('BEq.beq', E.ident('a'), E.ident(x)), {
            eqName: 'hBeq',
            false: [T.rw('hBeq'), T.intro('h'), T.right(), T.exact(E.app(ih, E.ident('h')))],
            true: [
              T.intro('_'),
              T.left(),
              T.exact(E.app('LawfulBEq.eq_of_beq', E.ident('hBeq'))),
            ],
          }),
      }),
    });

    elabTacticTheorem(env, {
      name: 'elem_eq_true_iff_mem',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('eqA', E.app('BEq', E.ident('α'))),
        E.inst('reflA', E.app('ReflBEq', E.ident('α'))),
        E.inst('lawA', E.app('LawfulBEq', E.ident('α'))),
        E.exp('a', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.app(
        'Iff',
        E.eq(E.app('List.elem', E.ident('a'), E.ident('xs')), E.boolLit(true)),
        E.app('List.Mem', E.ident('a'), E.ident('xs')),
      ),
      proof: [
        T.refine(E.app('Iff.mk', E.hole('mp'), E.hole('mpr'))),
        T.focus([T.intro('h'), T.exact(E.app('List.mem_of_elem_eq_true', E.ident('h')))]),
        T.focus([T.intro('h'), T.exact(E.app('List.elem_eq_true_of_mem', E.ident('h')))]),
      ],
    });

    // `Sublist` Preorder & Monotonicity
    env.withNamespace('Sublist', () => {
      elabTacticTheorem(env, {
        name: 'nil_sublist',
        binders: [E.imp('α', E.grpd(0)), E.exp('ys', E.list(E.ident('α')))],
        ty: E.app('List.Sublist', E.app('List.nil'), E.ident('ys')),
        proof: T.cases('ys', {
          nil: T.exact(E.tt()),
          cons: () => T.exact(E.tt()),
        }),
      });

      elabTacticTheorem(env, {
        name: 'refl',
        binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
        ty: E.app('List.Sublist', E.ident('xs'), E.ident('xs')),
        proof: T.induction('xs', {
          nil: T.exact(E.tt()),
          cons: (_x, _xs1, ih) => [T.right(), T.split(), T.rfl(), T.exact(ih)],
        }),
      });

      elabTacticTheorem(env, {
        name: 'cons',
        binders: [
          E.imp('α', E.grpd(0)),
          E.imp('xs', E.list(E.ident('α'))),
          E.imp('ys', E.list(E.ident('α'))),
          E.exp('y', E.ident('α')),
        ],
        ty: E.arrow(
          E.app('List.Sublist', E.ident('xs'), E.ident('ys')),
          E.app('List.Sublist', E.ident('xs'), E.app('List.cons', E.ident('y'), E.ident('ys'))),
        ),
        proof: T.cases('xs', {
          nil: [T.intro('_'), T.exact(E.tt())],
          cons: () => [T.intro('h'), T.left(), T.exact('h')],
        }),
      });

      elabTacticTheorem(env, {
        name: 'cons2',
        binders: [
          E.imp('α', E.grpd(0)),
          E.imp('xs', E.list(E.ident('α'))),
          E.imp('ys', E.list(E.ident('α'))),
          E.exp('x', E.ident('α')),
        ],
        ty: E.arrow(
          E.app('List.Sublist', E.ident('xs'), E.ident('ys')),
          E.app(
            'List.Sublist',
            E.app('List.cons', E.ident('x'), E.ident('xs')),
            E.app('List.cons', E.ident('x'), E.ident('ys')),
          ),
        ),
        proof: [T.intro('h'), T.right(), T.split(), T.rfl(), T.exact('h')],
      });

      // Extracted step lemma so `Sublist` does not duplicate 5 nested `cases` bodies in one term!
      elabTacticTheorem(env, {
        name: 'trans_cons_cons',
        binders: [
          E.imp('α', E.grpd(0)),
          E.exp('x', E.ident('α')),
          E.exp('xs1', E.list(E.ident('α'))),
          E.exp('y', E.ident('α')),
          E.exp('ys1', E.list(E.ident('α'))),
          E.exp('z', E.ident('α')),
          E.exp('zs1', E.list(E.ident('α'))),
          E.exp(
            'ih',
            E.pi(
              [E.exp('u', E.list(E.ident('α'))), E.exp('v', E.list(E.ident('α')))],
              E.arrow(
                E.app('List.Sublist', E.ident('u'), E.ident('v')),
                E.app('List.Sublist', E.ident('v'), E.ident('zs1')),
                E.app('List.Sublist', E.ident('u'), E.ident('zs1')),
              ),
            ),
          ),
          E.exp(
            'hxy',
            E.sum(
              E.app('List.Sublist', E.app('List.cons', E.ident('x'), E.ident('xs1')), E.ident('ys1')),
              E.app(
                'Prod',
                E.eq(E.ident('x'), E.ident('y')),
                E.app('List.Sublist', E.ident('xs1'), E.ident('ys1')),
              ),
            ),
          ),
          E.exp(
            'hyz',
            E.sum(
              E.app('List.Sublist', E.app('List.cons', E.ident('y'), E.ident('ys1')), E.ident('zs1')),
              E.app(
                'Prod',
                E.eq(E.ident('y'), E.ident('z')),
                E.app('List.Sublist', E.ident('ys1'), E.ident('zs1')),
              ),
            ),
          ),
        ],
        ty: E.sum(
          E.app('List.Sublist', E.app('List.cons', E.ident('x'), E.ident('xs1')), E.ident('zs1')),
          E.app(
            'Prod',
            E.eq(E.ident('x'), E.ident('z')),
            E.app('List.Sublist', E.ident('xs1'), E.ident('zs1')),
          ),
        ),
        proof: T.cases('hyz', {
          inl: (hyz1) => [
            T.left(),
            T.exact(
              E.app(
                E.ident('ih'),
                E.app('List.cons', E.ident('x'), E.ident('xs1')),
                E.app('List.cons', E.ident('y'), E.ident('ys1')),
                E.ident('hxy'),
                E.ident(hyz1),
              ),
            ),
          ],
          inr: (hp) =>
            T.cases('hxy', {
              inl: (hxy1) => [
                T.left(),
                T.exact(
                  E.app(
                    E.ident('ih'),
                    E.app('List.cons', E.ident('x'), E.ident('xs1')),
                    E.ident('ys1'),
                    E.ident(hxy1),
                    E.proj(E.ident(hp), 'snd'),
                  ),
                ),
              ],
              inr: (hq) => [
                T.right(),
                T.split(),
                T.focus([
                  T.trans(E.ident('y')),
                  T.exact(E.proj(E.ident(hq), 'fst')),
                  T.exact(E.proj(E.ident(hp), 'fst')),
                ]),
                T.exact(
                  E.app(
                    E.ident('ih'),
                    E.ident('xs1'),
                    E.ident('ys1'),
                    E.proj(E.ident(hq), 'snd'),
                    E.proj(E.ident(hp), 'snd'),
                  ),
                ),
              ],
            }),
        }),
      });

      elabTacticTheorem(env, {
        name: 'trans',
        binders: [
          E.imp('α', E.grpd(0)),
          E.imp('xs', E.list(E.ident('α'))),
          E.imp('ys', E.list(E.ident('α'))),
          E.imp('zs', E.list(E.ident('α'))),
        ],
        ty: E.arrow(
          E.app('List.Sublist', E.ident('xs'), E.ident('ys')),
          E.app('List.Sublist', E.ident('ys'), E.ident('zs')),
          E.app('List.Sublist', E.ident('xs'), E.ident('zs')),
        ),
        proof: T.induction('zs', {
          generalizing: ['xs', 'ys'],
          nil: T.cases('ys', {
            nil: [T.intros('hxy', '_hyz'), T.exact('hxy')],
            cons: () => [T.intros('_hxy', 'hyz'), T.contradiction()],
          }),
          cons: (z, zs1, ih) =>
            T.cases('xs', {
              nil: [T.intros('_hxy', '_hyz'), T.exact(E.tt())],
              cons: (x, xs1) =>
                T.cases('ys', {
                  nil: [T.intros('hxy', '_hyz'), T.contradiction()],
                  cons: (y, ys1) => [
                    T.intros('hxy', 'hyz'),
                    T.exact(
                      E.app(
                        'List.Sublist.trans_cons_cons',
                        E.ident(x),
                        E.ident(xs1),
                        E.ident(y),
                        E.ident(ys1),
                        E.ident(z),
                        E.ident(zs1),
                        E.explicitRef(ih),
                        E.ident('hxy'),
                        E.ident('hyz'),
                      ),
                    ),
                  ],
                }),
            }),
        }),
      });

      elabTacticTheorem(env, {
        name: 'length_le',
        binders: [
          E.imp('α', E.grpd(0)),
          E.imp('xs', E.list(E.ident('α'))),
          E.imp('ys', E.list(E.ident('α'))),
        ],
        ty: E.arrow(
          E.app('List.Sublist', E.ident('xs'), E.ident('ys')),
          E.app('Nat.leProp', E.app('List.length', E.ident('xs')), E.app('List.length', E.ident('ys'))),
        ),
        proof: T.induction('ys', {
          generalizing: ['xs'],
          nil: T.cases('xs', {
            nil: [T.intro('_'), T.exact(E.tt())],
            cons: () => [T.intro('h'), T.contradiction()],
          }),
            cons: (_y, ys1, ih) =>
              T.cases('xs', {
                nil: [T.intro('_'), T.exact(E.tt())],
                cons: (x, xs1) => [
                  T.intro('h'),
                  T.cases('h', {
                    inl: (h1) =>
                      T.exact(
                        E.app(
                          'Nat.le_trans',
                          E.impArg(E.app('List.length', E.ident(xs1))),
                          E.impArg(E.app('Nat.succ', E.app('List.length', E.ident(xs1)))),
                          E.impArg(E.app('List.length', E.ident(ys1))),
                          E.app(
                            'Nat.le_step',
                            E.impArg(E.app('List.length', E.ident(xs1))),
                            E.impArg(E.app('List.length', E.ident(xs1))),
                            E.app('Nat.le_refl', E.app('List.length', E.ident(xs1))),
                          ),
                          E.app(
                            E.explicitRef(ih),
                            E.app('List.cons', E.ident(x), E.ident(xs1)),
                            E.ident(h1),
                          ),
                        ),
                      ),
                    inr: (hp) =>
                      T.exact(E.app(E.explicitRef(ih), E.ident(xs1), E.proj(E.ident(hp), 'snd'))),
                  }),
                ],
              }),
        }),
      });
    });

    elabTacticTheorem(env, {
      name: 'filter_sublist',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('p', E.arrow(E.ident('α'), E.bool())),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.app('List.Sublist', E.app('List.filter', E.ident('p'), E.ident('xs')), E.ident('xs')),
      proof: T.induction('xs', {
        nil: T.exact(E.tt()),
        cons: (x, _xs1, ih) =>
          T.cases(E.app(E.ident('p'), E.ident(x)), {
            false: T.exact(E.app('List.Sublist.cons', E.ident(x), E.ident(ih))),
            true: T.exact(E.app('List.Sublist.cons2', E.ident(x), E.ident(ih))),
          }),
      }),
    });
  });

  // ==========================================================================
  // 8. Verified Typeclass Instances on `List α` (`ReflBEq`, `LawfulBEq`, `DecidableEq`)
  // ==========================================================================

  elabDef(env, {
    name: 'instReflBEqList',
    binders: [
      E.imp('α', E.grpd(0)),
      E.inst('eqA', E.app('BEq', E.ident('α'))),
      E.inst('reflA', E.app('ReflBEq', E.ident('α'))),
    ],
    ty: E.app('ReflBEq', E.list(E.ident('α'))),
    body: E.app(
      'ReflBEq.mk',
      E.lam([E.exp('xs', E.list(E.ident('α')))], E.app('List.beq_refl', E.ident('xs'))),
    ),
    isInstance: true,
    instanceClass: 'ReflBEq',
  });

  elabDef(env, {
    name: 'instLawfulBEqList',
    binders: [
      E.imp('α', E.grpd(0)),
      E.inst('eqA', E.app('BEq', E.ident('α'))),
      E.inst('lawA', E.app('LawfulBEq', E.ident('α'))),
    ],
    ty: E.app('LawfulBEq', E.list(E.ident('α'))),
    body: E.app(
      'LawfulBEq.mk',
      E.lam(
        [
          E.imp('a', E.list(E.ident('α'))),
          E.imp('b', E.list(E.ident('α'))),
          E.exp('h', E.eq(E.app('BEq.beq', E.ident('a'), E.ident('b')), E.boolLit(true))),
        ],
        E.app('List.eq_of_beq', E.ident('h')),
      ),
    ),
    isInstance: true,
    instanceClass: 'LawfulBEq',
  });

  elabDef(env, {
    name: 'instDecidableEqList',
    binders: [E.imp('α', E.grpd(0)), E.inst('da', E.app('DecidableEq', E.ident('α')))],
    ty: E.app('DecidableEq', E.list(E.ident('α'))),
    body: E.app(
      'DecidableEq.mk',
      E.lam(
        [E.exp('xs', E.list(E.ident('α'))), E.exp('ys', E.list(E.ident('α')))],
        E.app('List.decEq', E.ident('xs'), E.ident('ys')),
      ),
    ),
    isInstance: true,
    instanceClass: 'DecidableEq',
  });

  return env;
}
