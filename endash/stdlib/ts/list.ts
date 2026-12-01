/**
 * Core Replication of Lean 4's `Init.Data.List` (`endash/src/stdlib/list.ts`).
 *
 * Implements ~40 canonical operations, proof-carrying accessors (`head`, `get`),
 * structural relations (`Mem`, `Sublist`, `Pairwise`), and typeclass instances
 * (`Inhabited`, `Append`, `BEq`, `Functor`, `Monad`) inside `endash`'s `Grpd(0)`
 * universe using `elabDef`, `compileMatch1`, and `compileMatch2`.
 */

import { emptyElim, lamG } from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import {
  MType,
  P,
  buildConsSurface,
  compileMatch1,
  compileMatch2,
} from '../../prebuilt/types/elab/match';

export function installList(env: ElabEnv): ElabEnv {
  env.withNamespace('List', () => {
    // ========================================================================
    // 1. Constructors & Basic Predicates
    // ========================================================================

    elabDef(env, {
      name: 'nil',
      binders: [E.imp('α', E.grpd(0))],
      ty: E.list(E.ident('α')),
      body: E.listLit([], E.ident('α')),
    });

    elabDef(env, {
      name: 'cons',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('head', E.ident('α')),
        E.exp('tail', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('α')),
      body: buildConsSurface(E.ident('α'), E.ident('head'), E.ident('tail')),
    });

    elabDef(env, {
      name: 'singleton',
      binders: [E.imp('α', E.grpd(0)), E.exp('a', E.ident('α'))],
      ty: E.list(E.ident('α')),
      body: E.listLit([E.ident('a')], E.ident('α')),
    });

    elabDef(env, {
      name: 'isEmpty',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.bool(),
        clauses: [
          { pat: P.nil(), body: E.boolLit(true) },
          { pat: P.cons('_h', '_t'), body: E.boolLit(false) },
        ],
      }),
    });

    // ========================================================================
    // 2. Length & Tail-Recursive `lengthTR`
    // ========================================================================

    elabDef(env, {
      name: 'length',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.nat(),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.nat(),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.natLit(0) },
          { pat: P.cons('_h', '_t'), body: E.app('Nat.succ', E.ident('ih')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'lengthTRAux',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('acc', E.nat()),
      ],
      ty: E.nat(),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('xs'),
          scrutineeType: MType.list(E.ident('α')),
          returnTy: E.arrow(E.nat(), E.nat()),
          ihName: 'ih',
          clauses: [
            { pat: P.nil(), body: E.fn(['a'], E.ident('a')) },
            {
              pat: P.cons('_h', '_t'),
              body: E.fn(['a'], E.app(E.ident('ih'), E.app('Nat.succ', E.ident('a')))),
            },
          ],
        }),
        E.ident('acc'),
      ),
    });

    elabDef(env, {
      name: 'lengthTR',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.nat(),
      body: E.app('List.lengthTRAux', E.ident('xs'), E.natLit(0)),
    });

    // ========================================================================
    // 3. Heads, Tails, & Proof-Carrying Indexing (`head`, `get`)
    // ========================================================================

    elabDef(env, {
      name: 'head?',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app('Option', E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.app('Option', E.ident('α')),
        clauses: [
          { pat: P.nil(), body: E.app('Option.none') },
          { pat: P.cons('h', '_t'), body: E.app('Option.some', E.ident('h')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'headD',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('fallback', E.ident('α')),
      ],
      ty: E.ident('α'),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.ident('α'),
        clauses: [
          { pat: P.nil(), body: E.ident('fallback') },
          { pat: P.cons('h', '_t'), body: E.ident('h') },
        ],
      }),
    });

    // Proof-carrying `List.head : (xs : List α) -> Ne xs [] -> α`
    elabDef(env, {
      name: 'head',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('h', E.app('Ne', E.ident('xs'), E.app('List.nil'))),
      ],
      ty: E.ident('α'),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('xs'),
          scrutineeType: MType.list(E.ident('α')),
          returnTy: (zs) =>
            E.arrow(E.app('Ne', zs, E.listLit([], E.ident('α'))), E.ident('α')),
          clauses: [
            {
              pat: P.nil(),
              body: E.fn(['hne'], E.app('absurd', E.rfl(), E.ident('hne'))),
            },
            {
              pat: P.cons('x', '_t'),
              body: E.fn(['_hne'], E.ident('x')),
            },
          ],
        }),
        E.ident('h'),
      ),
    });

    elabDef(env, {
      name: 'tail',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.list(E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('α')),
        clauses: [
          { pat: P.nil(), body: E.app('List.nil') },
          { pat: P.cons('_h', 't'), body: E.ident('t') },
        ],
      }),
    });

    elabDef(env, {
      name: 'tail?',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app('Option', E.list(E.ident('α'))),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.app('Option', E.list(E.ident('α'))),
        clauses: [
          { pat: P.nil(), body: E.app('Option.none') },
          { pat: P.cons('_h', 't'), body: E.app('Option.some', E.ident('t')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'tailD',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('fallback', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('α')),
        clauses: [
          { pat: P.nil(), body: E.ident('fallback') },
          { pat: P.cons('_h', 't'), body: E.ident('t') },
        ],
      }),
    });

    elabDef(env, {
      name: 'get?',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('n', E.nat()),
      ],
      ty: E.app('Option', E.ident('α')),
      body: compileMatch2({
        scrutinee1: E.ident('xs'),
        type1: MType.list(E.ident('α')),
        scrutinee2: E.ident('n'),
        type2: MType.nat(),
        returnTy: E.app('Option', E.ident('α')),
        ih1Name: 'ihGet',
        clauses: [
          { pat1: P.nil(), pat2: P.wild(), body: E.app('Option.none') },
          { pat1: P.cons('x', '_t'), pat2: P.zero(), body: E.app('Option.some', E.ident('x')) },
          {
            pat1: P.cons('_x', '_t'),
            pat2: P.succ('k'),
            body: E.app(E.ident('ihGet'), E.ident('k')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'getD',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('n', E.nat()),
        E.exp('fallback', E.ident('α')),
      ],
      ty: E.ident('α'),
      body: E.app('Option.getD', E.app('List.get?', E.ident('xs'), E.ident('n')), E.ident('fallback')),
    });

    // Proof-carrying `List.get : (xs : List α) -> Fin (List.length xs) -> α`
    // Note: `[10, 20, 30, 40].get ⟨2, ()⟩` computes judgmentally to `30` by `rfl`!
    const exFalsoCore = E.core(
      lamG('A', { tag: 'grpd-u', level: 0 }, (A) =>
        lamG('e', { tag: 'empty-grpd' }, (e) => emptyElim('_', () => A, e)),
      ),
    );
    elabDef(env, {
      name: 'getByLt',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('idx', E.nat()),
        E.exp('hLt', E.app('Nat.ltProp', E.ident('idx'), E.app('List.length', E.ident('xs')))),
      ],
      ty: E.ident('α'),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('xs'),
          scrutineeType: MType.list(E.ident('α')),
          returnTy: (zs) =>
            E.pi(
              [
                E.exp('i', E.nat()),
                E.exp('h', E.app('Nat.ltProp', E.ident('i'), E.app('List.length', zs))),
              ],
              E.ident('α'),
            ),
          ihName: 'ihGetLt',
          clauses: [
            {
              pat: P.nil(),
              body: E.fn(['_i', 'hEmpty'], E.app(exFalsoCore, E.ident('α'), E.ident('hEmpty'))),
            },
            {
              pat: P.cons('x', 't'),
              body: E.lam(
                [E.exp('i', E.nat())],
                compileMatch1({
                  scrutinee: E.ident('i'),
                  scrutineeType: MType.nat(),
                  returnTy: (iv) =>
                    E.arrow(
                      E.app('Nat.ltProp', iv, E.app('Nat.succ', E.app('List.length', E.ident('t')))),
                      E.ident('α'),
                    ),
                  clauses: [
                    { pat: P.zero(), body: E.fn(['_h'], E.ident('x')) },
                    {
                      pat: P.succ('k'),
                      body: E.fn(['hk'], E.app(E.ident('ihGetLt'), E.ident('k'), E.ident('hk'))),
                    },
                  ],
                }),
              ),
            },
          ],
        }),
        E.ident('idx'),
        E.ident('hLt'),
      ),
    });

    elabDef(env, {
      name: 'get',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('i', E.app('Fin', E.app('List.length', E.ident('xs')))),
      ],
      ty: E.ident('α'),
      body: E.app(
        'List.getByLt',
        E.ident('xs'),
        E.proj(E.ident('i'), 'fst'),
        E.proj(E.ident('i'), 'snd'),
      ),
    });

    elabDef(env, {
      name: 'set',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('n', E.nat()),
        E.exp('a', E.ident('α')),
      ],
      ty: E.list(E.ident('α')),
      body: compileMatch2({
        scrutinee1: E.ident('xs'),
        type1: MType.list(E.ident('α')),
        scrutinee2: E.ident('n'),
        type2: MType.nat(),
        returnTy: E.list(E.ident('α')),
        ih1Name: 'ihSet',
        clauses: [
          { pat1: P.nil(), pat2: P.wild(), body: E.app('List.nil') },
          {
            pat1: P.cons('_x', 't'),
            pat2: P.zero(),
            body: E.app('List.cons', E.ident('a'), E.ident('t')),
          },
          {
            pat1: P.cons('x', '_t'),
            pat2: P.succ('k'),
            body: E.app('List.cons', E.ident('x'), E.app(E.ident('ihSet'), E.ident('k'))),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'getLastD',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('fallback', E.ident('α')),
      ],
      ty: E.ident('α'),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('xs'),
          scrutineeType: MType.list(E.ident('α')),
          returnTy: E.arrow(E.ident('α'), E.ident('α')),
          ihName: 'ihLast',
          clauses: [
            { pat: P.nil(), body: E.fn(['fb'], E.ident('fb')) },
            { pat: P.cons('x', '_t'), body: E.fn(['_fb'], E.app(E.ident('ihLast'), E.ident('x'))) },
          ],
        }),
        E.ident('fallback'),
      ),
    });

    elabDef(env, {
      name: 'getLast?',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.app('Option', E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.app('Option', E.ident('α')),
        clauses: [
          { pat: P.nil(), body: E.app('Option.none') },
          {
            pat: P.cons('x', 't'),
            body: E.app('Option.some', E.app('List.getLastD', E.ident('t'), E.ident('x'))),
          },
        ],
      }),
    });

    // ========================================================================
    // 4. Append, Concat, Reverse, Tail-Recursive `appendTR`, Map, Filter, Folds
    // ========================================================================

    elabDef(env, {
      name: 'append',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('α')),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.ident('ys') },
          { pat: P.cons('x', '_t'), body: E.app('List.cons', E.ident('x'), E.ident('ih')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'concat',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('a', E.ident('α')),
      ],
      ty: E.list(E.ident('α')),
      body: E.app('List.append', E.ident('xs'), E.app('List.singleton', E.ident('a'))),
    });

    elabDef(env, {
      name: 'reverseAux',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('acc', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('α')),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('xs'),
          scrutineeType: MType.list(E.ident('α')),
          returnTy: E.arrow(E.list(E.ident('α')), E.list(E.ident('α'))),
          ihName: 'ihRev',
          clauses: [
            { pat: P.nil(), body: E.fn(['ac'], E.ident('ac')) },
            {
              pat: P.cons('x', '_t'),
              body: E.fn(['ac'], E.app(E.ident('ihRev'), E.app('List.cons', E.ident('x'), E.ident('ac')))),
            },
          ],
        }),
        E.ident('acc'),
      ),
    });

    elabDef(env, {
      name: 'reverse',
      binders: [E.imp('α', E.grpd(0)), E.exp('xs', E.list(E.ident('α')))],
      ty: E.list(E.ident('α')),
      body: E.app('List.reverseAux', E.ident('xs'), E.app('List.nil')),
    });

    elabDef(env, {
      name: 'appendTR',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('α')),
      body: E.app('List.reverseAux', E.app('List.reverse', E.ident('xs')), E.ident('ys')),
    });

    elabDef(env, {
      name: 'map',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('β')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('β')),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.app('List.nil') },
          {
            pat: P.cons('x', '_t'),
            body: E.app('List.cons', E.app(E.ident('f'), E.ident('x')), E.ident('ih')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'mapIdxAux',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.nat(), E.ident('α'), E.ident('β'))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('idx', E.nat()),
      ],
      ty: E.list(E.ident('β')),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('xs'),
          scrutineeType: MType.list(E.ident('α')),
          returnTy: E.arrow(E.nat(), E.list(E.ident('β'))),
          ihName: 'ihMapIdx',
          clauses: [
            { pat: P.nil(), body: E.fn(['_i'], E.app('List.nil')) },
            {
              pat: P.cons('x', '_t'),
              body: E.fn(['i'],
                E.app(
                  'List.cons',
                  E.app(E.ident('f'), E.ident('i'), E.ident('x')),
                  E.app(E.ident('ihMapIdx'), E.app('Nat.succ', E.ident('i'))),
                ),
              ),
            },
          ],
        }),
        E.ident('idx'),
      ),
    });

    elabDef(env, {
      name: 'mapIdx',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.nat(), E.ident('α'), E.ident('β'))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('β')),
      body: E.app('List.mapIdxAux', E.ident('f'), E.ident('xs'), E.natLit(0)),
    });

    elabDef(env, {
      name: 'filter',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('p', E.arrow(E.ident('α'), E.bool())),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('α')),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.app('List.nil') },
          {
            pat: P.cons('x', '_t'),
            body: E.ifBool(
              E.app(E.ident('p'), E.ident('x')),
              E.app('List.cons', E.ident('x'), E.ident('ih')),
              E.ident('ih'),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'filterMap',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.app('Option', E.ident('β')))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('β')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('β')),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.app('List.nil') },
          {
            pat: P.cons('x', '_t'),
            body: compileMatch1({
              scrutinee: E.app(E.ident('f'), E.ident('x')),
              scrutineeType: MType.option(E.ident('β')),
              returnTy: E.list(E.ident('β')),
              clauses: [
                { pat: P.none(), body: E.ident('ih') },
                { pat: P.some('y'), body: E.app('List.cons', E.ident('y'), E.ident('ih')) },
              ],
            }),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'foldr',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('β'))),
        E.exp('init', E.ident('β')),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.ident('β'),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.ident('β'),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.ident('init') },
          { pat: P.cons('x', '_t'), body: E.app(E.ident('f'), E.ident('x'), E.ident('ih')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'foldl',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('α'))),
        E.exp('init', E.ident('α')),
        E.exp('xs', E.list(E.ident('β'))),
      ],
      ty: E.ident('α'),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('xs'),
          scrutineeType: MType.list(E.ident('β')),
          returnTy: E.arrow(E.ident('α'), E.ident('α')),
          ihName: 'ihFoldl',
          clauses: [
            { pat: P.nil(), body: E.fn(['ac'], E.ident('ac')) },
            {
              pat: P.cons('x', '_t'),
              body: E.fn(['ac'], E.app(E.ident('ihFoldl'), E.app(E.ident('f'), E.ident('ac'), E.ident('x')))),
            },
          ],
        }),
        E.ident('init'),
      ),
    });

    elabDef(env, {
      name: 'flatten',
      binders: [E.imp('α', E.grpd(0)), E.exp('xss', E.list(E.list(E.ident('α'))))],
      ty: E.list(E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('xss'),
        scrutineeType: MType.list(E.list(E.ident('α'))),
        returnTy: E.list(E.ident('α')),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.app('List.nil') },
          { pat: P.cons('xs', '_rest'), body: E.app('List.append', E.ident('xs'), E.ident('ih')) },
        ],
      }),
    });

    elabDef(env, {
      name: 'flatMap',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.list(E.ident('β')))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.list(E.ident('β')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('β')),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.app('List.nil') },
          {
            pat: P.cons('x', '_t'),
            body: E.app('List.append', E.app(E.ident('f'), E.ident('x')), E.ident('ih')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'replicate',
      binders: [E.imp('α', E.grpd(0)), E.exp('n', E.nat()), E.exp('a', E.ident('α'))],
      ty: E.list(E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('n'),
        scrutineeType: MType.nat(),
        returnTy: E.list(E.ident('α')),
        ihName: 'ih',
        clauses: [
          { pat: P.zero(), body: E.app('List.nil') },
          { pat: P.succ('_k'), body: E.app('List.cons', E.ident('a'), E.ident('ih')) },
        ],
      }),
    });

    // ========================================================================
    // 5. Slicing, Partitioning, Searching, Zipping, Ranges, & Boolean Equality
    // ========================================================================

    elabDef(env, {
      name: 'take',
      binders: [E.imp('α', E.grpd(0)), E.exp('n', E.nat()), E.exp('xs', E.list(E.ident('α')))],
      ty: E.list(E.ident('α')),
      body: compileMatch2({
        scrutinee1: E.ident('n'),
        type1: MType.nat(),
        scrutinee2: E.ident('xs'),
        type2: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('α')),
        ih1Name: 'ihTake',
        clauses: [
          { pat1: P.zero(), pat2: P.wild(), body: E.app('List.nil') },
          { pat1: P.succ('_k'), pat2: P.nil(), body: E.app('List.nil') },
          {
            pat1: P.succ('_k'),
            pat2: P.cons('x', 't'),
            body: E.app('List.cons', E.ident('x'), E.app(E.ident('ihTake'), E.ident('t'))),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'drop',
      binders: [E.imp('α', E.grpd(0)), E.exp('n', E.nat()), E.exp('xs', E.list(E.ident('α')))],
      ty: E.list(E.ident('α')),
      body: compileMatch2({
        scrutinee1: E.ident('n'),
        type1: MType.nat(),
        scrutinee2: E.ident('xs'),
        type2: MType.list(E.ident('α')),
        returnTy: E.list(E.ident('α')),
        ih1Name: 'ihDrop',
        clauses: [
          { pat1: P.zero(), pat2: P.wild('ys'), body: E.ident('ys') },
          { pat1: P.succ('_k'), pat2: P.nil(), body: E.app('List.nil') },
          {
            pat1: P.succ('_k'),
            pat2: P.cons('_x', 't'),
            body: E.app(E.ident('ihDrop'), E.ident('t')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'partition',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('p', E.arrow(E.ident('α'), E.bool())),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.app('Prod', E.list(E.ident('α')), E.list(E.ident('α'))),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.app('Prod', E.list(E.ident('α')), E.list(E.ident('α'))),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.pair(E.app('List.nil'), E.app('List.nil')) },
          {
            pat: P.cons('x', '_t'),
            body: E.ifBool(
              E.app(E.ident('p'), E.ident('x')),
              E.pair(
                E.app('List.cons', E.ident('x'), E.proj(E.ident('ih'), 'fst')),
                E.proj(E.ident('ih'), 'snd'),
              ),
              E.pair(
                E.proj(E.ident('ih'), 'fst'),
                E.app('List.cons', E.ident('x'), E.proj(E.ident('ih'), 'snd')),
              ),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'elem',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('inst', E.app('BEq', E.ident('α'))),
        E.exp('a', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.bool(),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.boolLit(false) },
          {
            pat: P.cons('x', '_t'),
            body: E.app('Bool.or', E.app('BEq.beq', E.ident('a'), E.ident('x')), E.ident('ih')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'contains',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('inst', E.app('BEq', E.ident('α'))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('a', E.ident('α')),
      ],
      ty: E.bool(),
      body: E.app('List.elem', E.ident('a'), E.ident('xs')),
    });

    elabDef(env, {
      name: 'find?',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('p', E.arrow(E.ident('α'), E.bool())),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.app('Option', E.ident('α')),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.app('Option', E.ident('α')),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.app('Option.none') },
          {
            pat: P.cons('x', '_t'),
            body: E.ifBool(
              E.app(E.ident('p'), E.ident('x')),
              E.app('Option.some', E.ident('x')),
              E.ident('ih'),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'countP',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('p', E.arrow(E.ident('α'), E.bool())),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.nat(),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.nat(),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.natLit(0) },
          {
            pat: P.cons('x', '_t'),
            body: E.ifBool(
              E.app(E.ident('p'), E.ident('x')),
              E.app('Nat.succ', E.ident('ih')),
              E.ident('ih'),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'count',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('inst', E.app('BEq', E.ident('α'))),
        E.exp('a', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.nat(),
      body: E.app('List.countP', E.fn(['x'], E.app('BEq.beq', E.ident('x'), E.ident('a'))), E.ident('xs')),
    });

    elabDef(env, {
      name: 'any',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('p', E.arrow(E.ident('α'), E.bool())),
      ],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.bool(),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.boolLit(false) },
          {
            pat: P.cons('x', '_t'),
            body: E.app('Bool.or', E.app(E.ident('p'), E.ident('x')), E.ident('ih')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'all',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('p', E.arrow(E.ident('α'), E.bool())),
      ],
      ty: E.bool(),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.bool(),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.boolLit(true) },
          {
            pat: P.cons('x', '_t'),
            body: E.app('Bool.and', E.app(E.ident('p'), E.ident('x')), E.ident('ih')),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'zipWith',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.imp('γ', E.grpd(0)),
        E.exp('f', E.arrow(E.ident('α'), E.ident('β'), E.ident('γ'))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('β'))),
      ],
      ty: E.list(E.ident('γ')),
      body: compileMatch2({
        scrutinee1: E.ident('xs'),
        type1: MType.list(E.ident('α')),
        scrutinee2: E.ident('ys'),
        type2: MType.list(E.ident('β')),
        returnTy: E.list(E.ident('γ')),
        ih1Name: 'ihZip',
        clauses: [
          { pat1: P.nil(), pat2: P.wild(), body: E.app('List.nil') },
          { pat1: P.cons('_x', '_xs'), pat2: P.nil(), body: E.app('List.nil') },
          {
            pat1: P.cons('x', '_xs'),
            pat2: P.cons('y', 'ysTail'),
            body: E.app(
              'List.cons',
              E.app(E.ident('f'), E.ident('x'), E.ident('y')),
              E.app(E.ident('ihZip'), E.ident('ysTail')),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'zip',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('β'))),
      ],
      ty: E.list(E.app('Prod', E.ident('α'), E.ident('β'))),
      body: E.app(
        'List.zipWith',
        E.fn(['a', 'b'], E.pair(E.ident('a'), E.ident('b'))),
        E.ident('xs'),
        E.ident('ys'),
      ),
    });

    elabDef(env, {
      name: 'unzip',
      binders: [
        E.imp('α', E.grpd(0)),
        E.imp('β', E.grpd(0)),
        E.exp('ps', E.list(E.app('Prod', E.ident('α'), E.ident('β')))),
      ],
      ty: E.app('Prod', E.list(E.ident('α')), E.list(E.ident('β'))),
      body: compileMatch1({
        scrutinee: E.ident('ps'),
        scrutineeType: MType.list(E.app('Prod', E.ident('α'), E.ident('β'))),
        returnTy: E.app('Prod', E.list(E.ident('α')), E.list(E.ident('β'))),
        ihName: 'ih',
        clauses: [
          { pat: P.nil(), body: E.pair(E.app('List.nil'), E.app('List.nil')) },
          {
            pat: P.cons('p', '_t'),
            body: E.pair(
              E.app('List.cons', E.proj(E.ident('p'), 'fst'), E.proj(E.ident('ih'), 'fst')),
              E.app('List.cons', E.proj(E.ident('p'), 'snd'), E.proj(E.ident('ih'), 'snd')),
            ),
          },
        ],
      }),
    });

    elabDef(env, {
      name: 'rangeAux',
      binders: [E.exp('n', E.nat()), E.exp('acc', E.list(E.nat()))],
      ty: E.list(E.nat()),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('n'),
          scrutineeType: MType.nat(),
          returnTy: E.arrow(E.list(E.nat()), E.list(E.nat())),
          ihName: 'ihRange',
          clauses: [
            { pat: P.zero(), body: E.fn(['ac'], E.ident('ac')) },
            {
              pat: P.succ('k'),
              body: E.fn(['ac'], E.app(E.ident('ihRange'), E.app('List.cons', E.ident('k'), E.ident('ac')))),
            },
          ],
        }),
        E.ident('acc'),
      ),
    });

    elabDef(env, {
      name: 'range',
      binders: [E.exp('n', E.nat())],
      ty: E.list(E.nat()),
      body: E.app('List.rangeAux', E.ident('n'), E.app('List.nil')),
    });

    elabDef(env, {
      name: 'beq',
      binders: [
        E.imp('α', E.grpd(0)),
        E.inst('inst', E.app('BEq', E.ident('α'))),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.bool(),
      body: compileMatch2({
        scrutinee1: E.ident('xs'),
        type1: MType.list(E.ident('α')),
        scrutinee2: E.ident('ys'),
        type2: MType.list(E.ident('α')),
        returnTy: E.bool(),
        ih1Name: 'ihBeq',
        clauses: [
          { pat1: P.nil(), pat2: P.nil(), body: E.boolLit(true) },
          { pat1: P.nil(), pat2: P.cons('_y', '_ys'), body: E.boolLit(false) },
          { pat1: P.cons('_x', '_xs'), pat2: P.nil(), body: E.boolLit(false) },
          {
            pat1: P.cons('x', '_xs'),
            pat2: P.cons('y', 'ysTail'),
            body: E.app(
              'Bool.and',
              E.app('BEq.beq', E.ident('x'), E.ident('y')),
              E.app(E.ident('ihBeq'), E.ident('ysTail')),
            ),
          },
        ],
      }),
    });

    // ========================================================================
    // 6. Structural `Grpd(0)` Relations (`Mem`, `Sublist`, `Pairwise`)
    // ========================================================================

    elabDef(env, {
      name: 'Mem',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('a', E.ident('α')),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.grpd(0),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.grpd(0),
        ihName: 'ihMem',
        clauses: [
          { pat: P.nil(), body: E.empty() },
          {
            pat: P.cons('x', '_t'),
            body: E.sum(E.eq(E.ident('a'), E.ident('x'), E.ident('α')), E.ident('ihMem')),
          },
        ],
      }),
    });

    // `Sublist xs ys`: recurses on `ys` OUTER (`ihSub : List α -> Type`) and matches `xs` INNER!
    // Every defining equation holds judgmentally by `rfl`!
    elabDef(env, {
      name: 'Sublist',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('xs', E.list(E.ident('α'))),
        E.exp('ys', E.list(E.ident('α'))),
      ],
      ty: E.grpd(0),
      body: E.app(
        compileMatch1({
          scrutinee: E.ident('ys'),
          scrutineeType: MType.list(E.ident('α')),
          returnTy: E.arrow(E.list(E.ident('α')), E.grpd(0)),
          ihName: 'ihSub',
          clauses: [
            {
              pat: P.nil(),
              body: E.lam(
                [E.exp('zs', E.list(E.ident('α')))],
                compileMatch1({
                  scrutinee: E.ident('zs'),
                  scrutineeType: MType.list(E.ident('α')),
                  returnTy: E.grpd(0),
                  clauses: [
                    { pat: P.nil(), body: E.unit() },
                    { pat: P.cons('_h', '_t'), body: E.empty() },
                  ],
                }),
              ),
            },
            {
              pat: P.cons('y', '_ysTail'),
              body: E.lam(
                [E.exp('zs', E.list(E.ident('α')))],
                compileMatch1({
                  scrutinee: E.ident('zs'),
                  scrutineeType: MType.list(E.ident('α')),
                  returnTy: E.grpd(0),
                  clauses: [
                    { pat: P.nil(), body: E.unit() },
                    {
                      pat: P.cons('x', 'xsTail'),
                      body: E.sum(
                        E.app(E.ident('ihSub'), E.app('List.cons', E.ident('x'), E.ident('xsTail'))),
                        E.app(
                          'Prod',
                          E.eq(E.ident('x'), E.ident('y'), E.ident('α')),
                          E.app(E.ident('ihSub'), E.ident('xsTail')),
                        ),
                      ),
                    },
                  ],
                }),
              ),
            },
          ],
        }),
        E.ident('xs'),
      ),
    });

    elabDef(env, {
      name: 'Pairwise',
      binders: [
        E.imp('α', E.grpd(0)),
        E.exp('R', E.arrow(E.ident('α'), E.ident('α'), E.grpd(0))),
        E.exp('xs', E.list(E.ident('α'))),
      ],
      ty: E.grpd(0),
      body: compileMatch1({
        scrutinee: E.ident('xs'),
        scrutineeType: MType.list(E.ident('α')),
        returnTy: E.grpd(0),
        ihName: 'ihPairwise',
        clauses: [
          { pat: P.nil(), body: E.unit() },
          {
            pat: P.cons('x', 't'),
            body: E.app(
              'Prod',
              E.pi(
                [E.exp('y', E.ident('α'))],
                E.arrow(
                  E.app('List.Mem', E.ident('y'), E.ident('t')),
                  E.app(E.ident('R'), E.ident('x'), E.ident('y')),
                ),
              ),
              E.ident('ihPairwise'),
            ),
          },
        ],
      }),
    });
  });

  // ==========================================================================
  // 7. Typeclass Instances on `List`
  // ==========================================================================

  elabDef(env, {
    name: 'instInhabitedList',
    binders: [E.imp('α', E.grpd(0))],
    ty: E.app('Inhabited', E.list(E.ident('α'))),
    body: E.app('Inhabited.mk', E.app('List.nil')),
    isInstance: true,
    instanceClass: 'Inhabited',
  });

  elabDef(env, {
    name: 'instAppendList',
    binders: [E.imp('α', E.grpd(0))],
    ty: E.app('Append', E.list(E.ident('α'))),
    body: E.app('Append.mk', E.ident('List.append')),
    isInstance: true,
    instanceClass: 'Append',
  });

  elabDef(env, {
    name: 'instBEqList',
    binders: [E.imp('α', E.grpd(0)), E.inst('eqA', E.app('BEq', E.ident('α')))],
    ty: E.app('BEq', E.list(E.ident('α'))),
    body: E.app('BEq.mk', E.ident('List.beq')),
    isInstance: true,
    instanceClass: 'BEq',
  });

  const listTyCtor = E.lam([E.exp('X', E.grpd(0))], E.list(E.ident('X')));

  elabDef(env, {
    name: 'instFunctorList',
    ty: E.app('Functor', listTyCtor),
    body: E.app('Functor.mk', E.explicitRef('List.map')),
    isInstance: true,
    instanceClass: 'Functor',
  });

  elabDef(env, {
    name: 'instMonadList',
    ty: E.app('Monad', listTyCtor),
    body: E.app(
      'Monad.mk',
      E.explicitRef('List.singleton'),
      E.lam(
        [
          E.imp('α', E.grpd(0)),
          E.imp('β', E.grpd(0)),
          E.exp('ma', E.list(E.ident('α'))),
          E.exp('f', E.arrow(E.ident('α'), E.list(E.ident('β')))),
        ],
        E.app('List.flatMap', E.ident('f'), E.ident('ma')),
      ),
    ),
    isInstance: true,
    instanceClass: 'Monad',
  });

  return env;
}
