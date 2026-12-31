import { Term } from '../../prebuilt/types/ast';
import {
  appG, arrG, boolG, circleBase, circleG, circleInd, circleLoop, coeG, eqAp, eqG,
  grpdU, lamG, piG, piHapply, pushoutG, pushoutGlue, pushoutInd, pushoutInl, pushoutInr, tt, unitG,
  trunc0G, trunc0In, trunc0Ind,
} from '../../prebuilt/types/builders';
import { E } from '../../prebuilt/types/elab/elab_ast';
import { elabDef } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { isSetGrpdG } from './equiv';

// Explicit dependent eliminators for the ordinary library.
// All declarations use the existing Core formation and checking rules.
export function installPathInduction(env: ElabEnv): void {
  const U = grpdU();
  function add(name: string, term: Term) {
    elabDef(env, { name, body: E.core(term) });
  }
  function along(X: Term, F: Term, x: Term, y: Term, p: Term, u: Term, v: Term) {
    return eqG(appG(F, y), coeG(0, appG(F, x), appG(F, y), eqAp(X, U, F, x, y, p), u), v);
  }
  add('Point.atPath', lamG('X', U, X => lamG('Y', U, Y =>
    lamG('f', arrG(X, Y), f => lamG('g', arrG(X, Y), g =>
      lamG('h', eqG(arrG(X, Y), f, g), h => lamG('x', X, x =>
        piHapply('x', X, () => Y, f, g, h, x))))))));
  const b = circleBase;
  add('Circle.eliminate', lamG('M', arrG(circleG, U), M => lamG('a', appG(M, b), a =>
    lamG('w', along(circleG, M, b, b, circleLoop, a, a), w => lamG('t', circleG, t =>
      circleInd(0, 'x', x => appG(M, x), a, w, t))))));

  const K = lamG('x', boolG, () => tt);
  const span = [unitG, unitG, boolG, K, K] as const;
  const S = pushoutG(...span);
  const N = pushoutInl(...span, tt), P = pushoutInr(...span, tt);
  add('Suspension.eliminate', lamG('M', arrG(S, U), M =>
    lamG('l', piG('x', unitG, x => appG(M, pushoutInl(...span, x))), l =>
      lamG('r', piG('y', unitG, y => appG(M, pushoutInr(...span, y))), r =>
        lamG('m', piG('b', boolG, t => along(S, M, N, P, pushoutGlue(...span, t), appG(l, tt), appG(r, tt))), m =>
          lamG('t', S, t => pushoutInd(0, ...span, 'z', z => appG(M, z),
            'x', x => appG(l, x), 'y', y => appG(r, y), 'v', v => appG(m, v), t)))))));

  add('Trunc0.eliminate', lamG('X', U, X => lamG('M', arrG(trunc0G(X), U), M =>
    lamG('set', piG('u', trunc0G(X), u => isSetGrpdG(appG(M, u))), set =>
      lamG('d', piG('x', X, x => appG(M, trunc0In(X, x))), d =>
        lamG('t', trunc0G(X), t => trunc0Ind(0, X, 'u', u => appG(M, u),
          set, 'x', x => appG(d, x), t)))))));
}
