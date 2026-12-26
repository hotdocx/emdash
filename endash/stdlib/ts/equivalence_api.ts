import { Term } from '../../prebuilt/types/ast';
import { appG, arrG, eqAp, eqG, fstG, globalRef, grpdU, lamG, piG, sndG } from '../../prebuilt/types/builders';
import { E, ElabTerm } from '../../prebuilt/types/elab/elab_ast';
import { elabDef, elabTheorem } from '../../prebuilt/types/elab/elaborate';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { composeInverseData, inverseDataG, mkInverseData, reverseInverseData } from './equiv';
import {
  equivEvidenceIsProp, equivOfInverseData, equivPath, equivTriangle, equivalenceRoundTrip,
  identityEquivG, idToEquiv, inverseDataOfEquiv, inverseTriangle, isEquivMapG, pathRoundTrip, typeEquivG,
} from './equivalence_fibres';

/** Public operations are ordinary checked declarations, including both
 * coherence laws for the selected inverse of a fibrewise equivalence. */
export function installEquivalenceOperations(env: ElabEnv): void {
  const U = grpdU(1);
  elabDef(env, {
    name: 'Equiv.id',
    ty: E.core(piG('A', U, A => typeEquivG(A, A))),
    body: E.core(lamG('A', U, identityEquivG)),
  });
  type Operation = (A: Term, B: Term, witness: Term) => Term;
  function over(input: (A: Term, B: Term) => Term, op: Operation, lambda: boolean, universe = U): ElabTerm {
    const binder = lambda ? lamG : piG;
    return E.core(binder('A', universe, A => binder('B', universe, B => binder('e', input(A, B), e => op(A, B, e)))));
  }
  function define(name: string, type: Operation, body: Operation, input = typeEquivG) {
    elabDef(env, { name: 'Equiv.' + name, ty: over(input, type, false), body: over(input, body, true) });
  }
  define('ofInverseData', typeEquivG, equivOfInverseData, inverseDataG);
  define('toInverseData', inverseDataG, inverseDataOfEquiv);
  const toData = globalRef('Equiv.toInverseData'), ofData = globalRef('Equiv.ofInverseData');
  define('symm', (A, B) => typeEquivG(B, A), (A, B, e) =>
    appG(ofData, B, A, reverseInverseData(A, B, appG(toData, A, B, e))));
  elabDef(env, {
    name: 'Equiv.comp',
    ty: E.core(piG('A', U, A => piG('B', U, B => piG('C', U, C =>
      arrG(typeEquivG(B, C), arrG(typeEquivG(A, B), typeEquivG(A, C))))))),
    body: E.core(lamG('A', U, A => lamG('B', U, B => lamG('C', U, C =>
      lamG('second', typeEquivG(B, C), d => lamG('first', typeEquivG(A, B), e => appG(ofData, A, C,
        composeInverseData(A, B, C, appG(toData, A, B, e), appG(toData, B, C, d))))))))),
  });
  elabTheorem(env, {
    name: 'Equiv.isProp',
    ty: over(arrG, (A, B, f) => {
      const evidence = isEquivMapG(A, B, f);
      return piG('p', evidence, p => piG('q', evidence, q => eqG(evidence, p, q)));
    }, false),
    proof: over(arrG, (A, B, f) => {
      const evidence = isEquivMapG(A, B, f);
      return lamG('p', evidence, p => lamG('q', evidence, q => equivEvidenceIsProp(A, B, f, p, q)));
    }, true),
  });

  const parts = (A: Term, B: Term, e: Term) => {
    const data = sndG(inverseDataOfEquiv(A, B, e));
    return { f: fstG(e), g: fstG(data), eta: fstG(sndG(data)), eps: sndG(sndG(data)) };
  };
  define('inverse', (A, B) => arrG(B, A), (A, B, e) => parts(A, B, e).g);
  define('unit', (A, B, e) => {
    const { f, g } = parts(A, B, e);
    return piG('a', A, a => eqG(A, appG(g, appG(f, a)), a));
  }, (A, B, e) => parts(A, B, e).eta);
  define('counit', (A, B, e) => {
    const { f, g } = parts(A, B, e);
    return piG('b', B, b => eqG(B, appG(f, appG(g, b)), b));
  }, (A, B, e) => parts(A, B, e).eps);

  for (const forward of [true, false]) {
    const statement: Operation = (A, B, e) => {
      const { f, g, eta, eps } = parts(A, B, e);
      const [X, Y, k, l, h, r] = forward ? [A, B, f, g, eta, eps] as const : [B, A, g, f, eps, eta] as const;
      return piG('x', X, x => {
        const y = appG(k, x), u = appG(l, y);
        return eqG(eqG(Y, appG(k, u), y), eqAp(X, Y, k, u, x, appG(h, x)), appG(r, y));
      });
    };
    const proof: Operation = (A, B, e) => lamG('x', forward ? A : B, x =>
      (forward ? equivTriangle : inverseTriangle)(A, B, e, x));
    elabTheorem(env, {
      name: forward ? 'Equiv.triangle' : 'Equiv.inverseTriangle',
      ty: over(typeEquivG, statement, false), proof: over(typeEquivG, proof, true),
    });
  }

  const small = grpdU(0);
  const paths = (A: Term, B: Term) => eqG(small, A, B);
  const decode = globalRef('Equiv.ua'), encode = globalRef('Equiv.fromPath');
  elabDef(env, {
    name: 'Equiv.fromPath',
    ty: over(paths, typeEquivG, false, small), body: over(paths, idToEquiv, true, small),
  });
  elabDef(env, {
    name: 'Equiv.ua',
    ty: over(typeEquivG, paths, false, small), body: over(typeEquivG, equivPath, true, small),
  });
  elabTheorem(env, {
    name: 'Equiv.pathRoundTrip',
    ty: over(paths, (A, B, p) => eqG(paths(A, B), appG(decode, A, B, appG(encode, A, B, p)), p), false, small),
    proof: over(paths, pathRoundTrip, true, small),
  });
  elabTheorem(env, {
    name: 'Equiv.equivalenceRoundTrip',
    ty: over(typeEquivG, (A, B, e) => eqG(typeEquivG(A, B), appG(encode, A, B, appG(decode, A, B, e)), e),
      false, small),
    proof: over(typeEquivG, equivalenceRoundTrip, true, small),
  });
  elabDef(env, {
    name: 'Equiv.univalence',
    ty: E.core(piG('A', small, A => piG('B', small, B => typeEquivG(paths(A, B), typeEquivG(A, B))))),
    body: E.core(lamG('A', small, A => lamG('B', small, B => {
      const source = paths(A, B), target = typeEquivG(A, B);
      const data = mkInverseData(source, target, appG(encode, A, B), appG(decode, A, B),
        appG(globalRef('Equiv.pathRoundTrip'), A, B), appG(globalRef('Equiv.equivalenceRoundTrip'), A, B));
      return appG(ofData, source, target, data);
    }))),
  });
}
