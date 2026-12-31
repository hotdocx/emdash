/**
 * Build an ordinary elimination and its comparison with J together.
 * Import Native.Based in an ordinary module before checking the result.
 * The family syntax determines the choice of action. The kernel
 * checks the actions and the comparison as ordinary terms.
 */
import type { Term } from '../../prebuilt/types/ast';
import { appG, eqG, eqJ, fstG, globalRef, grpdU, pairG, refl } from '../../prebuilt/types/builders';

export type BasedFamily =
  | { readonly tag: 'endpoint' }
  | { readonly tag: 'constant'; readonly carrier: Term }
  | { readonly tag: 'pi' | 'sigma'; readonly argument: BasedFamily; readonly body: BasedFamily }
  | { readonly tag: 'identity'; readonly carrier: BasedFamily; readonly left: BasedSection; readonly right: BasedSection }
  | { readonly tag: 'given'; readonly family: Term };

export type BasedSection =
  | { readonly tag: 'point'; readonly value: Term }
  | { readonly tag: 'bound'; readonly index: number }
  | { readonly tag: 'given'; readonly section: Term };

export interface BasedElimination {
  readonly type: Term;
  readonly result: Term;
  readonly ordinary: Term;
  readonly comparison: Term;
}

const call = (name: string, ...args: Term[]) => appG(globalRef(name), ...args);
type Stage = { readonly base: Term; readonly family: Term };

function project(context: readonly Stage[], start: number, family: Term, section: Term) {
  for (const stage of context.slice(start)) {
    section = call('Induce.project', stage.base, stage.family, family, section);
    family = call('Structured.weaken', stage.base, stage.family, family);
  }
  return section;
}

/** At each binder keep its complete family. De Bruijn index zero
 * refers to the most recent argument of a Pi or Sigma. */
export function basedFamily(X: Term, syntax: BasedFamily): Term {
  const root = call('Induce.disk', X);
  const endpoint = call('Induce.endpoint', X);

  function section(code: BasedSection, context: readonly Stage[]): Term {
    if (code.tag === 'given') return code.section;
    if (code.tag === 'point') {
      return project(context, 0, endpoint, call('Induce.image', X, code.value));
    }
    const i = context.length - code.index - 1;
    const selected = context[i];
    if (!Number.isSafeInteger(code.index) || !selected) throw new RangeError('Unbound motive argument');
    const { base, family } = selected;
    return project(context, i + 1, call('Structured.weaken', base, family, family),
      call('Structured.variable', base, family));
  }

  function visit(expr: BasedFamily, K: Term, context: readonly Stage[]): Term {
    switch (expr.tag) {
      case 'constant': return call('Structured.fixed', K, expr.carrier);
      case 'endpoint':
        return context.reduce((A, stage) => call('Structured.weaken', stage.base, stage.family, A), endpoint);
      case 'given': return expr.family;
      case 'pi':
      case 'sigma': {
        const A = visit(expr.argument, K, context);
        const extension = call('Structured.add', K, A);
        const result = visit(expr.body, extension, [...context, { base: K, family: A }]);
        return call('Structured.' + expr.tag, K, A, result);
      }
      case 'identity':
        return call('Structured.identity', K, visit(expr.carrier, K, context),
          section(expr.left, context), section(expr.right, context));
    }
  }
  return visit(syntax, root, []);
}

/** X and Y are small types. A universe as the entire motive is
 * constant at its own indicated level. A given family must supply
 * both a movement and its unit proof at the current context. */
export function basedElimination(X: Term, syntax: BasedFamily | { readonly tag: 'universe'; readonly level: number },
  datum: Term, Y: Term, path: Term): BasedElimination {
  const U = grpdU();
  if (syntax.tag === 'universe') {
    const T = grpdU(syntax.level);
    const plain = (Z: Term, q: Term) => eqJ(U, X, ['V', 'p'], () => T, datum, Z, q);
    return { type: T, result: datum, ordinary: plain(Y, path),
      comparison: eqJ(U, X, ['T', 'p'], (Z, q) => eqG(T, datum, plain(Z, q)), refl(T, datum), Y, path) };
  }

  const F = basedFamily(X, syntax);
  const at = (Z: Term, q: Term) => appG(fstG(F), pairG('T', U, T => eqG(U, X, T), Z, q));
  return {
    type: at(Y, path),
    result: call('Induce.run', X, F, datum, Y, path),
    ordinary: eqJ(U, X, ['Z', 'p'], at, datum, Y, path),
    comparison: call('Induce.comparison', X, F, datum, Y, path),
  };
}
