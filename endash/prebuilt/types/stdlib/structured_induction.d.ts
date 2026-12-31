/**
 * Build an ordinary elimination and its comparison with J together.
 * Import Native.Based in an ordinary module before checking the result.
 * The family syntax determines the choice of action. The kernel
 * checks the actions and the comparison as ordinary terms.
 */
import type { Term } from '../ast';
export type BasedFamily = {
    readonly tag: 'endpoint';
} | {
    readonly tag: 'constant';
    readonly carrier: Term;
} | {
    readonly tag: 'pi' | 'sigma';
    readonly argument: BasedFamily;
    readonly body: BasedFamily;
} | {
    readonly tag: 'identity';
    readonly carrier: BasedFamily;
    readonly left: BasedSection;
    readonly right: BasedSection;
} | {
    readonly tag: 'given';
    readonly family: Term;
};
export type BasedSection = {
    readonly tag: 'point';
    readonly value: Term;
} | {
    readonly tag: 'bound';
    readonly index: number;
} | {
    readonly tag: 'given';
    readonly section: Term;
};
export interface BasedElimination {
    readonly type: Term;
    readonly result: Term;
    readonly ordinary: Term;
    readonly comparison: Term;
}
/** At each binder keep its complete family. De Bruijn index zero
 * refers to the most recent argument of a Pi or Sigma. */
export declare function basedFamily(X: Term, syntax: BasedFamily): Term;
/** X and Y are small types. A universe as the entire motive is
 * constant at its own indicated level. A given family must supply
 * both a movement and its unit proof at the current context. */
export declare function basedElimination(X: Term, syntax: BasedFamily | {
    readonly tag: 'universe';
    readonly level: number;
}, datum: Term, Y: Term, path: Term): BasedElimination;
