import { Term } from '../ast';
export declare function alphaCanonicalizeClosedTerm(rootTerm: Term, scrubAllNames: boolean): Term;
export declare function separateCutBinders<T>(root: T, map: ReadonlyMap<number, Term>): T;
