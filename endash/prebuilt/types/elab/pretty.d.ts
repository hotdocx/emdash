/**
 * Human-Readable Pretty-Printer for `endash` Semantic Values, Types & Terms.
 *
 * Used by unification errors, typeclass diagnostics, and tactic goal states to
 * display Lean-like syntax (`[]`, `[1, 2]`, `x :: xs`, `A -> B`, `A × B`, `?m1`).
 */
import { CatTerm, Term } from '../ast';
import { VCat, VGrpd, VNeutral, Value } from '../value';
export declare function prettyGrpd(rawG: VGrpd, depth?: number): string;
export declare function prettyCat(cat: VCat, depth?: number): string;
export declare function prettyVal(rawV: Value, depth?: number): string;
export declare function prettyNeutral(ne: VNeutral, depth?: number): string;
export declare function prettyTerm(t: Term, depth?: number, maxDepth?: number): string;
export declare function prettyCatTerm(c: CatTerm): string;
