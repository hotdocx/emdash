import { CatTerm, Term, VarSym } from '../ast';
import { BunchedContext } from '../context';
import { VCat } from '../value';
export declare const isPathSource: (base: VCat) => boolean;
export declare function checkDirectedLambda(ctx: BunchedContext, raw: Term, source: VCat, target: VCat): {
    ty: import("../value").VGrpd;
    val: import("../value").Value;
    term: Term;
};
export declare function pathComparison(base: CatTerm, level: number, D: Term, E: Term, sym: VarSym, component: Term): Term;
