import { CatTerm } from '../ast';
import { VCat } from '../value';
import { ElabCatTerm, ElabTerm } from './elab_ast';
import { InferredRaw } from './elaborate';
import { ElabSession, LocalVarEntry } from './unify';
export declare function elabHomdCategory(session: ElabSession, locals: readonly LocalVarEntry[], catSurface: Extract<ElabCatTerm, {
    readonly tag: 'ec-homd';
}>): {
    readonly catTerm: CatTerm;
    readonly catVal: VCat;
};
export declare function elabDirectedOp(session: ElabSession, locals: readonly LocalVarEntry[], op: string, cats: readonly ElabCatTerm[], args: readonly ElabTerm[]): InferredRaw;
