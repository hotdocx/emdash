/**
 * Scoped directed telescopes. This is a compilation layer. Every emitted
 * total, stage and natural-cell derivation is checked by the ordinary Core.
 */
import { CatTerm, Term, VarSym } from '../ast';
import { ElabCatTerm, ElabTerm } from './elab_ast';
import { VGrpdWhnf } from '../value';
import { InferredRaw } from './elaborate';
import { ElabSession, LocalVarEntry } from './unify';
interface Binder {
    readonly sym: VarSym;
    readonly dom: CatTerm;
    readonly level: number;
}
export declare function checkedDirectedTerm(session: ElabSession, locals: readonly LocalVarEntry[], raw: Term): InferredRaw;
export declare function elabSection(session: ElabSession, locals: readonly LocalVarEntry[], binder: Binder, cod: CatTerm, level: number, body: Term): InferredRaw;
export declare function elabOrdered(session: ElabSession, locals: readonly LocalVarEntry[], surface: Extract<ElabTerm, {
    tag: 'e-directed-context' | 'e-lam-gray-fun' | 'e-movement';
}>): InferredRaw;
export declare function elabEdgeOperation(session: ElabSession, locals: readonly LocalVarEntry[], op: string, cats: readonly ElabCatTerm[], args: readonly ElabTerm[]): InferredRaw;
export declare function projectModification(session: ElabSession, locals: readonly LocalVarEntry[], cell: Pick<InferredRaw, 'term'>, ty: Extract<VGrpdWhnf, {
    tag: 'v-modif-type';
}>, argument: ElabTerm): InferredRaw;
export {};
