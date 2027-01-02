/**
 * NbE Evaluator, Structural Functorial Lifting (`liftBodyToFun`), and
 * Polarized Natural/Displayed Cell Evaluator (`evalNaturalCellTransf`) for `endash`.
 */
import { CatTerm, DisplayedBodyTerm, NaturalCellTerm, SigmaPolarity, Term, VarSym } from './ast';
import { NonCartTransfMode, TransfMode } from './duality';
import { sigmaFstFunVal, prodPairFunVal } from './kernel_ops';
import { Env, SplitEvalEnv, VCat, VFun, VGrpd, VPathAtom, VPathSpine, VTransf, Value } from './value';
export declare function extendEnv(env: Env, varId: number, val: Value): Env;
/**
 * Collect all `global-ref` names referenced inside a kernel AST DAG in O(unique nodes) time.
 */
export declare function collectGlobalRefsInTerm(term: Term, out: Set<string>): void;
export declare function catMentionsVar(cat: CatTerm, varId: number): boolean;
export declare function termMentionsVar(term: Term, varId: number): boolean;
export declare function naturalCellMentionsVar(cell: NaturalCellTerm, varId: number): boolean;
export declare function displayedBodyMentionsVar(body: DisplayedBodyTerm, varId: number): boolean;
export declare function evalCat(env: Env, cat: CatTerm): VCat;
export declare function evalTerm(env: Env, term: Term): Value;
export { prodPairFunVal };
export declare function fstFunVal(fstCat: VCat, sndCat: VCat): VFun;
export declare function sndFunVal(fstCat: VCat, sndCat: VCat): VFun;
export declare function curryCartFunVal(a: VCat, b: VCat, c: VCat, fun: VFun): VFun;
export declare function uncurryCartFunVal(a: VCat, b: VCat, c: VCat, fun: VFun): VFun;
export declare function homdDiagramVal(part: 'source' | 'target' | 'root', level: number, K: VCat, E: VFun): VFun | VTransf;
export { sigmaFstFunVal };
export declare function sigmaIntroFunVal(pol: SigmaPolarity, base: VCat, fam: VFun, baseObj: Value, level?: number, isLaxFam?: boolean): VFun;
type CartesianBinder = Extract<Term, {
    tag: 'lam-fun';
}>;
export declare function cartesianBinderForQuotation(fun: VFun): {
    readonly env: SplitEvalEnv;
    readonly term: CartesianBinder;
} | undefined;
export declare function evalLamFunVal(env: Env, sym: VarSym, dom: VCat, cod: VCat, body: Term): VFun;
export declare function contextualHomBody(t: Extract<CatTerm, {
    tag: 'homd-cat';
}>): CatTerm;
export declare function contextualHomFamily(env: Env, t: Extract<Term, {
    tag: 'homd-fam';
}>): Term;
export declare function liftBodyToFun(env: Env, sym: VarSym, domCat: VCat, codCat: VCat, body: Term, x0: Value, x1: Value): VFun;
export interface EvalGrayStage {
    readonly sym: VarSym;
    readonly dom: VCat;
}
export declare function detectGrayFunModeFromTerm(env: Env, stages: readonly EvalGrayStage[], funTerm: Term, fallbackMode: NonCartTransfMode): TransfMode;
export declare function evalLamGrayFunVal(env: Env, mode: NonCartTransfMode, stages: readonly EvalGrayStage[], cod: VCat, body: Term): VFun;
export declare function evalLamTransfVal(env: Env, mode: TransfMode, sym: VarSym, dom: VCat, cod: VCat, srcFun: VFun, dstFun: VFun, cellBody: NaturalCellTerm): VTransf;
export declare function ordinaryImageAtom(dom: VGrpd, cod: VGrpd, fn: (v: Value) => Value, a: VPathAtom): readonly VPathAtom[];
export declare function ordinaryImage(dom: VGrpd, cod: VGrpd, fn: (z: Value) => Value, lhs: Value, rhs: Value, p: VPathSpine): VPathSpine;
type DiskMotive = (b: Value, p: Value) => VGrpd;
type DiskSection = (b: Value, p: VPathSpine) => Value;
export declare function diskStep(A: VGrpd, a: Value, M: DiskMotive, d: Value, b: Value, p: VPathSpine): Value;
export declare function diskAction(A: VGrpd, a: Value, M: DiskMotive, d: Value): DiskSection | undefined;
export declare function diskTransport(level: number, _A: VGrpd, _B: VGrpd, p: VPathSpine, d: Value): Value;
export declare const ordinaryPaths: {
    act: typeof ordinaryImage;
    transport: typeof diskTransport;
    eliminate: typeof diskStep;
};
