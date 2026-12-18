/**
 * Core Semantic Operations, Došen Spine Normalizer, Leibniz Laxity Evaluator,
 * 2-Periodic Polarized Sigma, and Type-Directed Conversion (`conv`) for `endash`.
 */
import { CommaMode, SigmaPolarity } from './ast';
import { DecDir, Duality, LaxFunMode, NonCartTransfMode, TransfMode } from './duality';
import { VBaseCellCatCore, VCat, VCatCore, VCellAtom, VCellSpine, VCommaCatCore, VDecCatCore, VFun, VGluedHead, VGrpd, VGrpdWhnf, VLaxFun, VModif, VModifCatCore, VNeutral, VOmegaEquiv, VPathAtom, VPathSpine, VSkewLaxCatCore, VStructCatCore, VStructHomSpine, VTransferPseudoCatCore, VTransf, VTransfCatCore, VWeakCellVal, VWeakNeutralHomCore, Value } from './value';
export declare function mkCat(core: VCatCore, dual?: Duality): VCat;
export declare function dualizeCat(sigma: Duality, cat: VCat): VCat;
export declare function grpdLevel(rawG: VGrpd): number;
export declare function evalObjGrpd(cat: VCat): VGrpd;
export declare function homCatVal(cat: VCat, src: Value, dst: Value): VCat;
export declare function memoThunk<T>(compute: () => T): () => T;
export declare function unwrapGluedGrpd(rawG: VGrpd): VGrpdWhnf;
export declare function unwrapGluedVal(rawV: Value): Exclude<Value, {
    tag: 'v-glued' | 'v-glued-grpd';
}>;
export declare function mkNatLit(n: bigint): Value;
export declare function mkSuccVal(pred: Value): Value;
export declare function unwrapSuccPred(rawV: Value): Value | null;
export declare function mkGluedVal(head: VGluedHead, ty: VGrpd): Value;
export declare function mkGluedDefVal(name: string, height: number, rootTy: VGrpd, rootVal: Value): Value;
export declare function extractNeutralHead(v: Value): VNeutral | undefined;
export declare function expectCatVal(rawV: Value): VCat;
export declare function expectGrpdVal(v: Value): VGrpd;
export declare function expectFunVal(rawV: Value): VFun;
export declare function expectTransfVal(rawV: Value): VTransf;
export declare function expectModifVal(rawV: Value): VModif;
export declare function expectPathSpine(rawV: Value): VPathSpine;
export declare function expectCellSpine(rawV: Value): VCellSpine;
export declare function expectStructHomSpine(rawV: Value): VStructHomSpine;
export declare function fstVal(v: Value): Value;
export declare function sndVal(v: Value): Value;
export declare function appGrpdVal(fn: Value, arg: Value, argTy?: VGrpd): Value;
/** Head-eta-expand a `VNeutral` according to its semantic `VGrpd` type. */
export declare function etaWrapNeutral(ne: VNeutral, rawTy: VGrpd): Value;
/** Allocate an object/groupoid variable `x0 : ty` (subject to `Unit` and `Sigma` eta). */
export declare function mkObjVar(level: number, name: string, ty: VGrpd): Value;
/**
 * Allocate a **generic functorial variable** `x :^f cat` for finite omega-functor
 * conversion (`NC-3` safe: collapses ONLY when `cat` is `TerminalCat`, NEVER
 * merely when `Obj(cat) = Unit`!).
 */
export declare function mkFunVar(level: number, name: string, cat: VCat): Value;
export declare function reflVal(ty: VGrpd, val: Value): VPathSpine;
export declare function eqTransVal(ty: VGrpd, x: Value, _y: Value, z: Value, second: VPathSpine, first: VPathSpine): VPathSpine;
export declare function eqSymVal(ty: VGrpd, lhs: Value, rhs: Value, path: VPathSpine): VPathSpine;
export declare function eqApAtom(dom: VGrpd, cod: VGrpd, fn: (v: Value) => Value, atom: VPathAtom): readonly VPathAtom[];
export declare function eqApVal(dom: VGrpd, cod: VGrpd, fn: (v: Value) => Value, lhs: Value, rhs: Value, path: VPathSpine): VPathSpine;
export declare function eqJVal(ty: VGrpd, base: Value, motive: (y: Value, p: Value) => VGrpd, reflCase: Value, target: Value, path: VPathSpine): Value;
export declare function uaGrpdVal(level: number, fwdDom: VGrpd, fwdCod: VGrpd, toFn: Value, fromFn: Value, retrProof: Value, sectProof: Value): VPathSpine;
export declare function coeAtomVal(level: number, atom: VPathAtom, cur: Value): Value;
export declare function coeVal(level: number, _srcTy: VGrpd, _dstTy: VGrpd, tyPath: VPathSpine, val: Value): Value;
export declare function piFunextVal(nameHint: string, dom: VGrpd, cod: (x: Value) => VGrpd, lhsFn: Value, rhsFn: Value, homotopy: Value): VPathSpine;
export declare function piHapplyVal(nameHint: string, dom: VGrpd, cod: (x: Value) => VGrpd, lhsFn: Value, rhsFn: Value, fnPath: VPathSpine, arg: Value): VPathSpine;
export declare function apdVal(ty: VGrpd, motiveLevel: number, fam: (v: Value) => VGrpd, fn: (v: Value) => Value, lhs: Value, rhs: Value, path: VPathSpine): VPathSpine;
export declare function circleLoopVal(): VPathSpine;
export declare function circlePathOverLoopType(motiveLevel: number, motive: (x: Value) => VGrpd, baseCase: Value): VGrpd;
export declare function circleIndVal(nameHint: string, motiveLevel: number, motive: (x: Value) => VGrpd, baseCase: Value, loopCase: Value, rawScrutinee: Value): Value;
export declare function circleIndLoopBetaTypeAndVal(nameHint: string, motiveLevel: number, motive: (x: Value) => VGrpd, baseCase: Value, loopCase: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
export declare function uaIdLoopVal(level: number, ty: VGrpd, homotopy: Value): VPathSpine;
export declare function uaIdLoopBetaTypeAndVal(level: number, ty: VGrpd, homotopy: Value, arg: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
export declare function mkPushoutGrpdVal(leftTy: VGrpd, rightTy: VGrpd, spanTy: VGrpd, leftMap: Value, rightMap: Value): Extract<VGrpd, {
    tag: 'v-pushout-grpd';
}>;
export declare function pushoutGlueVal(pushoutTy: Extract<VGrpd, {
    tag: 'v-pushout-grpd';
}>, point: Value): VPathSpine;
export declare function pushoutPathOverGlueType(pushoutTy: Extract<VGrpd, {
    tag: 'v-pushout-grpd';
}>, motiveLevel: number, motive: (u: Value) => VGrpd, inlCase: (a: Value) => Value, inrCase: (b: Value) => Value, point: Value): VGrpd;
export declare function pushoutIndVal(pushoutTy: Extract<VGrpd, {
    tag: 'v-pushout-grpd';
}>, motiveNameHint: string, motiveLevel: number, motive: (u: Value) => VGrpd, inlNameHint: string, inlCase: (a: Value) => Value, inrNameHint: string, inrCase: (b: Value) => Value, glueNameHint: string, glueCase: (c: Value) => Value, rawScrutinee: Value): Value;
export declare function pushoutIndGlueBetaTypeAndVal(pushoutTy: Extract<VGrpd, {
    tag: 'v-pushout-grpd';
}>, motiveNameHint: string, motiveLevel: number, motive: (u: Value) => VGrpd, inlNameHint: string, inlCase: (a: Value) => Value, inrNameHint: string, inrCase: (b: Value) => Value, glueNameHint: string, glueCase: (c: Value) => Value, point: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
export declare function trunc0IndVal(truncTy: Extract<VGrpd, {
    tag: 'v-trunc0-grpd';
}>, motiveNameHint: string, motiveLevel: number, motive: (u: Value) => VGrpd, isSetMotiveTy: VGrpd, isSetMotive: Value, inNameHint: string, inCase: (x: Value) => Value, rawScrutinee: Value): Value;
export declare function truncIndVal(truncTy: Extract<VGrpd, {
    tag: 'v-trunc-grpd';
}>, motiveNameHint: string, motiveLevel: number, motive: (u: Value) => VGrpd, isTruncMotiveTy: VGrpd, isTruncMotive: Value, inNameHint: string, inCase: (x: Value) => Value, rawScrutinee: Value): Value;
export declare function wElimVal(wTy: Extract<VGrpd, {
    tag: 'v-w-grpd';
}>, motiveNameHint: string, motiveLevel: number, motive: (w: Value) => VGrpd, aNameHint: string, fNameHint: string, ihNameHint: string, stepCase: (a: Value, f: Value, ih: Value) => Value, rawScrutinee: Value): Value;
export declare function idVal(cat: VCat, x: Value): Value;
export declare function isIdentityCellVal(cat: VCat, src: Value, dst: Value, cell: Value, lvl?: number): boolean;
export declare function compVal(cat: VCat, x: Value, y: Value, z: Value, second: Value, first: Value): Value;
/**
 * Substitution-stable Došen spine concatenation in diagrammatic order `first` (`x -> y`)
 * followed by `second` (`y -> z`), performing inward neutral functor fusion!
 */
export declare function concatCellSpines(homCore: VBaseCellCatCore, src: Value, dst: Value, first: VCellSpine, second: VCellSpine): VCellSpine;
export declare function applyFunctorToObjWithCoreFusion(fun: VFun, x: Value): Value;
export declare function neutralFunFromHead(funNe: VNeutral, dom: VCat, cod: VCat): VFun;
export declare function idFunVal(cat: VCat): VFun;
export declare function compFunVal(_a: VCat, b: VCat, _c: VCat, second: VFun, first: VFun, rawSecond?: Value, rawFirst?: Value): VFun;
export declare function constFunVal(dom: VCat, cod: VCat, val: Value): VFun;
export declare function dualFunVal(sigma: Duality, dom: VCat, cod: VCat, fun: VFun): VFun;
export declare function sigmaReindexFunVal(pol: SigmaPolarity, dom: VCat, base: VCat, sub: VFun, fam: VFun): VFun;
export declare function postcompFunVal(cat: VCat, w: Value, x: Value, y: Value, g: Value): VFun;
export declare function precompFunVal(cat: VCat, x: Value, y: Value, z: Value, f: Value): VFun;
/**
 * Simultaneous Cartesian product composition `Hom(x,y) x Hom(y,z) -> Hom(x,z)`
 * for `cat : StrictCat` ONLY (`NC-1`: never constructed for `CatLax`!).
 */
export declare function compProdFunVal(cat: VCat, x: Value, y: Value, z: Value): VFun;
export declare function evalModifCatAtObjKernelFunVal(modifCat: VCat, objA: Value): VFun;
export declare function evalFunCatAtObjKernelFunVal(mode: TransfMode, domA: VCat, codB: VCat, objA: Value): VFun;
export declare function forgetCartToLaxFunCatFunVal(targetMode: NonCartTransfMode, A: VCat, B: VCat): VFun;
export declare function prewhiskerFunCatFunVal(mode: TransfMode, B: VCat, C: VCat, D: VCat, preFun: VFun): VFun;
export declare function postwhiskerFunCatFunVal(mode: TransfMode, B: VCat, C: VCat, D: VCat, postFun: VFun): VFun;
export declare function constIntoFunCatFunVal(mode: TransfMode, B: VCat, D: VCat): VFun;
export declare function pairIntoFunCatFunVal(mode: TransfMode, B: VCat, D1: VCat, D2: VCat): VFun;
/**
 * Whole curried Gray postcomposition `[B, D]_lax -> Functor_lax([A, B]_cart, [A, D]_lax)`
 * (`B : StrictCat`, `A, D : GrayCat`). Its emergent `.laxity(F0, F1)` at `α : F0 =>_cart F1`
 * and `β : G0 =>_lax G1` recovers the directed Gray interchanger at all ω-dimensions!
 */
export declare function compGrayCartFunVal(A: VCat, B: VCat, D: VCat): VFun;
/**
 * Whole Crans–Gray biclosed enriched composition
 * `[B, D]_mode -> Functor_mode([A, B]_mode, [A, D]_mode)` (`mode ∈ {'lax', 'oplax'}`,
 * `A : GrayCat`, `B, D : StrictCat`).
 *
 * For two lax (or two oplax) ω-transformations `β : G0 =>_mode G1` and `α : F0 =>_mode F1`,
 * its emergent `.laxity(F0, F1)` at `α` recovers the Crans–Gray horizontal interchanger
 * modification `χ_{β, α}` with 3-cell cylinder `β_mode(α_mode(p))` matching `computeModifCylinderCore`
 * judgmentally on the nose!
 */
export declare function compGrayFunVal(mode: NonCartTransfMode, A: VCat, B: VCat, D: VCat): VFun;
export declare function grayCurriedCatVal(mode: NonCartTransfMode, stageDoms: readonly VCat[], finalCod: VCat): VCat;
export declare function liftPostThroughGrayStagesVal(mode: NonCartTransfMode, stageDoms: readonly VCat[], srcLeaf: VCat, dstLeaf: VCat, leafFun: VFun): VFun;
export declare function distributePairThroughGrayStagesVal(mode: NonCartTransfMode, stageDoms: readonly VCat[], D1: VCat, D2: VCat): VFun;
export declare function precomposeMultiStageGrayFunVal(mode: NonCartTransfMode, rightStageDoms: readonly VCat[], midCat: VCat, dstCat: VCat, rightCurriedFun: VFun): VFun;
/**
 * Crans–Gray biclosed factor-swap transpose (`v2.4.0`):
 * - `'to-right'`: `H : Functor(X, FunCatLax(Y, Z))       |-> H^T : Functor(Y, FunCatGrayOplax(X, Z))`
 * - `'to-left'`:  `K : Functor(Y, FunCatGrayOplax(X, Z)) |-> K^T : Functor(X, FunCatLax(Y, Z))`
 * (`X, Y, Z : StrictCat`), forming a judgmental isomorphism (`rfl` round-trips) at all omega-dimensions.
 */
export declare function flipGrayFunVal(dir: 'to-right' | 'to-left', X: VCat, Y: VCat, Z: VCat, H: VFun): VFun;
export declare function pathMapFunVal(domGrpd: VGrpd, codGrpd: VGrpd, fn: (v: Value) => Value): VFun;
export declare function coreInclAtomsVal(cat: VCat, src: Value, dst: Value, atoms: readonly VPathAtom[]): Value;
export declare function coreInclFunVal(cat: VCat): VFun;
export declare function laxityEndpoints(mode: TransfMode, dom: VCat, cod: VCat, src: VFun, dst: VFun, epsAtObj: (x: Value) => Value, x: Value, y: Value): {
    readonly lhs: VFun;
    readonly rhs: VFun;
};
export declare function mkStrictTransfVal(dom: VCat, cod: VCat, src: VFun, dst: VFun, atObj: (x: Value) => Value, neutralHead?: VNeutral, customNatEq?: (x: Value, y: Value, p: Value) => VPathSpine, hasNeutralTransf?: boolean, structCodBaseHomIsSetFn?: Value): VTransf;
export declare function idTransfVal(mode: TransfMode, dom: VCat, cod: VCat, fun: VFun): VTransf;
export declare function constTransfVal(mode: TransfMode, dom: VCat, cod: VCat, srcObj: Value, dstObj: Value, arrow: Value): VTransf;
export declare function forgetStrictTransfVal(targetMode: NonCartTransfMode, dom: VCat, cod: VCat, src: VFun, dst: VFun, strictTransf: VTransf): VTransf;
export declare function strictNatEqVal(dom: VCat, cod: VCat, src: VFun, dst: VFun, strictTransf: VTransf, x: Value, y: Value, p: Value): VPathSpine;
/**
 * Evaluate a Leibniz spine derivation `λ_ε([a_1, ..., a_n])` on `VCellSpine`
 * given `atomLaxity(u, v, atom)`.
 */
export declare function evalLeibnizSpine(mode: NonCartTransfMode, dom: VCat, cod: VCat, src: VFun, dst: VFun, epsAtObj: (x: Value) => Value, x: Value, y: Value, spine: VCellSpine, atomLaxity: (u: Value, v: Value, atom: VCellAtom) => Value): Value;
export declare function neutralTransfFromHead(transfNe: VNeutral, mode: TransfMode, dom: VCat, cod: VCat, src: VFun, dst: VFun): VTransf;
export declare function vcompTransfVal(mode: TransfMode, dom: VCat, cod: VCat, f: VFun, g: VFun, h: VFun, eta: VTransf, eps: VTransf, rawEta?: Value, rawEps?: Value): VTransf;
export declare function prewhiskerTransfVal(mode: TransfMode, a0: VCat, a: VCat, b: VCat, preFun: VFun, srcFun: VFun, dstFun: VFun, transf: VTransf): VTransf;
export declare function postwhiskerTransfVal(mode: TransfMode, a: VCat, b: VCat, c: VCat, postFun: VFun, srcFun: VFun, dstFun: VFun, transf: VTransf): VTransf;
/**
 * Kosta Došen's Off-Diagonal Functor `tapp1(eps, x, y) : Hom_A(x, y) -> Hom_B(F[x], G[y])`.
 * - For `lax` / `cart`: strict pre/right leg `p |-> eps[y] o F[p]`.
 * - For `oplax`: strict post/left leg `p |-> G[p] o eps[x]`.
 */
export declare function tapp1FunVal(mode: TransfMode, dom: VCat, cod: VCat, src: VFun, dst: VFun, transf: VTransf, x: Value, y: Value): VFun;
export declare function dualTransfVal(sigma: Duality, mode: TransfMode, dom: VCat, cod: VCat, src: VFun, dst: VFun, transf: VTransf): VTransf;
export declare function mkStrictModifVal(core: VModifCatCore, atObj: (x: Value) => Value, neutralHead?: VNeutral): VModif;
export declare function mkPointwiseStrictModifFunVal(inCat: VCat, outModifCat: VCat, fibFunAt: (u: Value) => VFun): VFun;
export declare function neutralModifFromHead(modifNe: VNeutral, core: VModifCatCore): VModif;
export declare function idModifVal(parentCore: VTransfCatCore | VModifCatCore, target: VTransf | VModif): VModif;
export declare function vcompModifVal(parentCore: VTransfCatCore | VModifCatCore, lhs: VTransf | VModif, mid: VTransf | VModif, rhs: VTransf | VModif, second: VModif, first: VModif): VModif;
export declare function dualModifVal(sigma: Duality, outCore: VModifCatCore, m: VModif): VModif;
/**
 * Isomorphism `Transf(lax, K, CatCart(u), Const(1), Const(C)) <-> Functor(K, C)`
 * at all omega-dimensions (using the Leibniz derivation law!).
 */
export declare function constSecToFunVal(dom: VCat, cod: VCat, sec: VTransf): VFun;
export declare function funToConstSecVal(level: number, dom: VCat, cod: VCat, fun: VFun): VTransf;
export declare function familyDualFunVal(sigma: Duality, level: number, base: VCat, fam: VFun): VFun;
export declare function opCatCartFunVal(level: number): VFun;
export declare function totalOpCatFunVal(level: number, cartOnly: boolean): VFun;
/**
 * Covariant represented Hom family `Rep(C, x) = Hom_C(x, -) : Functor(C, CatCart(level))`
 * (`C : StrictCat` required by Godement interchange!).
 */
export declare function homRepFunVal(level: number, cat: VCat, srcObj: Value): VFun;
export declare function homContraRepFunVal(level: number, cat: VCat, dstObj: Value): VFun;
/**
 * 2-Periodic `Sigma_map(pol, K, E, D, FF) : Functor(Sigma(pol, K, E), Sigma(pol, K, D))`
 * ping-ponging `(+, lax) <-> (-, oplax)` to all omega-dimensions with zero `TotalOp` wrappers!
 */
export declare function sigmaMapFunVal(pol: SigmaPolarity, level: number, base: VCat, srcFam: VFun, dstFam: VFun, funcd: VTransf, isLaxFam?: boolean): VFun;
export declare function buildCommaHomCatVal(core: VCommaCatCore, src: Value, dst: Value): VCat;
export declare function commaFstFunVal(core: VCommaCatCore): VFun;
export declare function commaSndFunVal(core: VCommaCatCore): VFun;
export declare function commaArrowTransfMode(mode: CommaMode): TransfMode;
export declare function commaArrowFunVal(core: VCommaCatCore): VFun;
export declare function commaLiftFunVal(core: VCommaCatCore, srcCat: VCat, fstFun: VFun, sndFun: VFun, squareTransf: VTransf): VFun;
export declare function mkStructCatCoreVal(base: VCat, dObj: Value, dHom: Value, dHomIsProp: Value, dId: Value, dComp: Value): VStructCatCore;
export declare function evalStructDHomGrpd(core: VStructCatCore, src: Value, dst: Value, baseArrow: Value): VGrpd;
export declare function structHomBaseVal(core: VStructCatCore, src: Value, dst: Value, spine: VStructHomSpine): Value;
export declare function structForgetFunVal(core: VStructCatCore): VFun;
export declare function structHomMkVal(core: VStructCatCore, src: Value, dst: Value, baseArrow: Value, lawProof: Value): VStructHomSpine;
export declare function structHomLawVal(core: VStructCatCore, src: Value, dst: Value, spine: VStructHomSpine): Value;
export declare function structHomExtVal(core: VStructCatCore, src: Value, dst: Value, lhs: Value, rhs: Value, baseEq: VPathSpine): VPathSpine;
export declare function structMapFunVal(domCore: VStructCatCore, codCat: VCat, mapObj: Value, mapStep: Value, mapId: Value, mapComp: Value, structCod?: boolean): VFun;
export declare function canonicalizeStructDomMorphVal(dom: VCat, x: Value, y: Value, p: Value): Value;
export declare function mkIsSetGrpdTy(A: VGrpd): VGrpd;
export declare function buildStructCodBaseHomIsSetTy(codCore: VStructCatCore): VGrpd;
export declare function structTransfVal(canonStructDom: boolean, dom: VCat, codCore: VStructCatCore, srcFun: VFun, dstFun: VFun, atObjFn: Value, natEqFn: Value, codBaseHomIsSetFn: Value): VTransf;
/**
 * Contextual Directed HIT Eliminator `walking_ind_funcd(R, D, u, sigma) : Functord(R, D)`
 * with judgmental base beta `u`, judgmental loop beta `sigma`, and Leibniz spine evaluation!
 */
export declare function walkingIndFuncdVal(level: number, srcFam: VFun, dstFam: VFun, baseFun: VFun, loopCoherence: VTransf): VTransf;
/**
 * Strict functor recursor `walking_arrow_rec(cod, zeroObj, oneObj, segCell) : Functor(WalkingArrow, cod)`
 * into ANY category `cod` (`StrictCat` or `GrayCat`), with judgmental object and generator beta!
 */
export declare function walkingArrowRecVal(cod: VCat, zeroObj: Value, oneObj: Value, segCell: Value): VFun;
/**
 * Transformation eliminator `walking_arrow_ind_transf(mode, cod, srcFun, dstFun, zeroCell, oneCell, segCell)`
 * inhabiting `Transf(mode, WalkingArrow, cod, srcFun, dstFun)` for ANY `cod` (`StrictCat` or `GrayCat`)!
 */
export declare function walkingArrowIndTransfVal(mode: NonCartTransfMode, cod: VCat, srcFun: VFun, dstFun: VFun, zeroCell: Value, oneCell: Value, segCell: Value): VTransf;
export declare function groupoidifyUnitFunVal(cat: VCat): VFun;
export declare function groupoidifyRecVal(cat: VCat, targetGrpd: VGrpd, fun: VFun, rawScrutinee: Value): Value;
export declare function joinInlFunVal(left: VCat, right: VCat): VFun;
export declare function joinInrFunVal(left: VCat, right: VCat): VFun;
export declare function homBifunVal(cat: VCat, level: number): VFun;
export declare function joinTerminalProfVal(left: VCat, right: VCat, codLevel: number): VFun;
export declare function joinHomProfVal(left: VCat, right: VCat, cod: VCat, leftFun: VFun, rightFun: VFun): VFun;
export declare function joinCrossTransfType(left: VCat, right: VCat, cod: VCat, leftFun: VFun, rightFun: VFun): Extract<VGrpd, {
    tag: 'v-transf-type';
}>;
export declare function joinElimFunVal(left: VCat, right: VCat, cod: VCat, leftFun: VFun, rightFun: VFun, crossTransf: VTransf): VFun;
export declare function joinObserveCrossVal(left: VCat, right: VCat, cod: VCat, fun: VFun): VTransf;
export declare function joinCone1CatSignature(left: VCat, right: VCat, cod: VCat, leftFun: VFun, rightFun: VFun): {
    readonly crossCellTy: VGrpd;
    readonly mkLeftNatTy: (crossCellVal: Value) => VGrpd;
    readonly mkRightNatTy: (crossCellVal: Value) => VGrpd;
};
export declare function joinCone1CatTransfVal(left: VCat, right: VCat, cod: VCat, isOneCatTy: VGrpd, codIsOneCat: Value, leftFun: VFun, rightFun: VFun, crossCellTy: VGrpd, crossCell: Value, leftNatTy: VGrpd, leftNat: Value, rightNatTy: VGrpd, rightNat: Value): VTransf;
export declare function tryConvGluedHeads(h1: VGluedHead, h2: VGluedHead, lvl: number): boolean;
export declare function convGrpd(rawG1: VGrpd, rawG2: VGrpd, lvl: number): boolean;
export declare function convCat(c1: VCat, c2: VCat, lvl: number): boolean;
export declare function convFun(dom: VCat, cod: VCat, f1: VFun, f2: VFun, lvl: number): boolean;
export declare function convModif(core: VModifCatCore, m1: VModif, m2: VModif, lvl: number): boolean;
export declare function convTransf(mode: TransfMode, dom: VCat, cod: VCat, src: VFun, dst: VFun, e1: VTransf, e2: VTransf, lvl: number): boolean;
export declare function convVal(rawTy: VGrpd, v1: Value, v2: Value, lvl: number): boolean;
export declare function convNeutral(n1: VNeutral, n2: VNeutral, lvl: number): boolean;
export declare function expectWeakCellVal(rawV: Value): VWeakCellVal;
export declare function expectOmegaEquivVal(rawV: Value): VOmegaEquiv;
export declare function expectLaxFunVal(rawV: Value): VLaxFun;
/**
 * First-class whole & relative Dependent-Hom family (`v2.7.0`):
 * - `pol === '+'`: `p : x ->_base y  |->  Hom_{dstFam[y]}(dstFam[p](srcFib), dispMap[y](dstFib))`
 *   where `srcFib : Obj(dstFam[x])`, `dstFib : Obj(srcFam[y])`, `dispMap : srcFam => dstFam`.
 * - `pol === '-'`: `p : x ->_base y  |->  Hom_{dstFam[x]}(dispMap[x](srcFib), dstFam[p^op](dstFib))`
 *   where `srcFib : Obj(srcFam[x])`, `dstFib : Obj(dstFam[y])`, `dispMap : srcFam => dstFam`.
 */
export declare function homdFamVal(pol: SigmaPolarity, laxFam: boolean, uLevel: number, base: VCat, _srcFam: VFun, dstFam: VFun, dispMap: VTransf, x: Value, srcFib: Value, y: Value, dstFib: Value): VFun;
export declare function homdCatVal(pol: SigmaPolarity, laxFam: boolean, uLevel: number, base: VCat, srcFam: VFun, dstFam: VFun, dispMap: VTransf, x: Value, srcFib: Value, y: Value, dstFib: Value, baseArrow: Value): VCat;
export declare function fdapp1IntCellVal(dispMap: VTransf, x: Value, uFib: Value, y: Value, baseArrow: Value): Value;
export declare function jTransSymVal(ty: VGrpd, x: Value, y: Value, z: Value, q: VPathSpine, p: VPathSpine): VPathSpine;
export declare function jSymVal(ty: VGrpd, x: Value, y: Value, p: VPathSpine): VPathSpine;
export declare function mkSkewLaxCatCoreVal(objTy: VGrpd, homFam: Value, hom2IsSet: Value, id1: Value, comp1: Value, assoc2: Value, lunitor2: Value, runitor2: Value, lawsProof: Value): VSkewLaxCatCore;
export declare function mkTransferPseudoCatCoreVal(target: VCat, objTy: VGrpd, objMap: Value, homFam: Value, embedFun: Value, embedEquiv: Value, rawId: Value, rawComp: Value, compIso: Value, unitIso: Value): VTransferPseudoCatCore;
export declare function evalSkewHomCatVal(core: VSkewLaxCatCore, x: Value, y: Value): VCat;
export declare function evalSkewCompFunVal(core: VSkewLaxCatCore, x: Value, y: Value, z: Value): VFun;
export declare function evalTransferHomCatVal(core: VTransferPseudoCatCore, x: Value, y: Value): VCat;
export declare function evalTransferF0Val(core: VTransferPseudoCatCore, x: Value): Value;
export declare function evalTransferEmbedFunVal(core: VTransferPseudoCatCore, x: Value, y: Value): VFun;
export declare function pathHomFunVal(dom: VCat, cod: VCat, map0Fn: Value, map1Fn: Value): VFun;
export declare function buildCartTransfNatIdTy(domVal: VCat, codVal: VCat, srcFun: VFun, dstFun: VFun, evalAt: (x: Value) => Value, evalNatEq: (x: Value, y: Value, p: Value) => VPathSpine): VGrpd;
export declare function buildCartTransfNatCompTy(domVal: VCat, codVal: VCat, srcFun: VFun, dstFun: VFun, evalAt: (x: Value) => Value, evalNatEq: (x: Value, y: Value, p: Value) => VPathSpine): VGrpd;
export declare function cartTransfMkVal(dom: VCat, cod: VCat, srcFun: VFun, dstFun: VFun, atObjFn: Value, natEqFn: Value, natIdFn: Value, natCompFn: Value): VTransf;
export declare function hom2EqGrpdVal(M: VCat, s: Value, t: Value, lhs: Value, rhs: Value): VGrpd;
export declare function buildTransferEmbedEquivTy(targetVal: VCat, objG: VGrpd, evalF0: (x: Value) => Value, evalHom: (x: Value, y: Value) => VCat, evalPhi: (x: Value, y: Value) => VFun): VGrpd;
export declare function buildTransferRawCompTy(objG: VGrpd, evalHom: (x: Value, y: Value) => VCat): VGrpd;
export declare function buildTransferIsoInTargetGrpd(M: VCat, s: Value, t: Value): VGrpd;
export declare function evalTransferRawCompPartsVal(rawCompVal: Value, objTy: VGrpd, evalHom: (x: Value, y: Value) => VCat, x: Value, y: Value, z: Value): {
    readonly compObj: (g: Value, f: Value) => Value;
    readonly postFun: (g: Value) => VFun;
    readonly preFun: (f: Value) => VFun;
};
export declare function buildTransferCompIsoTy(targetVal: VCat, objG: VGrpd, evalF0: (x: Value) => Value, evalHom: (x: Value, y: Value) => VCat, evalPhi: (x: Value, y: Value) => VFun, rawCompVal: Value): VGrpd;
export declare function buildTransferUnitIsoTy(targetVal: VCat, objG: VGrpd, evalF0: (x: Value) => Value, evalPhi: (x: Value, y: Value) => VFun, evalRawId: (x: Value) => Value): VGrpd;
export declare function buildDecHomCatVal(core: VDecCatCore, src: Value, dst: Value): VCat;
export declare function idDecVal(core: VDecCatCore, obj: Value): Value;
export declare function compDecVal(core: VDecCatCore, u0: Value, u1: Value, u2: Value, second: Value, first: Value): Value;
export declare function cassocVal(cat: VCat, w: Value, x: Value, y: Value, z: Value, a: Value, b: Value, c: Value): Value;
export declare function clunitorVal(cat: VCat, x: Value, y: Value, c: Value): Value;
export declare function crunitorVal(cat: VCat, x: Value, y: Value, a: Value): Value;
export declare function cwhiskerVal(side: 'post' | 'pre', cat: VCat, x: Value, y: Value, z: Value, arrow: Value, h0: Value, h1: Value, cell2: Value, higherTrail?: readonly Value[]): Value;
export declare function neutralOmegaEquivFromHead(equivNe: VNeutral, cat: VCat, src: Value, dst: Value, cell: Value): VOmegaEquiv;
export declare function pathToOmegaEquivVal(grpd: VGrpd, lhs: Value, rhs: Value, path: VPathSpine, weakTarget: boolean): VOmegaEquiv;
export declare function idOmegaEquivVal(cat: VCat, obj: Value): VOmegaEquiv;
export declare function symOmegaEquivVal(eq: VOmegaEquiv): VOmegaEquiv;
export declare function compOmegaEquivVal(cat: VCat, x: Value, y: Value, z: Value, second: Value, first: Value, eqSecond: VOmegaEquiv, eqFirst: VOmegaEquiv): VOmegaEquiv;
export declare function mkOmegaEquivVal(cat: VCat, src: Value, dst: Value, fwd: Value, inv: Value, unitCell: Value, counitCell: Value, hom2IsSet: Value, unitIsoInv: Value, counitIsoInv: Value, lawsProof: Value): VOmegaEquiv;
export declare function omegaEquivProjVal(field: 'inv' | 'unit-cell' | 'counit-cell' | 'unit-equiv' | 'counit-equiv' | 'sym', eq: VOmegaEquiv): Value;
export declare function catCoheratorEquivVal(cohKind: 'assoc' | 'lunitor' | 'runitor', cat: VCat, args: readonly Value[]): VOmegaEquiv;
export declare function laxFunUnitorEndpoints(fmode: LaxFunMode, cod: VCat, fx: Value, fIdX: Value): {
    readonly src: Value;
    readonly dst: Value;
};
export declare function laxFunCompositorEndpoints(fmode: LaxFunMode, cod: VCat, fx: Value, fy: Value, fz: Value, fg: Value, ff: Value, fgf: Value): {
    readonly src: Value;
    readonly dst: Value;
};
export declare function neutralLaxFunFromHead(funNe: VNeutral, fmode: LaxFunMode, dom: VCat, cod: VCat): VLaxFun;
export declare function promoteLaxFunVal(fmode: LaxFunMode, srcMode: 'strict-vfun' | LaxFunMode, dom: VCat, cod: VCat, funVal: Value): VLaxFun;
export declare function idLaxFunVal(fmode: LaxFunMode, cat: VCat): VLaxFun;
export declare function compLaxFunVal(fmode: LaxFunMode, a: VCat, b: VCat, c: VCat, G: VLaxFun, F: VLaxFun): VLaxFun;
export declare function lfappVal(stage: 'obj' | 'hom1' | 'hom2' | 'unitor' | 'compositor' | 'unitor-equiv' | 'compositor-equiv', fun: VLaxFun, args: readonly Value[]): Value;
export declare function diagGrayLaxFunVal(dom: VCat, cod: VCat, H: VFun): VLaxFun;
export declare function cayleyLaxFunVal(level: number, cat: VCat, w: Value): VLaxFun;
export declare function mkLaxFunVal(fmode: LaxFunMode, dom: VCat, cod: VCat, map0: Value, map1Fun: Value, unitor: Value, compositor: Value, codHom2IsSet: Value, lawsProof: Value, unitorInv: Value, compositorInv: Value): VLaxFun;
export declare function decFstLaxFunVal(dir: DecDir, ambient: VCat, anchor: Value): VLaxFun;
export declare function decLiftLaxFunVal(dir: DecDir, fmode: LaxFunMode, dom: VCat, cod: VCat, F: VLaxFun, anchor: Value): VLaxFun;
export declare function weakPathFunVal(wpKind: 'map' | 'to-strict' | 'from-strict' | 'core-incl' | 'transfer-embed', domGrpd: VGrpd, codGrpd: VGrpd, fnVal: Value, targetCat: VCat): VLaxFun;
export declare function convWeakNeutralHomCore(c1: VWeakNeutralHomCore, c2: VWeakNeutralHomCore, lvl: number): boolean;
export declare function convWeakCellVal(homCore: VWeakNeutralHomCore, w1: VWeakCellVal, w2: VWeakCellVal, lvl: number): boolean;
export declare function convOmegaEquiv(e1: VOmegaEquiv, e2: VOmegaEquiv, lvl: number): boolean;
export declare function convLaxFun(f1: VLaxFun, f2: VLaxFun, lvl: number): boolean;
export declare function convLfappArgs(stage: 'obj' | 'hom1' | 'hom2' | 'unitor' | 'compositor' | 'unitor-equiv' | 'compositor-equiv', dom: VCat, a1: readonly Value[], a2: readonly Value[], lvl: number): boolean;
export declare function convSkewLaxCatCore(c1: VSkewLaxCatCore, c2: VSkewLaxCatCore, lvl: number): boolean;
export declare function convTransferPseudoCatCore(c1: VTransferPseudoCatCore, c2: VTransferPseudoCatCore, lvl: number): boolean;
