/**
 * Semantic Value Domain for `endash` Normalization by Evaluation (NbE).
 *
 * All types in `endash` are represented as `VGrpd` values; categories carry an
 * inner canonical `VCatCore` paired with an exact `Duality` bitstream `{ diff, tail }`;
 * paths and directed cells use flat diagrammatic spines `x_0 --a_1--> ... --a_k--> x_k`.
 */
import { CommaMode, CoreSignature, DirectedHead, SigmaPolarity, TelescopeHead } from './ast';
import { CatProfile, Duality, NonCartTransfMode, TransfMode } from './duality';
export type VGluedStep = {
    readonly kind: 'app';
    readonly arg: Value;
    readonly argTy: VGrpd;
} | {
    readonly kind: 'fst';
} | {
    readonly kind: 'snd';
};
export interface VGluedHead {
    readonly name: string;
    readonly height: number;
    readonly rootVal: Value;
    readonly rootTy: VGrpd;
    readonly steps: readonly VGluedStep[];
    readonly unfolded: () => Value;
}
export type VGrpdCore = {
    readonly tag: 'v-grpd-u';
    readonly level: number;
} | {
    readonly tag: 'v-strict-cat-u';
    readonly level: number;
} | {
    readonly tag: 'v-gray-cat-u';
    readonly level: number;
} | {
    readonly tag: 'v-path-interchange-u';
    readonly level: number;
} | {
    readonly tag: 'v-empty';
} | {
    readonly tag: 'v-unit';
    readonly discrete?: boolean;
} | {
    readonly tag: 'v-bool';
} | {
    readonly tag: 'v-nat';
} | {
    readonly tag: 'v-circle-grpd';
} | {
    readonly tag: 'v-groupoidify-grpd';
    readonly cat: VCat;
} | {
    readonly tag: 'v-pushout-grpd';
    readonly level: number;
    readonly leftTy: VGrpd;
    readonly rightTy: VGrpd;
    readonly spanTy: VGrpd;
    readonly leftMap: Value;
    readonly rightMap: Value;
} | {
    readonly tag: 'v-trunc0-grpd';
    readonly level: number;
    readonly inner: VGrpd;
} | {
    readonly tag: 'v-trunc-grpd';
    readonly level: number;
    readonly deg: Value;
    readonly inner: VGrpd;
} | {
    readonly tag: 'v-w-grpd';
    readonly level: number;
    readonly nameHint: string;
    readonly nodeTy: VGrpd;
    readonly branchTy: (a: Value) => VGrpd;
} | {
    /** Fibre `(a_J P)[obj] : Grpd 0` of the Yoneda-reindexed `Sheafify` presheaf HIT. */
    readonly tag: 'v-sheafify-sec';
    readonly site: VCat;
    readonly covTy: VGrpd;
    readonly covVal: Value;
    readonly pshFun: VFun;
    readonly obj: Value;
} | {
    readonly tag: 'v-sum-grpd';
    readonly left: VGrpd;
    readonly right: VGrpd;
} | {
    readonly tag: 'v-list-grpd';
    readonly elem: VGrpd;
} | {
    readonly tag: 'v-pi-grpd';
    readonly nameHint: string;
    readonly dom: VGrpd;
    readonly cod: (arg: Value) => VGrpd;
} | {
    readonly tag: 'v-sigma-grpd';
    readonly nameHint: string;
    readonly fst: VGrpd;
    readonly snd: (fstVal: Value) => VGrpd;
} | {
    readonly tag: 'v-eq-grpd';
    readonly ty: VGrpd;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'v-functor-type';
    readonly dom: VCat;
    readonly cod: VCat;
} | {
    readonly tag: 'v-transf-type';
    readonly mode: TransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly src: VFun;
    readonly dst: VFun;
} | {
    /** Higher k-transfor / k-modification type (`dim >= 2`) inside `FunctorCat(mode, dom, cod)`. */
    readonly tag: 'v-modif-type';
    readonly dim: number;
    readonly mode: TransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly srcFun: VFun;
    readonly dstFun: VFun;
    readonly parent: VTransfCatCore | VModifCatCore;
    readonly fibCat: (x: Value) => VCat;
    readonly lhs: VTransf | VModif;
    readonly rhs: VTransf | VModif;
} | {
    readonly tag: 'v-walking-end-obj';
} | {
    readonly tag: 'v-walking-arrow-obj';
} | {
    /** Objects of an atomic/neutral category `C`. */
    readonly tag: 'v-neutral-obj-type';
    readonly level: number;
    readonly profile: CatProfile;
    readonly catNe: VNeutral;
} | {
    /**
     * Cell carrier `Obj(Hom_C(src, dst))` for base/neutral/WalkingEnd categories
     * whose morphisms are normalized Došen spines (`VCellSpine`).
     */
    readonly tag: 'v-cell-type';
    readonly homCore: VBaseCellCatCore;
    /** A shorter presentation for quotation only. Checking it reconstructs the entire fibre. */
    readonly totalFibre?: {
        readonly cat: VCat;
        readonly trail: readonly (readonly [VGrpd, Value])[];
    };
} | {
    /**
     * Cell carrier `Obj(Hom_{StructCat}(src, dst))` inhabited by substitution-stable
     * flat structure-homomorphism spines (`VStructHomSpine`).
     */
    readonly tag: 'v-struct-hom-type';
    readonly structCore: VStructCatCore;
    readonly src: Value;
    readonly dst: Value;
} | {
    readonly tag: 'v-boundary';
    readonly schema: VGrpd;
    readonly left: Value;
    readonly right: Value;
} | {
    readonly tag: 'v-m-type';
    readonly level: number;
    readonly base: VGrpd;
    readonly shapes: Value;
    readonly positions: Value;
    readonly next: Value;
    readonly index: Value;
} | {
    readonly tag: 'v-neutral-grpd';
    readonly level: number;
    readonly ne: VNeutral;
};
export type VGrpdWhnf = VGrpdCore & {
    readonly glued?: VGluedHead;
};
export type VGrpd = VGrpdWhnf | {
    readonly tag: 'v-glued-grpd';
    readonly glued: VGluedHead;
    readonly force: () => VGrpd;
};
export interface VCat {
    readonly core: VCatCore;
    /** The original Hom before structural computation. Readback needs the
     * two actual endpoints. Unit exchange separately requires a strict
     * ambient. This presentation does not enter category equality. */
    readonly homPresentation?: {
        readonly ambient: VCat;
        readonly src: Value;
        readonly dst: Value;
        readonly shifted?: Duality;
    };
    readonly dual: Duality;
    readonly level: number;
    readonly isStrict: boolean;
    readonly catProfile: CatProfile;
}
export type VBaseCellCatCore = {
    readonly tag: 'c-walking-hom';
    readonly dim: number;
    readonly parent?: VBaseCellCatCore;
    readonly src: Value;
    readonly dst: Value;
} | {
    readonly tag: 'c-walking-arrow-hom';
    readonly dim: number;
    readonly parent?: VBaseCellCatCore;
    readonly src: Value;
    readonly dst: Value;
} | {
    readonly tag: 'c-neutral-hom';
    readonly rootCatNe: VNeutral;
    readonly rootIsStrict: boolean;
    readonly level: number;
    readonly dim: number;
    readonly parent?: VBaseCellCatCore;
    readonly src: Value;
    readonly dst: Value;
};
export interface VTransfCatCore {
    readonly tag: 'c-transf';
    readonly mode: TransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly src: VFun;
    readonly dst: VFun;
}
export interface VModifCatCore {
    readonly tag: 'c-modif';
    /** Higher cell dimension k >= 2 inside FunctorCat(mode, dom, cod) (k=2 modification, k=3 perturbation, ...). */
    readonly dim: number;
    readonly mode: TransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly srcFun: VFun;
    readonly dstFun: VFun;
    readonly parent: VTransfCatCore | VModifCatCore;
    /**
     * Object-indexed (k-1)-hom category `fibCat(x)` in `cod`:
     *   - dim = 2: `Hom_cod(srcFun[x], dstFun[x])`
     *   - dim = k+1: `Hom_{parent.fibCat(x)}(parent.lhs[x], parent.rhs[x])`
     * An inhabitant `m` of `Obj(c-modif)` has `m.atObj(x) : Obj(Hom_{fibCat(x)}(lhs[x], rhs[x]))`.
     */
    readonly fibCat: (x: Value) => VCat;
    readonly lhs: VTransf | VModif;
    readonly rhs: VTransf | VModif;
}
export interface VCommaCatCore {
    readonly tag: 'c-comma';
    readonly mode: CommaMode;
    /** A directed Hom keeps the two projection slots in order. Only the cross-cell changes orientation. */
    readonly homOf?: {
        readonly parent: VCommaCatCore;
        readonly src: Value;
        readonly dst: Value;
        readonly reversed: boolean;
    };
    readonly leftDom: VCat;
    readonly rightDom: VCat;
    readonly cod: VCat;
    readonly leftFun: VFun;
    readonly rightFun: VFun;
}
export interface VStructCatCore {
    readonly tag: 'c-struct';
    readonly level: number;
    readonly u0: number;
    readonly u1: number;
    readonly base: VCat;
    readonly dObj: Value;
    readonly dHom: Value;
    readonly dHomIsProp: Value;
    readonly dId: Value;
    readonly dComp: Value;
}
export type VCatCore = {
    readonly tag: 'c-cat-cart';
    readonly level: number;
} | {
    readonly tag: 'c-cat-lax';
    readonly level: number;
    readonly natural?: true;
} | {
    readonly tag: 'c-grpd-cat';
    readonly level: number;
} | {
    readonly tag: 'c-terminal';
    readonly discrete?: boolean;
} | {
    readonly tag: 'c-product';
    readonly fst: VCat;
    readonly snd: VCat;
} | {
    readonly tag: 'c-join';
    readonly left: VCat;
    readonly right: VCat;
} | {
    readonly tag: 'c-local-core';
    readonly inner: VCat;
} | {
    readonly tag: 'c-path';
    readonly grpd: VGrpd;
} | {
    readonly tag: 'c-functor';
    readonly mode: TransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
} | VTransfCatCore | VModifCatCore | {
    readonly tag: 'c-sigma';
    readonly pol: SigmaPolarity;
    readonly base: VCat;
    readonly fam: VFun;
    readonly isLaxFam?: boolean;
} | VCommaCatCore | VStructCatCore | {
    readonly tag: 'c-walking-end';
} | {
    readonly tag: 'c-walking-arrow';
} | VBaseCellCatCore | {
    readonly tag: 'c-neutral';
    readonly ne: VNeutral;
    readonly level: number;
    readonly isStrict: boolean;
    readonly catProfile?: CatProfile;
};
export interface VFun {
    /** The immediately preceding operation on a computed Hom restriction. */
    readonly restrictionParent?: VFun;
    readonly compositionForm?: {
        readonly cat: VCat;
        readonly x: Value;
        readonly y: Value;
        readonly z: Value;
    } & ({
        readonly side: 'joint';
    } | {
        readonly side: 'post' | 'pre';
        readonly fixed: Value;
    });
    readonly tag: 'v-fun';
    readonly dom: VCat;
    readonly cod: VCat;
    readonly atObj: (x: Value) => Value;
    readonly atHom: (src: Value, dst: Value) => VFun;
    /** Present iff this functor is a neutral variable/expression (triggers inward spine fusion). */
    readonly neutralHead?: VNeutral;
    /** The actual parent of a neutral Hom action. Reconstructing it from
     * a head alone loses earlier Hom applications and their spine laws. */
    readonly neutralHomParent?: VFun;
    /** True for `idFunVal` so functor composition `id ∘ F ≡ F ≡ F ∘ id` preserves glued heads in `O(1)`. */
    readonly isIdentityFun?: true;
    /** Optional composite-functor congruence record preserving `v-glued` factors for `convFun`. */
    readonly compForm?: {
        readonly mid: VCat;
        readonly first: VFun;
        readonly second: VFun;
        readonly rawSecond: Value;
        readonly rawFirst: Value;
    };
    /** Computed diagram with a structural readback. No neutral functor fusion. */
    readonly diagramForm?: VNeutral;
    /** The classifier action of the first opposite has a shifted source. */
    readonly opClassifierLevel?: number;
    /** Preserve the shifted source and the target profile on readback. */
    readonly totalOpClassifier?: {
        readonly level: number;
        readonly cartOnly: boolean;
    };
    /** A computed Gray operation has an exact readback without making it a neutral functor. */
    readonly grayForm?: Extract<VNeutral, {
        tag: 'n-gray-op-head';
    }>;
    /** Read back an applied family before selecting its movement. */
    readonly homdForm?: {
        readonly pol: SigmaPolarity;
        readonly laxFam: boolean;
        readonly level: number;
        readonly base: VCat;
        readonly srcFam: VFun;
        readonly dstFam: VFun;
        readonly dispMap: VTransf;
        readonly x: Value;
        readonly u: Value;
        readonly y: Value;
        readonly v: Value;
    };
    /** Quote the representable before expanding a dependent Hom to another total. */
    readonly repForm?: {
        readonly level: number;
        readonly srcObj: Value;
    };
    readonly homBifunBase?: VCat;
    /** Joint evaluation on the Cartesian mapping category and its argument. */
    readonly evaluationForm?: {
        readonly b: VCat;
        readonly c: VCat;
    };
    /** The uncurried operation retains the complete action before evaluation. */
    readonly uncurryForm?: {
        readonly b: VCat;
        readonly c: VCat;
        readonly fun: VFun;
    };
    readonly curryForm?: {
        readonly b: VCat;
        readonly c: VCat;
        readonly fun: VFun;
    };
    /** Preserve the original orientation for quotation of pulled-back families. */
    readonly dualForm?: {
        readonly dual: Duality;
        readonly inner: VFun;
    };
    /** The chosen leg and the two sides of its Join determine quotation. */
    readonly joinLeg?: {
        readonly tag: 'join-inl';
        readonly left: VCat;
        readonly right: VCat;
    } | {
        readonly tag: 'join-inr';
        readonly left: VCat;
        readonly right: VCat;
    };
    /** Optional structural provenance for quoting displayed/sigma structural functors. */
    readonly dispForm?: {
        readonly kind: 'sigma-reindex';
        readonly pol: SigmaPolarity;
        readonly base: VCat;
        readonly sub: VFun;
        readonly fam: VFun;
    } | {
        readonly kind: 'disp-fst';
        readonly isLaxFam: boolean;
        readonly pol: SigmaPolarity;
        readonly level: number;
        readonly base: VCat;
        readonly fam: VFun;
    } | {
        readonly kind: 'disp-intro';
        readonly isLaxFam: boolean;
        readonly pol: SigmaPolarity;
        readonly level: number;
        readonly base: VCat;
        readonly fam: VFun;
        readonly baseObj: Value;
    } | {
        readonly kind: 'disp-map';
        readonly isLaxFam: boolean;
        readonly pol: SigmaPolarity;
        readonly level: number;
        readonly base: VCat;
        readonly srcFam: VFun;
        readonly dstFam: VFun;
        readonly funcd: VTransf;
    };
    /** Optional structural provenance for quoting comma/struct structural functors. */
    readonly commaStructForm?: {
        readonly kind: 'comma-fst';
        readonly commaCore: VCommaCatCore;
    } | {
        readonly kind: 'comma-snd';
        readonly commaCore: VCommaCatCore;
    } | {
        readonly kind: 'comma-arrow';
        readonly commaCore: VCommaCatCore;
    } | {
        readonly kind: 'comma-lift';
        readonly commaCore: VCommaCatCore;
        readonly srcCat: VCat;
        readonly fstFun: VFun;
        readonly sndFun: VFun;
        readonly squareTransf: VTransf;
    } | {
        readonly kind: 'struct-forget';
        readonly structCore: VStructCatCore;
    } | {
        readonly kind: 'struct-map';
        readonly structCod: boolean;
        readonly domCore: VStructCatCore;
        readonly codCat: VCat;
        readonly mapObj: Value;
        readonly mapStep: Value;
        readonly mapId: Value;
        readonly mapComp: Value;
    };
    /** Present for `path-hom-fun` functors with explicit 1-cell action over `c-path`-Hom `StrictCat`s. */
    readonly explicitHom1?: boolean;
    /** A pathHomFun has just supplied this entire Hom map. Compare it as
     * a functor before relying on its action at an individual path. */
    readonly suppliedPathAction?: true;
    readonly explicitHom1Form?: {
        readonly map0: Value;
        readonly map1: Value;
    };
}
interface CylinderFace {
    readonly face: 'source' | 'target';
    readonly cell: VModif;
    readonly x: Value;
    readonly y: Value;
}
export interface VTransf {
    /** Reconstruct the dual before trying to quote its projected components. */
    readonly oppositeForm?: {
        readonly dual: Duality;
        readonly inner: VTransf;
    };
    readonly cylinderFace?: CylinderFace;
    readonly tag: 'v-transf';
    readonly mode: TransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly src: VFun;
    readonly dst: VFun;
    readonly atObj: (x: Value) => Value;
    /**
     * Returns the laxity transformation `Hom_dom(x, y) -> Hom_cod(src[x], dst[y])`
     * obeying the strict associative Leibniz spine law.
     */
    readonly laxity: (x: Value, y: Value) => VTransf;
    readonly neutralHead?: VNeutral;
    /** True for `idTransfVal` so strict vertical composition `id ∘ τ ≡ τ ≡ τ ∘ id` collapses in `O(1)`. */
    readonly isIdentityTransf?: true;
    readonly constantForm?: {
        readonly source: Value;
        readonly target: Value;
        readonly arrow: Value;
    };
    readonly forgottenStrict?: VTransf;
    /** Recoverable whiskering, with its actual mode, fixed functor and moving input. */
    readonly whiskerForm?: {
        readonly side: 'pre' | 'post';
        readonly fixed: VFun;
        readonly inner: VTransf;
    };
    readonly diagramForm?: VNeutral;
    /** Based movement or a restriction of its preceding comparison. */
    readonly basedForm?: {
        readonly pol: SigmaPolarity;
        readonly ambient: VCat;
        readonly anchor: Value;
    } | {
        readonly parent: VTransf;
        readonly x: Value;
        readonly y: Value;
    };
    readonly homActionForm?: {
        readonly fun: VFun;
        readonly srcObj: Value;
    };
    /** Optional strict vertical-composite congruence record preserving `v-glued` factors for `convTransf`. */
    readonly vcompForm?: {
        readonly mid: VFun;
        readonly rawEta: Value;
        readonly rawEps: Value;
    };
    /** True whenever this transformation depends on an open neutral transformation head (`neutralHead` or neutral factor). */
    readonly hasNeutralTransf?: boolean;
    /** Optional closed naturality path evaluator for `struct-transf` / `cart-transf-mk` (`mode === 'natural'`). */
    readonly customNatEq?: (x: Value, y: Value, p: Value) => VPathSpine;
    readonly cartTransfForm?: {
        readonly atObjFn: Value;
        readonly natEqFn: Value;
        readonly natIdFn: Value;
        readonly natCompFn: Value;
    };
    readonly structCodBaseHomIsSetFn?: Value;
    readonly structTransfForm?: {
        readonly canonStructDom: boolean;
        readonly atObjFn: Value;
        readonly natEqFn: Value;
        readonly codBaseHomIsSetFn: Value;
    };
}
export interface VModif {
    readonly cylinderFace?: CylinderFace;
    readonly isIdentityModif?: true;
    readonly vcompForm?: {
        readonly mid: VTransf | VModif;
        readonly first: VModif;
        readonly second: VModif;
    };
    /** Only for transformations whose construction supplies a strict cylinder. */
    readonly pointwiseStrict?: true;
    readonly tag: 'v-modif';
    readonly diagramForm?: VNeutral;
    readonly dim: number;
    readonly mode: TransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly srcFun: VFun;
    readonly dstFun: VFun;
    readonly parent: VTransfCatCore | VModifCatCore;
    readonly fibCat: (x: Value) => VCat;
    readonly lhs: VTransf | VModif;
    readonly rhs: VTransf | VModif;
    readonly atObj: (x: Value) => Value;
    /**
     * A Cartesian modification also supplies compatibility between its
     * two naturality paths. The forward inclusion retains that cylinder.
     * Returns a `dim`-cell (`mode: 'lax'`) inside `Functor_lax(Hom_dom(x, y), Hom_cod(srcFun[x], dstFun[y]))`
     * filling the `(dim + 1)`-cylinder in `Hom_cod(srcFun[x], dstFun[y])`.
     */
    readonly laxity: (x: Value, y: Value) => VModif;
    readonly neutralHead?: VNeutral;
}
/** Diagrammatic path atom `lhs =_ty rhs` inside `VPathSpine`. */
export type VPathAtom = {
    readonly tag: 'p-pair';
    readonly fstPath: VPathSpine;
    readonly sndPath: VPathSpine;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'p-neutral';
    readonly ne: VNeutral;
    readonly inv: boolean;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'p-ap';
    readonly dom: VGrpd;
    readonly cod: VGrpd;
    readonly fn: (v: Value) => Value;
    readonly inner: VPathAtom;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'p-strict-nat';
    readonly dom: VCat;
    readonly cod: VCat;
    readonly srcFun: VFun;
    readonly dstFun: VFun;
    readonly strictTransf: VTransf;
    readonly srcObj: Value;
    readonly dstObj: Value;
    readonly arrow: Value;
    readonly inv: boolean;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'p-ua';
    readonly level: number;
    readonly fwdDom: VGrpd;
    readonly fwdCod: VGrpd;
    readonly toFn: Value;
    readonly fromFn: Value;
    readonly retrProof: Value;
    readonly sectProof: Value;
    readonly inv: boolean;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'p-funext';
    readonly nameHint: string;
    readonly dom: VGrpd;
    readonly cod: (x: Value) => VGrpd;
    readonly lhsFn: Value;
    readonly rhsFn: Value;
    readonly homotopy: Value;
    readonly inv: boolean;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'p-circle-loop';
    readonly inv: boolean;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'p-struct-hom-ext';
    readonly structCore: VStructCatCore;
    readonly src: Value;
    readonly dst: Value;
    readonly origLhs: Value;
    readonly origRhs: Value;
    readonly baseEq: VPathSpine;
    readonly inv: boolean;
    readonly lhs: Value;
    readonly rhs: Value;
};
/** Flat associative path spine `lhs = x_0 --atoms[0]--> ... --atoms[k-1]--> x_k = rhs`. */
export interface VPathSpine {
    readonly tag: 'v-path-spine';
    readonly ty: VGrpd;
    readonly lhs: Value;
    readonly rhs: Value;
    readonly atoms: readonly VPathAtom[];
}
/** Diagrammatic atomic cell `src -> dst` inside `VCellSpine`. */
export type VCellAtom = {
    readonly tag: 'ca-walking-loop';
    readonly src: Value;
    readonly dst: Value;
} | {
    readonly tag: 'ca-walking-arrow-seg';
    readonly src: Value;
    readonly dst: Value;
} | {
    readonly tag: 'ca-neutral';
    readonly ne: VNeutral;
    readonly src: Value;
    readonly dst: Value;
} | {
    /** Neutral functor `fun` (with `fun.neutralHead` defined) applied to non-identity `arg`. */
    readonly tag: 'ca-fapp';
    readonly fun: VFun;
    readonly funNe: VNeutral;
    readonly argSrc: Value;
    readonly argDst: Value;
    readonly arg: Value;
    readonly src: Value;
    readonly dst: Value;
} | {
    /** `Core_incl(cat)` applied to a single non-refl path atom `pathAtom : src = dst`. */
    readonly tag: 'ca-core-incl';
    readonly cat: VCat;
    readonly pathAtom: VPathAtom;
    readonly src: Value;
    readonly dst: Value;
};
/** Flat associative Došen cell spine `src = x_0 --atoms[0]--> ... --atoms[k-1]--> x_k = dst`. */
export interface VCellSpine {
    readonly tag: 'v-cell-spine';
    readonly homCore: VBaseCellCatCore;
    readonly src: Value;
    readonly dst: Value;
    readonly atoms: readonly VCellAtom[];
}
/** Atomic step `src -> dst` inside a flat `VStructHomSpine`. */
export type VStructHomAtom = {
    readonly tag: 'sa-mk';
    readonly src: Value;
    readonly dst: Value;
    readonly baseArrow: Value;
    readonly lawProof: Value;
} | {
    readonly tag: 'sa-neutral';
    readonly src: Value;
    readonly dst: Value;
    readonly ne: VNeutral;
};
/** Flat associative concrete-comprehension 1-morphism spine `src --atoms[0]--> ... --atoms[k-1]--> dst`. */
export interface VStructHomSpine {
    readonly tag: 'v-struct-hom-spine';
    readonly structCore: VStructCatCore;
    readonly src: Value;
    readonly dst: Value;
    readonly atoms: readonly VStructHomAtom[];
}
export interface VPathOperations {
    readonly act: (dom: VGrpd, cod: VGrpd, fn: (v: Value) => Value, lhs: Value, rhs: Value, path: VPathSpine) => VPathSpine;
    readonly transport: (level: number, src: VGrpd, dst: VGrpd, p: VPathSpine, x: Value) => Value;
    readonly eliminate: (A: VGrpd, a: Value, motive: (y: Value, p: Value) => VGrpd, d: Value, b: Value, p: VPathSpine) => Value;
}
export type VNeutral = {
    readonly tag: 'n-weak-body';
    readonly i: number;
    readonly s: number;
    readonly j: number;
    readonly A: Value;
    readonly X: Value;
    readonly Y: Value;
    readonly F: Value;
    readonly u?: Value;
    readonly ty: VGrpd;
} | {
    readonly tag: 'n-telescope';
    readonly head: TelescopeHead;
} | {
    readonly tag: 'n-directed';
    readonly head: DirectedHead;
    readonly paths?: VPathOperations;
} | {
    readonly tag: 'n-obj-var';
    readonly level: number;
    readonly probe?: symbol;
    readonly name: string;
    readonly ty: VGrpd;
} | {
    readonly tag: 'n-fun-var';
    readonly level: number;
    readonly name: string;
    readonly cat: VCat;
} | {
    readonly tag: 'n-global-opaque';
    readonly binding: symbol;
    readonly name: string;
    readonly ty: VGrpd;
} | {
    readonly tag: 'n-app-grpd';
    readonly fn: VNeutral;
    readonly arg: Value;
    readonly argTy: VGrpd;
} | {
    readonly tag: 'n-fst-grpd';
    readonly pair: VNeutral;
} | {
    readonly tag: 'n-snd-grpd';
    readonly pair: VNeutral;
} | {
    readonly tag: 'n-empty-elim';
    readonly motive: (v: Value) => VGrpd;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-bool-elim';
    readonly motive: (v: Value) => VGrpd;
    readonly falseCase: Value;
    readonly trueCase: Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-nat-elim';
    readonly motive: (v: Value) => VGrpd;
    readonly zeroCase: Value;
    readonly succCase: (n: Value, ih: Value) => Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-sum-elim';
    readonly leftTy: VGrpd;
    readonly rightTy: VGrpd;
    readonly motive: (v: Value) => VGrpd;
    readonly inlCase: (a: Value) => Value;
    readonly inrCase: (b: Value) => Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-list-elim';
    readonly elemTy: VGrpd;
    readonly motive: (v: Value) => VGrpd;
    readonly nilCase: Value;
    readonly consCase: (h: Value, t: Value, ih: Value) => Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-eq-j';
    readonly ty: VGrpd;
    readonly base: Value;
    readonly motive: (y: Value, p: Value) => VGrpd;
    readonly reflCase: Value;
    readonly target: Value;
    readonly path: VPathSpine;
} | {
    readonly tag: 'n-boundary-read';
    readonly T: Extract<VGrpdWhnf, {
        tag: 'v-boundary';
    }>;
    readonly field: VNeutral;
    readonly i: Value;
} | {
    readonly tag: 'n-m-out';
    readonly type: Extract<VGrpdWhnf, {
        tag: 'v-m-type';
    }>;
    readonly tree: VNeutral;
} | {
    readonly tag: 'n-action-root';
    readonly fun: VFun;
} | {
    readonly tag: 'n-unit-paste';
    readonly ambient: VCat;
    readonly point: Value;
    readonly factors: readonly Value[];
} | {
    readonly tag: 'n-cart-naturality';
    readonly action: VTransf;
    readonly parent: VNeutral;
    readonly x: Value;
    readonly y: Value;
    readonly p: Value;
} | {
    readonly tag: 'n-fapp0';
    /** Retain the action at the parent Hom for composing neutral images. */
    readonly homAction?: VFun;
    readonly funNe: VNeutral;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly arg: Value;
} | {
    readonly tag: 'n-fapp1';
    readonly funNe: VNeutral;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly src: Value;
    readonly dst: Value;
} | {
    readonly tag: 'n-dual-fun';
    readonly dual: Duality;
    readonly innerNe: VNeutral;
} | {
    readonly tag: 'n-tapp0';
    readonly transfNe: VNeutral;
    readonly mode: TransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly arg: Value;
    readonly srcFun?: VFun;
    readonly dstFun?: VFun;
} | {
    readonly tag: 'n-mlaxity';
    readonly transfNe: VNeutral;
    readonly core: VModifCatCore;
    readonly srcObj: Value;
    readonly dstObj: Value;
} | {
    readonly tag: 'n-homd-diagram';
    readonly part: 'source' | 'target' | 'root';
    readonly level: number;
    readonly base: VCat;
    readonly family: VFun;
} | {
    readonly tag: 'n-homd-comparison';
    readonly level: number;
    readonly base: VCat;
    readonly family: VFun;
    readonly x: Value;
    readonly section: VTransf;
    readonly y: Value;
    readonly z: Value;
    readonly arrow: Value;
} | {
    readonly tag: 'n-diagram-action';
    readonly transf: VTransf;
    readonly x: Value;
    readonly y: Value;
} | {
    readonly tag: 'n-forget-strict';
    readonly mode: NonCartTransfMode;
    readonly strict: VTransf;
} | {
    readonly tag: 'n-tlaxity';
    /** The action which produced this projection, including its next Hom. */
    readonly action?: VTransf;
    readonly srcFun: VFun;
    readonly dstFun: VFun;
    readonly transfNe: VNeutral;
    readonly mode: NonCartTransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly srcObj: Value;
    readonly dstObj: Value;
} | {
    readonly tag: 'n-walking-is-one-cat';
    readonly x: Value;
    readonly y: Value;
} | {
    readonly tag: 'n-walking-arrow-is-one-cat';
    readonly x: Value;
    readonly y: Value;
} | {
    readonly tag: 'n-walking-arrow-rec';
    readonly cod: VCat;
    readonly zeroObj: Value;
    readonly oneObj: Value;
    readonly segCell: Value;
} | {
    readonly tag: 'n-walking-arrow-ind-transf';
    readonly mode: NonCartTransfMode;
    readonly cod: VCat;
    readonly srcFun: VFun;
    readonly dstFun: VFun;
    readonly zeroCell: Value;
    readonly oneCell: Value;
    readonly segCell: Value;
} | {
    readonly tag: 'n-walking-ind';
    readonly level: number;
    readonly srcFam: VFun;
    readonly dstFam: VFun;
    readonly baseFun: VFun;
    readonly loopCoherence: VTransf;
} | {
    readonly tag: 'n-comma-lift';
    readonly form: Extract<VFun['commaStructForm'], {
        kind: 'comma-lift';
    }>;
} | {
    readonly tag: 'n-comma-arrow';
    readonly core: VCommaCatCore;
} | {
    readonly tag: 'n-fixed-interchange';
    readonly reversed: boolean;
    readonly firstCat: VCat;
    readonly secondCat: VCat;
    readonly first: Value;
    readonly second: Value;
} | {
    readonly tag: 'n-fixed-whisker';
    readonly side: 'post' | 'pre';
    readonly dom: VCat;
    readonly mode: 'lax' | 'gray-oplax';
    readonly A: VCat;
    readonly B: VCat;
    readonly F: VFun;
    readonly G: VFun;
    readonly x: Value;
    readonly y: Value;
} | {
    readonly tag: 'n-whisker';
    readonly side: 'post' | 'pre';
    readonly cat: VCat;
    readonly a: Value;
    readonly b: Value;
    readonly c: Value;
    readonly arrow: Value;
} | {
    readonly tag: 'n-coe-atom';
    readonly level: number;
    readonly atom: VPathAtom;
    readonly val: Value;
} | {
    readonly tag: 'n-happly-atom';
    readonly nameHint: string;
    readonly dom: VGrpd;
    readonly cod: (x: Value) => VGrpd;
    readonly atom: VPathAtom;
    readonly arg: Value;
} | {
    readonly tag: 'n-circle-is-groupoid';
} | {
    readonly tag: 'n-circle-ind';
    readonly image: VPathOperations;
    readonly nameHint: string;
    readonly motiveLevel: number;
    readonly motive: (x: Value) => VGrpd;
    readonly baseCase: Value;
    readonly loopCase: Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-circle-ind-loop-beta';
    readonly image: VPathOperations;
    readonly nameHint: string;
    readonly motiveLevel: number;
    readonly motive: (x: Value) => VGrpd;
    readonly baseCase: Value;
    readonly loopCase: Value;
} | {
    readonly tag: 'n-sheaf-restr';
    readonly site: VCat;
    readonly covTy: VGrpd;
    readonly covVal: Value;
    readonly pshFun: VFun;
    readonly srcObj: Value;
    readonly dstObj: Value;
    readonly arrow: Value;
    readonly innerNe: VNeutral;
} | {
    readonly tag: 'n-sheaf-is-set';
    readonly site: VCat;
    readonly covTy: VGrpd;
    readonly covVal: Value;
    readonly pshFun: VFun;
    readonly obj: Value;
} | {
    readonly tag: 'n-sheaf-pullback';
    readonly site: VCat;
    readonly covTy: VGrpd;
    readonly covVal: Value;
    readonly pshFun: VFun;
    readonly baseObj: Value;
    readonly targetObj: Value;
    readonly reindex: Value;
    readonly sieveTy: VGrpd;
    readonly sieve: Value;
    readonly isCovTy: VGrpd;
    readonly covProof: Value;
    readonly matchTy: VGrpd;
    readonly match: Value;
} | {
    readonly tag: 'n-sheaf-silent';
    readonly site: VCat;
    readonly covTy: VGrpd;
    readonly covVal: Value;
    readonly pshFun: VFun;
    readonly secTy: VGrpd;
    readonly obj: Value;
    readonly sieveTy: VGrpd;
    readonly sieve: Value;
    readonly isCovTy: VGrpd;
    readonly covProof: Value;
    readonly sec: Value;
} | {
    readonly tag: 'n-sheaf-rho-nat';
    readonly secW: VGrpd;
    readonly lhs: Value;
    readonly rhs: Value;
} | {
    readonly tag: 'n-sheaf-rec-head';
    readonly site: VCat;
    readonly covTy: VGrpd;
    readonly covVal: Value;
    readonly pshTy: VGrpd;
    readonly pshFun: VFun;
    readonly targetPshFun: VFun;
    readonly isSetTy: VGrpd;
    readonly targetIsSet: Value;
    readonly isSheafTy: VGrpd;
    readonly targetIsSheaf: Value;
    readonly baseHomTy: VGrpd;
    readonly baseHom: Value;
} | {
    readonly tag: 'n-sheaf-rec-map';
    readonly head: VNeutral;
    readonly site: VCat;
    readonly obj: Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-sheaf-rec-nat';
    readonly head: VNeutral;
    readonly site: VCat;
    readonly srcObj: Value;
    readonly dstObj: Value;
    readonly arrow: Value;
    readonly secTy: VGrpd;
    readonly sec: Value;
} | {
    readonly tag: 'n-sheaf-rec-uniq';
    readonly head: VNeutral;
    readonly site: VCat;
    readonly psiTy: VGrpd;
    readonly psi: Value;
    readonly agreeTy: VGrpd;
    readonly agree: Value;
    readonly obj: Value;
    readonly secTy: VGrpd;
    readonly sec: Value;
} | {
    readonly tag: 'n-groupoidify-unit';
    readonly cat: VCat;
} | {
    readonly tag: 'n-groupoidify-is-groupoid';
    readonly cat: VCat;
} | {
    readonly tag: 'n-groupoidify-law';
    readonly law: 'beta' | 'eta';
    readonly cat: VCat;
    readonly targetGrpd: VGrpd;
    readonly inputTy: VGrpd;
    readonly input: Value;
} | {
    readonly tag: 'n-groupoidify-rec';
    readonly cat: VCat;
    readonly targetGrpd: VGrpd;
    readonly fun: VFun;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-groupoidify-rec-beta';
    readonly cat: VCat;
    readonly targetGrpd: VGrpd;
    readonly fun: VFun;
    readonly src: Value;
    readonly dst: Value;
    readonly arrow: Value;
} | {
    readonly tag: 'n-groupoidify-homotopy';
    readonly cat: VCat;
    readonly targetGrpd: VGrpd;
    readonly is1GrpdTy: VGrpd;
    readonly targetIs1Grpd: Value;
    readonly lhsMap: Value;
    readonly rhsMap: Value;
    readonly ptEqTy: VGrpd;
    readonly ptEq: Value;
    readonly edgeNatTy: VGrpd;
    readonly edgeNat: Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-join-id';
    readonly left: VCat;
    readonly right: VCat;
    readonly dual: Duality;
    readonly obj: Value;
} | {
    readonly tag: 'n-join-comp';
    readonly left: VCat;
    readonly right: VCat;
    readonly x: Value;
    readonly y: Value;
    readonly z: Value;
    readonly second: Value;
    readonly first: Value;
} | {
    readonly tag: 'n-join-elim-fun';
    readonly left: VCat;
    readonly right: VCat;
    readonly cod: VCat;
    readonly leftFun: VFun;
    readonly rightFun: VFun;
    readonly crossTy: VGrpd;
    readonly crossTransf: VTransf;
} | {
    readonly tag: 'n-join-observe-cross';
    readonly left: VCat;
    readonly right: VCat;
    readonly cod: VCat;
    readonly fun: VFun;
} | {
    readonly tag: 'n-join-cone-1cat';
    readonly left: VCat;
    readonly right: VCat;
    readonly cod: VCat;
    readonly isOneCatTy: VGrpd;
    readonly codIsOneCat: Value;
    readonly leftFun: VFun;
    readonly rightFun: VFun;
    readonly crossCellTy: VGrpd;
    readonly crossCell: Value;
    readonly leftNatTy: VGrpd;
    readonly leftNat: Value;
    readonly rightNatTy: VGrpd;
    readonly rightNat: Value;
} | {
    readonly tag: 'n-ua-id-loop';
    readonly level: number;
    readonly ty: VGrpd;
    readonly homotopy: Value;
} | {
    readonly tag: 'n-ua-id-loop-beta';
    readonly level: number;
    readonly ty: VGrpd;
    readonly homotopy: Value;
    readonly arg: Value;
} | {
    readonly tag: 'n-pushout-glue';
    readonly pushoutTy: Extract<VGrpd, {
        tag: 'v-pushout-grpd';
    }>;
    readonly point: Value;
} | {
    readonly tag: 'n-pushout-ind';
    readonly image: VPathOperations;
    readonly pushoutTy: Extract<VGrpd, {
        tag: 'v-pushout-grpd';
    }>;
    readonly motiveNameHint: string;
    readonly motiveLevel: number;
    readonly motive: (u: Value) => VGrpd;
    readonly inlNameHint: string;
    readonly inlCase: (a: Value) => Value;
    readonly inrNameHint: string;
    readonly inrCase: (b: Value) => Value;
    readonly glueNameHint: string;
    readonly glueCase: (c: Value) => Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-pushout-ind-glue-beta';
    readonly image: VPathOperations;
    readonly pushoutTy: Extract<VGrpd, {
        tag: 'v-pushout-grpd';
    }>;
    readonly motiveNameHint: string;
    readonly motiveLevel: number;
    readonly motive: (u: Value) => VGrpd;
    readonly inlNameHint: string;
    readonly inlCase: (a: Value) => Value;
    readonly inrNameHint: string;
    readonly inrCase: (b: Value) => Value;
    readonly glueNameHint: string;
    readonly glueCase: (c: Value) => Value;
    readonly point: Value;
} | {
    readonly tag: 'n-trunc0-is-set';
    readonly inner: VGrpd;
} | {
    readonly tag: 'n-trunc0-ind';
    readonly truncTy: Extract<VGrpd, {
        tag: 'v-trunc0-grpd';
    }>;
    readonly motiveNameHint: string;
    readonly motiveLevel: number;
    readonly motive: (u: Value) => VGrpd;
    readonly isSetMotiveTy: VGrpd;
    readonly isSetMotive: Value;
    readonly inNameHint: string;
    readonly inCase: (x: Value) => Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-trunc-is-trunc';
    readonly deg: Value;
    readonly inner: VGrpd;
} | {
    readonly tag: 'n-trunc-ind';
    readonly truncTy: Extract<VGrpd, {
        tag: 'v-trunc-grpd';
    }>;
    readonly motiveNameHint: string;
    readonly motiveLevel: number;
    readonly motive: (u: Value) => VGrpd;
    readonly isTruncMotiveTy: VGrpd;
    readonly isTruncMotive: Value;
    readonly inNameHint: string;
    readonly inCase: (x: Value) => Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-w-elim';
    readonly wTy: Extract<VGrpd, {
        tag: 'v-w-grpd';
    }>;
    readonly motiveNameHint: string;
    readonly motiveLevel: number;
    readonly motive: (w: Value) => VGrpd;
    readonly aNameHint: string;
    readonly fNameHint: string;
    readonly ihNameHint: string;
    readonly stepCase: (a: Value, f: Value, ih: Value) => Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-struct-hom-base';
    readonly structCore: VStructCatCore;
    readonly src: Value;
    readonly dst: Value;
    readonly atomNe: VNeutral;
} | {
    readonly tag: 'n-struct-hom-law';
    readonly structCore: VStructCatCore;
    readonly src: Value;
    readonly dst: Value;
    readonly spine: VStructHomSpine;
} | {
    readonly tag: 'n-struct-map-atom';
    readonly structCod: boolean;
    readonly domCore: VStructCatCore;
    readonly codCat: VCat;
    readonly mapObj: Value;
    readonly mapStep: Value;
    readonly mapId: Value;
    readonly mapComp: Value;
    readonly argSrc: Value;
    readonly argDst: Value;
    readonly innerNe: VNeutral;
} | {
    readonly tag: 'n-gray-op-head';
    readonly op: {
        readonly kind: 'comp-gray-cart';
        readonly A: VCat;
        readonly B: VCat;
        readonly D: VCat;
    } | {
        readonly kind: 'comp-gray';
        readonly mode: NonCartTransfMode;
        readonly A: VCat;
        readonly B: VCat;
        readonly D: VCat;
    } | {
        readonly kind: 'flip-gray';
        readonly dir: 'to-right' | 'to-left';
        readonly X: VCat;
        readonly Y: VCat;
        readonly Z: VCat;
        readonly H: VFun;
    };
};
export type Value = {
    readonly tag: 'v-boundary-intro';
    readonly body: Value;
} | {
    readonly tag: 'v-m-node';
    readonly entry: Value;
} | {
    readonly tag: 'v-m-corec';
    readonly level: number;
    readonly states: Value;
    readonly step: Value;
    readonly seed: Value;
} | VGrpd | {
    readonly tag: 'v-cat-val';
    readonly cat: VCat;
} | {
    readonly tag: 'v-tt';
} | {
    readonly tag: 'v-false';
} | {
    readonly tag: 'v-true';
} | {
    readonly tag: 'v-zero';
} | {
    readonly tag: 'v-succ';
    readonly pred: Value;
} | {
    readonly tag: 'v-nat-lit';
    readonly val: bigint;
} | {
    readonly tag: 'v-circle-base';
} | {
    readonly tag: 'v-groupoidify-pt';
    readonly cat: VCat;
    readonly obj: Value;
} | {
    readonly tag: 'v-pushout-inl';
    readonly val: Value;
} | {
    readonly tag: 'v-pushout-inr';
    readonly val: Value;
} | {
    readonly tag: 'v-trunc0-in';
    readonly val: Value;
} | {
    readonly tag: 'v-trunc-in';
    readonly val: Value;
} | {
    readonly tag: 'v-w-sup';
    readonly node: Value;
    readonly subtrees: Value;
} | {
    readonly tag: 'v-sheaf-ret';
    readonly obj: Value;
    readonly val: Value;
} | {
    readonly tag: 'v-sheaf-glue';
    readonly baseObj: Value;
    readonly targetObj: Value;
    readonly reindex: Value;
    readonly sieveTy: VGrpd;
    readonly sieve: Value;
    readonly isCovTy: VGrpd;
    readonly covProof: Value;
    readonly matchTy: VGrpd;
    readonly match: Value;
} | {
    readonly tag: 'v-inl';
    readonly val: Value;
} | {
    readonly tag: 'v-inr';
    readonly val: Value;
} | {
    readonly tag: 'v-nil';
} | {
    readonly tag: 'v-cons';
    readonly head: Value;
    readonly tail: Value;
} | {
    readonly tag: 'v-lam-grpd';
    readonly nameHint: string;
    readonly dom: VGrpd;
    readonly fn: (arg: Value) => Value;
    readonly neutralHead?: VNeutral;
} | {
    readonly tag: 'v-pair';
    readonly fst: Value;
    readonly snd: Value;
    /** A typed composite in a strict total or comma. Projections
     * alone need not retain the intermediate dependent fibre. */
    readonly pasteForm?: {
        readonly cat: VCat;
        readonly x: Value;
        readonly mid: Value;
        readonly z: Value;
        readonly first: Value;
        readonly second: Value;
    };
    readonly neutralHead?: VNeutral;
    readonly neutralSigmaTy?: Extract<VGrpdWhnf, {
        tag: 'v-sigma-grpd';
    }>;
} | {
    readonly tag: 'v-glued';
    readonly glued: VGluedHead;
    readonly ty: VGrpd;
    readonly force: () => Value;
} | VPathSpine | VFun | VTransf | VModif | {
    readonly tag: 'v-walking-base';
} | {
    readonly tag: 'v-walking-arrow-zero';
} | {
    readonly tag: 'v-walking-arrow-one';
} | VCellSpine | VStructHomSpine | {
    /**
     * Generic functorial variable image under `Path_map(fn)` (`Path(domGrpd) -> Path(codGrpd)`),
     * representing the point part. Conversion also checks path action.
     */
    readonly tag: 'v-fun-path-var';
    readonly varLevel: number;
    readonly domGrpd: VGrpd;
    readonly codGrpd: VGrpd;
    readonly fn: (v: Value) => Value;
} | {
    /**
     * Generic functorial variable image under `Core_incl(cat) o Path_map(fn)` (`Path(domGrpd) -> cat`),
     * fusing under any strict functor `G : cat -> D` to `x0 => G.atObj(fn(x0))`!
     */
    readonly tag: 'v-fun-core-path-var';
    readonly varLevel: number;
    readonly domGrpd: VGrpd;
    readonly cat: VCat;
    readonly fn: (v: Value) => Value;
} | {
    readonly tag: 'v-neutral';
    readonly ne: VNeutral;
};
export interface EnvLookup {
    /** A raw valuation uses the same judgment as the empty checker context. */
    readonly signature?: CoreSignature;
    get(key: number | string): Value | undefined;
    has(key: number | string): boolean;
}
/**
 * O(1)-global-sharing NbE evaluation environment: keeps the immutable global
 * valuation map by reference (`0` copying across binders) and copies only local
 * binder entries (`0..10` entries).
 */
export declare class SplitEvalEnv implements EnvLookup {
    readonly globals: ReadonlyMap<string, Value> & {
        readonly signature?: CoreSignature;
    };
    readonly locals: ReadonlyMap<number, Value>;
    constructor(globals: ReadonlyMap<string, Value>, locals?: ReadonlyMap<number, Value>);
    get signature(): CoreSignature;
    get(key: number | string): Value | undefined;
    has(key: number | string): boolean;
    extend(varId: number, val: Value): SplitEvalEnv;
}
export type Env = EnvLookup;
/** Environment for structural `lift` (`x0 --p--> x1` in `Hom_A`). */
export interface LiftEntry {
    readonly lhs: Value;
    readonly rhs: Value;
    /** `arrow` is defined iff this variable varies along the lifted direction (`undefined` = constant!). */
    readonly arrow?: {
        readonly cat: VCat;
        readonly cell: Value;
    };
}
export type LiftEnv = ReadonlyMap<number, LiftEntry>;
export {};
