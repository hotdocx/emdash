/**
 * Semantic Value Domain for `endash` Normalization by Evaluation (NbE).
 *
 * All types in `endash` are represented as `VGrpd` values; categories carry an
 * inner canonical `VCatCore` paired with an exact `Duality` bitstream `{ diff, tail }`;
 * paths and directed cells use flat diagrammatic spines `x_0 --a_1--> ... --a_k--> x_k`.
 */
import { CommaMode, SigmaPolarity } from './ast';
import { CatProfile, DecDir, Duality, LaxFunMode, NonCartTransfMode, TransfMode } from './duality';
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
    readonly tag: 'v-pseudo-cat-u';
    readonly level: number;
} | {
    readonly tag: 'v-lax-cat-u';
    readonly level: number;
} | {
    readonly tag: 'v-empty';
} | {
    readonly tag: 'v-unit';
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
    readonly catNe: VNeutral;
} | {
    /**
     * Cell carrier `Obj(Hom_C(src, dst))` for base/neutral/WalkingEnd categories
     * whose morphisms are normalized Došen spines (`VCellSpine`).
     */
    readonly tag: 'v-cell-type';
    readonly homCore: VBaseCellCatCore;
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
    /** Unflattened binary cell tree carrier `Obj(Hom_W(src, dst))` for neutral `PseudoCat`/`LaxCat` (`v2.7.0`). */
    readonly tag: 'v-weak-cell-type';
    readonly homCore: VWeakNeutralHomCore;
} | {
    /** Coinductive `ω`-equivalence witness carrier `OmegaEquiv(cat, src, dst, cell)` (`v2.7.0`). */
    readonly tag: 'v-omega-equiv-type';
    readonly cat: VCat;
    readonly src: Value;
    readonly dst: Value;
    readonly cell: Value;
} | {
    /** Unary non-strict `ω`-functor carrier `LaxFun(fmode, dom, cod)` (`v2.7.0`). */
    readonly tag: 'v-lax-fun-type';
    readonly fmode: LaxFunMode;
    readonly dom: VCat;
    readonly cod: VCat;
} | {
    readonly tag: 'v-neutral-grpd';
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
export interface VDecCatCore {
    readonly tag: 'c-dec';
    readonly dir: DecDir;
    readonly ambient: VCat;
    readonly anchor: Value;
}
export interface VDecSliceAction {
    readonly isStrictFun: boolean;
    readonly atObj: (c: Value) => Value;
    readonly atHom: (c0: Value, c1: Value) => VDecSliceAction;
}
export interface VDecHomCatCore {
    readonly tag: 'c-dec-hom';
    readonly parentCat: VCat;
    readonly lhs: Value;
    readonly rhs: Value;
    readonly pol: SigmaPolarity;
    readonly baseCat: VCat;
    readonly targetCat: VCat;
    readonly fixedObj: Value;
    readonly act: VDecSliceAction;
}
export interface VWeakPathCatCore {
    readonly tag: 'c-weak-path';
    readonly grpd: VGrpd;
}
export interface VSkewLaxCatCore {
    readonly tag: 'c-skew-lax';
    readonly level: number;
    readonly u0: number;
    readonly u1: number;
    readonly objTy: VGrpd;
    readonly homFam: Value;
    readonly hom2IsSet: Value;
    readonly id1: Value;
    readonly comp1: Value;
    readonly assoc2: Value;
    readonly lunitor2: Value;
    readonly runitor2: Value;
    readonly lawsProof: Value;
}
export interface VTransferPseudoCatCore {
    readonly tag: 'c-transfer-pseudo';
    readonly level: number;
    readonly u0: number;
    readonly u1: number;
    readonly target: VCat;
    readonly objTy: VGrpd;
    readonly objMap: Value;
    readonly homFam: Value;
    readonly embedFun: Value;
    readonly embedEquiv: Value;
    readonly rawId: Value;
    readonly rawComp: Value;
    readonly compIso: Value;
    readonly unitIso: Value;
}
export interface VWeakNeutralHomCore {
    readonly tag: 'c-weak-neutral-hom';
    readonly rootCatNe: VNeutral;
    readonly rootProfile: 'pseudo' | 'lax';
    readonly level: number;
    readonly dim: number;
    readonly parent?: VWeakNeutralHomCore;
    readonly src: Value;
    readonly dst: Value;
}
export type VCatCore = {
    readonly tag: 'c-cat-cart';
    readonly level: number;
} | {
    readonly tag: 'c-cat-lax';
    readonly level: number;
} | {
    readonly tag: 'c-grpd-cat';
    readonly level: number;
} | {
    readonly tag: 'c-terminal';
} | {
    readonly tag: 'c-product';
    readonly fst: VCat;
    readonly snd: VCat;
} | {
    readonly tag: 'c-join';
    readonly left: VCat;
    readonly right: VCat;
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
} | VCommaCatCore | VStructCatCore | VDecCatCore | VDecHomCatCore | VWeakPathCatCore | VSkewLaxCatCore | VTransferPseudoCatCore | VWeakNeutralHomCore | {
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
    readonly tag: 'v-fun';
    readonly dom: VCat;
    readonly cod: VCat;
    readonly atObj: (x: Value) => Value;
    readonly atHom: (src: Value, dst: Value) => VFun;
    /** Present iff this functor is a neutral variable/expression (triggers inward spine fusion). */
    readonly neutralHead?: VNeutral;
    /** True for `idFunVal` so functor composition `id ∘ F ≡ F ≡ F ∘ id` preserves glued heads in `O(1)`. */
    readonly isIdentityFun?: true;
    /** Optional composite-functor congruence record preserving `v-glued` factors for `convFun`. */
    readonly compForm?: {
        readonly mid: VCat;
        readonly rawSecond: Value;
        readonly rawFirst: Value;
    };
    /** Quote the representable before expanding a dependent Hom to another total. */
    readonly repForm?: {
        readonly level: number;
        readonly srcObj: Value;
    };
    /** Preserve the original orientation for quotation of pulled-back families. */
    readonly dualForm?: {
        readonly dual: Duality;
        readonly inner: VFun;
    };
    /** Optional structural provenance for quoting presheaf/join combinators. */
    readonly pshForm?: {
        readonly tag: 'psh-prod';
        readonly site: VCat;
        readonly fstPsh: VFun;
        readonly sndPsh: VFun;
    } | {
        readonly tag: 'psh-exp';
        readonly site: VCat;
        readonly domPsh: VFun;
        readonly codPsh: VFun;
    } | {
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
    readonly explicitHom1Form?: {
        readonly map0: Value;
        readonly map1: Value;
    };
}
export interface VTransf {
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
    readonly forgottenStrict?: VTransf;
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
    /** Optional closed naturality path evaluator for `struct-transf` / `cart-transf-mk` (`mode === 'cart'`). */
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
    readonly tag: 'v-modif';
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
     * Option-β coinductive cylinder filler (active when `mode !== 'cart'`, strict identity when `mode === 'cart'`):
     * Returns a `dim`-cell (`mode: 'lax'`) inside `Functor_lax(Hom_dom(x, y), Hom_cod(srcFun[x], dstFun[y]))`
     * filling the `(dim + 1)`-cylinder in `Hom_cod(srcFun[x], dstFun[y])`.
     */
    readonly laxity: (x: Value, y: Value) => VModif;
    readonly neutralHead?: VNeutral;
}
/** Diagrammatic path atom `lhs =_ty rhs` inside `VPathSpine`. */
export type VPathAtom = {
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
export type VWeakCellNode = {
    readonly kind: 'wn-id';
    readonly obj: Value;
} | {
    readonly kind: 'wn-comp';
    readonly x: Value;
    readonly y: Value;
    readonly z: Value;
    readonly second: VWeakCellVal;
    readonly first: VWeakCellVal;
} | {
    readonly kind: 'wn-whisker';
    readonly side: 'post' | 'pre';
    readonly parentCat: VCat;
    readonly x: Value;
    readonly y: Value;
    readonly z: Value;
    readonly arrow: Value;
    readonly h0: Value;
    readonly h1: Value;
    readonly cell2: Value;
    readonly higherTrail?: readonly Value[];
} | {
    readonly kind: 'wn-coherator';
    readonly cohKind: 'assoc' | 'lunitor' | 'runitor';
    readonly parentCat: VCat;
    readonly args: readonly Value[];
} | {
    readonly kind: 'wn-neutral';
    readonly ne: VNeutral;
};
/** Unflattened binary cell tree for open `PseudoCat`/`LaxCat` Homs (`v2.7.0`). */
export interface VWeakCellVal {
    readonly tag: 'v-weak-cell';
    readonly homCore: VWeakNeutralHomCore;
    readonly src: Value;
    readonly dst: Value;
    readonly node: VWeakCellNode;
}
export type VOmegaEquivProv = {
    readonly kind: 'oe-neutral';
    readonly ne: VNeutral;
} | {
    readonly kind: 'oe-id';
    readonly cat: VCat;
    readonly obj: Value;
} | {
    readonly kind: 'oe-comp';
    readonly cat: VCat;
    readonly x: Value;
    readonly y: Value;
    readonly z: Value;
    readonly second: Value;
    readonly first: Value;
    readonly eqSecond: VOmegaEquiv;
    readonly eqFirst: VOmegaEquiv;
} | {
    readonly kind: 'oe-sym';
    readonly inner: VOmegaEquiv;
} | {
    readonly kind: 'oe-unit';
    readonly inner: VOmegaEquiv;
} | {
    readonly kind: 'oe-counit';
    readonly inner: VOmegaEquiv;
} | {
    readonly kind: 'oe-path';
    readonly grpd: VGrpd;
    readonly lhs: Value;
    readonly rhs: Value;
    readonly path: VPathSpine;
    readonly weakTarget: boolean;
} | {
    readonly kind: 'oe-cat-coherator';
    readonly cohKind: 'assoc' | 'lunitor' | 'runitor';
    readonly cat: VCat;
    readonly args: readonly Value[];
} | {
    readonly kind: 'oe-fun-coherator';
    readonly cohKind: 'unitor' | 'compositor';
    readonly fun: VLaxFun;
    readonly args: readonly Value[];
} | {
    readonly kind: 'oe-mk';
    readonly cat: VCat;
    readonly src: Value;
    readonly dst: Value;
    readonly fwd: Value;
    readonly inv: Value;
    readonly unitCell: Value;
    readonly counitCell: Value;
    readonly hom2IsSet: Value;
    readonly unitIsoInv: Value;
    readonly counitIsoInv: Value;
    readonly lawsProof: Value;
};
/** Coinductive `ω`-equivalence witness (`v2.7.0`, conservative intensional provenance). */
export interface VOmegaEquiv {
    readonly tag: 'v-omega-equiv';
    readonly cat: VCat;
    readonly src: Value;
    readonly dst: Value;
    readonly cell: Value;
    readonly inv: () => Value;
    readonly unitCell: () => Value;
    readonly counitCell: () => Value;
    readonly unitEquiv: () => VOmegaEquiv;
    readonly counitEquiv: () => VOmegaEquiv;
    readonly prov: VOmegaEquivProv;
}
export type VLaxFunProv = {
    readonly kind: 'lf-neutral';
    readonly ne: VNeutral;
} | {
    readonly kind: 'lf-promote';
    readonly fmode: LaxFunMode;
    readonly srcMode: 'strict-vfun' | LaxFunMode;
    readonly innerStrict?: VFun;
    readonly innerLax?: VLaxFun;
} | {
    readonly kind: 'lf-id';
    readonly fmode: LaxFunMode;
    readonly cat: VCat;
} | {
    readonly kind: 'lf-comp';
    readonly fmode: LaxFunMode;
    readonly a: VCat;
    readonly b: VCat;
    readonly c: VCat;
    readonly second: VLaxFun;
    readonly first: VLaxFun;
} | {
    readonly kind: 'lf-mk';
    readonly fmode: LaxFunMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly map0: Value;
    readonly map1Fun: Value;
    readonly unitor: Value;
    readonly compositor: Value;
    readonly codHom2IsSet: Value;
    readonly lawsProof: Value;
    readonly unitorInv: Value;
    readonly compositorInv: Value;
} | {
    readonly kind: 'lf-diag-gray';
    readonly dom: VCat;
    readonly cod: VCat;
    readonly grayFun: VFun;
} | {
    readonly kind: 'lf-cayley';
    readonly level: number;
    readonly cat: VCat;
    readonly basepoint: Value;
} | {
    readonly kind: 'lf-dec-fst';
    readonly dir: DecDir;
    readonly ambient: VCat;
    readonly anchor: Value;
} | {
    readonly kind: 'lf-dec-lift';
    readonly dir: DecDir;
    readonly fmode: LaxFunMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly innerFun: VLaxFun;
    readonly anchor: Value;
} | {
    readonly kind: 'lf-weak-path';
    readonly wpKind: 'map' | 'to-strict' | 'from-strict' | 'core-incl' | 'transfer-embed';
    readonly domGrpd: VGrpd;
    readonly codGrpd: VGrpd;
    readonly fnVal: Value;
    readonly targetCat: VCat;
};
/** Unary non-strict `ω`-functor (`v2.7.0`, conservative intensional provenance). */
export interface VLaxFun {
    readonly tag: 'v-lax-fun';
    readonly fmode: LaxFunMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly atObj: (x: Value) => Value;
    readonly atHom1: (x: Value, y: Value, f: Value) => Value;
    readonly atHom2: (x: Value, y: Value, f0: Value, f1: Value, beta: Value) => Value;
    readonly unitor: (x: Value) => Value;
    readonly compositor: (x: Value, y: Value, z: Value, g: Value, f: Value) => Value;
    readonly unitorEquiv?: (x: Value) => VOmegaEquiv;
    readonly compositorEquiv?: (x: Value, y: Value, z: Value, g: Value, f: Value) => VOmegaEquiv;
    /** Optional strict local Hom functor `Hom_dom(x, y) -> Hom_cod(F x, F y)` across all higher ω-dimensions. */
    readonly atLocalHom?: (x: Value, y: Value) => VFun;
    /** Optional lax compositor naturality 3-cell `F_2(g ▷ β) ∘ μ_{g, f0} ⇒ μ_{g, f1} ∘ (F_1 g ▷ F_2 β)` in `Hom_cod(F x, F z)`. */
    readonly compositorNatRight?: (x: Value, y: Value, z: Value, g: Value, f0: Value, f1: Value, beta: Value) => Value;
    /** Optional oplax compositor naturality 3-cell `(F_2 β ◁ F_1 f) ∘ δ_{g0, f} ⇒ δ_{g1, f} ∘ F_2(β ◁ f)` in `Hom_cod(F x, F z)`. */
    readonly compositorNatLeft?: (x: Value, y: Value, z: Value, g0: Value, g1: Value, beta: Value, f: Value) => Value;
    readonly prov: VLaxFunProv;
}
export type VNeutral = {
    readonly tag: 'n-obj-var';
    readonly level: number;
    readonly name: string;
    readonly ty: VGrpd;
} | {
    readonly tag: 'n-fun-var';
    readonly level: number;
    readonly name: string;
    readonly cat: VCat;
} | {
    readonly tag: 'n-global-opaque';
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
    readonly tag: 'n-fapp0';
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
    readonly tag: 'n-tlaxity-atom';
    readonly transfNe: VNeutral;
    readonly mode: NonCartTransfMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly srcObj: Value;
    readonly dstObj: Value;
    readonly atom: VCellAtom;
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
    readonly tag: 'n-walking-arrow-ind-laxity';
    readonly mode: NonCartTransfMode;
    readonly cod: VCat;
    readonly srcFun: VFun;
    readonly dstFun: VFun;
    readonly zeroCell: Value;
    readonly oneCell: Value;
    readonly segCell: Value;
    readonly srcObj: Value;
    readonly dstObj: Value;
    readonly atomNe: VNeutral;
} | {
    readonly tag: 'n-walking-ind-fibre';
    readonly srcFam: VFun;
    readonly dstFam: VFun;
    readonly baseFun: VFun;
    readonly loopCoherence: VTransf;
    readonly objNe: VNeutral;
} | {
    readonly tag: 'n-walking-ind-laxity';
    readonly srcFam: VFun;
    readonly dstFam: VFun;
    readonly baseFun: VFun;
    readonly loopCoherence: VTransf;
    readonly srcObj: Value;
    readonly dstObj: Value;
    readonly atomNe: VNeutral;
} | {
    readonly tag: 'n-whisker';
    readonly side: 'post' | 'pre';
    readonly cat: VCat;
    readonly a: Value;
    readonly b: Value;
    readonly c: Value;
    readonly arrow: Value;
    readonly h0: Value;
    readonly h1: Value;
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
    readonly nameHint: string;
    readonly motiveLevel: number;
    readonly motive: (x: Value) => VGrpd;
    readonly baseCase: Value;
    readonly loopCase: Value;
    readonly scrutinee: VNeutral;
} | {
    readonly tag: 'n-circle-ind-loop-beta';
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
    readonly tag: 'n-omega-equiv-proj';
    readonly field: 'inv' | 'unit-cell' | 'counit-cell' | 'unit-equiv' | 'counit-equiv' | 'sym';
    readonly cat: VCat;
    readonly src: Value;
    readonly dst: Value;
    readonly cell: Value;
    readonly equivNe: VNeutral;
} | {
    readonly tag: 'n-lfapp';
    readonly stage: 'obj' | 'hom1' | 'hom2' | 'unitor' | 'compositor' | 'unitor-equiv' | 'compositor-equiv';
    readonly fmode: LaxFunMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly funNe: VNeutral;
    readonly args: readonly Value[];
} | {
    readonly tag: 'n-dec-hom-fib';
    readonly op: 'id' | 'comp' | 'assoc' | 'lunitor' | 'runitor' | 'whisker-post' | 'whisker-pre';
    readonly decHomCore: VDecHomCatCore;
    readonly args: readonly Value[];
    readonly higherTrail?: readonly Value[];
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
} | {
    readonly tag: 'n-dec-coh-fib';
    readonly cohKind: 'assoc' | 'lunitor' | 'runitor';
    readonly decCore: VDecCatCore;
    readonly args: readonly Value[];
} | {
    readonly tag: 'n-omega-equiv-derived';
    readonly equiv: VOmegaEquiv;
} | {
    readonly tag: 'n-dec-lift-fib';
    readonly stage: 'hom2' | 'unitor' | 'compositor' | 'unitor-inv' | 'compositor-inv';
    readonly dir: DecDir;
    readonly fmode: LaxFunMode;
    readonly dom: VCat;
    readonly cod: VCat;
    readonly innerFun: VLaxFun;
    readonly anchor: Value;
    readonly args: readonly Value[];
};
export type Value = VGrpd | {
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
} | VCellSpine | VStructHomSpine | VWeakCellVal | VOmegaEquiv | VLaxFun | {
    /**
     * Generic functorial variable image under `Path_map(fn)` (`Path(domGrpd) -> Path(codGrpd)`),
     * enabling exact `O(1)` conversion of functors out of `Path(X)`!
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
    get(key: number | string): Value | undefined;
    has(key: number | string): boolean;
}
/**
 * O(1)-global-sharing NbE evaluation environment: keeps the immutable global
 * valuation map by reference (`0` copying across binders) and copies only local
 * binder entries (`0..10` entries).
 */
export declare class SplitEvalEnv implements EnvLookup {
    readonly globals: ReadonlyMap<string, Value>;
    readonly locals: ReadonlyMap<number, Value>;
    constructor(globals: ReadonlyMap<string, Value>, locals?: ReadonlyMap<number, Value>);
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
