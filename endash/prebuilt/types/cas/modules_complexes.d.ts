/**
 * Phase H3 Typed CAS (Part 6): Constructive Freyd Presented Modules `coker(R_M)`,
 * Kernels, Cokernels, Invariant-Factor Homology `H_n`, Direct Connecting Morphism
 * `delta_n`, & General 6-Term Snake `partial` (`endash/src/cas/modules_complexes.ts`).
 *
 * Works uniformly over ANY `EuclideanDomain<T>` (`IntRing` Z, `UnivariatePolyRing(RatField)` Q[x],
 * `UnivariatePolyRing(mkFpField(p))` F_p[x], `RatField` Q, `mkFpField(p)` F_p).
 */
import { SnfCertificate } from './hnf_snf';
import { DenseMatrix } from './matrix';
import { EuclideanDomain } from './rings';
export interface PresentedModule<T> {
    readonly domain: EuclideanDomain<T>;
    readonly freeRank: number;
    /** `freeRank x relCount` relation matrix `R_M`. */
    readonly relations: DenseMatrix<T>;
}
export interface PresentedMorphism<T> {
    readonly domain: EuclideanDomain<T>;
    readonly src: PresentedModule<T>;
    readonly dst: PresentedModule<T>;
    /** `dst.freeRank x src.freeRank` generator map `A`. */
    readonly carrier: DenseMatrix<T>;
    /** `dst.relations.cols x src.relations.cols` witness `W` with `A * R_src = R_dst * W`. */
    readonly relWitness: DenseMatrix<T>;
}
export interface ModuleClassification<T> {
    readonly freeBettiRank: number;
    readonly torsionFactors: readonly T[];
    readonly isZeroModule: boolean;
    readonly snf: SnfCertificate<T>;
}
export declare function mkFreeModule<T>(domain: EuclideanDomain<T>, rank: number): PresentedModule<T>;
export declare function mkPresentedModule<T>(domain: EuclideanDomain<T>, relations: DenseMatrix<T>): PresentedModule<T>;
export declare function mkPresentedMorphism<T>(domain: EuclideanDomain<T>, src: PresentedModule<T>, dst: PresentedModule<T>, carrier: DenseMatrix<T>, explicitRelWitness?: DenseMatrix<T>): PresentedMorphism<T>;
export declare function idPresented<T>(M: PresentedModule<T>): PresentedMorphism<T>;
export declare function zeroPresentedMorphism<T>(src: PresentedModule<T>, dst: PresentedModule<T>): PresentedMorphism<T>;
export declare function composePresented<T>(g: PresentedMorphism<T>, f: PresentedMorphism<T>): PresentedMorphism<T>;
/**
 * Returns witness `H` (`dst.relCount x src.freeRank`) with `f.carrier - g.carrier = R_dst * H`
 * if `f` and `g` represent the same module homomorphism, or `null` otherwise.
 */
export declare function morphismEqWitness<T>(f: PresentedMorphism<T>, g: PresentedMorphism<T>): DenseMatrix<T> | null;
export declare function areMorphismsEqual<T>(f: PresentedMorphism<T>, g: PresentedMorphism<T>): boolean;
export declare function isZeroMorphism<T>(f: PresentedMorphism<T>): boolean;
export declare function classifyPresentedModule<T>(M: PresentedModule<T>): ModuleClassification<T>;
export interface PresentedKernelResult<T> {
    readonly kernel: PresentedModule<T>;
    readonly inclusion: PresentedMorphism<T>;
    /** Lift any `u : T -> src` with `f o u = 0` to `uBar : T -> ker(f)` (`inclusion o uBar = u`). */
    lift(u: PresentedMorphism<T>): PresentedMorphism<T>;
}
export interface PresentedCokernelResult<T> {
    readonly cokernel: PresentedModule<T>;
    readonly projection: PresentedMorphism<T>;
    /** Descend any `v : dst -> T` with `v o f = 0` to `vBar : coker(f) -> T` (`vBar o projection = v`). */
    descend(v: PresentedMorphism<T>): PresentedMorphism<T>;
}
export declare function presentedCokernel<T>(f: PresentedMorphism<T>): PresentedCokernelResult<T>;
export declare function presentedKernel<T>(f: PresentedMorphism<T>): PresentedKernelResult<T>;
/**
 * Exactness test at the middle of `A --f--> B --g--> C`:
 * checks both `g o f = 0` AND `ker(g) subseteq im(f)` (equivalently `H(f, g) == 0`)!
 */
export declare function isExactPair<T>(f: PresentedMorphism<T>, g: PresentedMorphism<T>): boolean;
/**
 * Decide whether `p : B -> C` admits a module section `s : C -> B` with `p o s = id_C`.
 * Returns the explicit `PresentedMorphism<T>` section if split, or `null` if nonsplit!
 */
export declare function findModuleSection<T>(p: PresentedMorphism<T>): PresentedMorphism<T> | null;
export interface BoundedChainComplex<T> {
    readonly domain: EuclideanDomain<T>;
    readonly minDeg: number;
    readonly maxDeg: number;
    readonly objects: ReadonlyMap<number, PresentedModule<T>>;
    /** Differential `d_n : C_n -> C_{n-1}` keyed by source degree `n`. */
    readonly differentials: ReadonlyMap<number, PresentedMorphism<T>>;
}
export interface HomologyResult<T> {
    readonly degree: number;
    readonly cycles: PresentedKernelResult<T>;
    readonly boundaryLift: PresentedMorphism<T>;
    readonly homologyCokernel: PresentedCokernelResult<T>;
    readonly module: PresentedModule<T>;
    readonly classification: ModuleClassification<T>;
}
export declare function mkBoundedChainComplex<T>(domain: EuclideanDomain<T>, minDeg: number, maxDeg: number, objects: ReadonlyMap<number, PresentedModule<T>>, differentials: ReadonlyMap<number, PresentedMorphism<T>>): BoundedChainComplex<T>;
export declare function chainObjectAt<T>(C: BoundedChainComplex<T>, n: number): PresentedModule<T>;
export declare function chainDiffAt<T>(C: BoundedChainComplex<T>, n: number): PresentedMorphism<T>;
export declare function computeHomologyAt<T>(C: BoundedChainComplex<T>, n: number): HomologyResult<T>;
export declare function inducedHomologyMap<T>(chainMapN: PresentedMorphism<T>, chainMapNMinus1: PresentedMorphism<T>, srcH: HomologyResult<T>, dstH: HomologyResult<T>): PresentedMorphism<T>;
export interface LesConnectingWindow<T> {
    readonly degree: number;
    readonly hA_n: HomologyResult<T>;
    readonly hB_n: HomologyResult<T>;
    readonly hD_n: HomologyResult<T>;
    readonly hA_nMinus1: HomologyResult<T>;
    readonly hB_nMinus1: HomologyResult<T>;
    readonly hD_nMinus1: HomologyResult<T>;
    readonly iStar_n: PresentedMorphism<T>;
    readonly pStar_n: PresentedMorphism<T>;
    readonly delta_n: PresentedMorphism<T>;
    readonly iStar_nMinus1: PresentedMorphism<T>;
    readonly pStar_nMinus1: PresentedMorphism<T>;
    /** Exactness verified at `(iStar_n, pStar_n)`, `(pStar_n, delta_n)`, `(delta_n, iStar_nMinus1)`, and `(iStar_nMinus1, pStar_nMinus1)`. */
    readonly exactAtAllFourInteriorPositions: boolean;
}
/**
 * Compute the direct connecting morphism `delta_n : H_n(D) -> H_{n-1}(A)` for a
 * short exact sequence of bounded chain complexes `0 -> A -> B -> D -> 0` WITHOUT
 * assuming any splitting of `p_n`, and verify 6-term window exactness!
 */
export declare function computeLesWindow<T>(A: BoundedChainComplex<T>, B: BoundedChainComplex<T>, D: BoundedChainComplex<T>, iMap: ReadonlyMap<number, PresentedMorphism<T>>, pMap: ReadonlyMap<number, PresentedMorphism<T>>, n: number): LesConnectingWindow<T>;
export interface SnakeDiagramInput<T> {
    /** Top row `A1 --f--> B1 --g--> C1 -> 0` (`g` surjective, exact at `B1`). */
    readonly f: PresentedMorphism<T>;
    readonly g: PresentedMorphism<T>;
    /** Bottom row `0 -> A2 --fPrime--> B2 --gPrime--> C2` (`fPrime` injective, exact at `B2`). */
    readonly fPrime: PresentedMorphism<T>;
    readonly gPrime: PresentedMorphism<T>;
    /** Commuting vertical maps `alpha : A1 -> A2`, `beta : B1 -> B2`, `gamma : C1 -> C2`. */
    readonly alpha: PresentedMorphism<T>;
    readonly beta: PresentedMorphism<T>;
    readonly gamma: PresentedMorphism<T>;
}
export interface SnakeSequenceResult<T> {
    readonly kerAlpha: PresentedKernelResult<T>;
    readonly kerBeta: PresentedKernelResult<T>;
    readonly kerGamma: PresentedKernelResult<T>;
    readonly cokerAlpha: PresentedCokernelResult<T>;
    readonly cokerBeta: PresentedCokernelResult<T>;
    readonly cokerGamma: PresentedCokernelResult<T>;
    readonly kerF: PresentedMorphism<T>;
    readonly kerG: PresentedMorphism<T>;
    /** Snake connecting morphism `partial : ker(gamma) -> coker(alpha)`. */
    readonly snakeDelta: PresentedMorphism<T>;
    readonly cokerFPrime: PresentedMorphism<T>;
    readonly cokerGPrime: PresentedMorphism<T>;
    readonly exactSixTerm: boolean;
}
export declare function computeSnakeSequence<T>(sq: SnakeDiagramInput<T>): SnakeSequenceResult<T>;
