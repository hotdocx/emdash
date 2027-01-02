/**
 * Canonical MLTT Equivalence, Truncation, and Categorical Discreteness Types
 * shared between `WalkingIsOneCat` typing/evaluation and `src/stdlib/equiv.ts`.
 *
 * Notice that NONE of `QuasiInverse`, `InverseData`, `IsSetGrpd`, `IsDiscreteCat`, or
 * `IsNCat` requires a special kernel type former: all five are pure `SigmaGrpd` /
 * `PiGrpd` / `EqGrpd` / `Nat` definitions!
 */
import { VCat, VFun, VGrpd, VPathOperations, Value } from './value';
/**
 * `QuasiInverse(A, B, f)` :=
 *   `Sigma (g : B -> A), (Pi (x : A), g(f(x)) =_A x) x (Pi (y : B), f(g(y)) =_B y)`
 */
export declare function quasiInverseSemanticType(A: VGrpd, B: VGrpd, f: Value): VGrpd;
/** `InverseData(A, B)` := `Sigma (f : A -> B), QuasiInverse(A, B, f)` */
export declare function inverseDataSemanticType(A: VGrpd, B: VGrpd): VGrpd;
/**
 * `IsTruncFromProp(deg, A)` (`deg : Nat` indexing HoTT `(deg - 1)`-truncation):
 *   - `deg = 0` (`-1`-truncation): `IsProp(A) := Pi (x y : A), x =_A y`
 *   - `deg = d + 1` (`d`-truncation): `Pi (x y : A), IsTruncFromProp(d, x =_A y)`
 * Computed via `n-nat-elim` over `Grpd(u) -> Grpd(u)` so closed `deg = 0, 1, 2` reduce
 * definitionally to `IsProp`, `IsSetGrpd`, and `IsGroupoidGrpd`, while neutral `deg : Nat`
 * matches `Init.Prelude.IsTruncFromProp` definitionally by `refl`!
 */
export declare function isTruncFromPropSemanticType(rawDeg: Value, A: VGrpd): VGrpd;
/** `IsSetGrpd(A)` := `Pi (x y : A) (p q : x =_A y), p =_{x=y} q` */
export declare function isSetGrpdSemanticType(A: VGrpd): VGrpd;
/** `IsGroupoidGrpd(A)` := `Pi (x y : A), IsSetGrpd(x =_A y)` (HoTT 1-type truncation) */
export declare function isGroupoidGrpdSemanticType(A: VGrpd): VGrpd;
/**
 * `IsGroupoidalCat1(C)` :=
 *   `Pi (x y : Obj C), QuasiInverse(x =_{Obj C} y, Obj(Hom_C(x, y)), p |-> J(p, id_x))`
 */
export declare function isGroupoidalCatSemanticType(C: VCat, paths: VPathOperations): VGrpd;
/** `IsDiscreteCat(C)` := `IsSetGrpd(Obj C) x IsGroupoidalCat1(C)` */
export declare function isDiscreteCatSemanticType(C: VCat, paths: VPathOperations): VGrpd;
/**
 * `IsNCat(n, C)` defined recursively on `n`:
 *   `IsNCat(0, C) = IsDiscreteCat(C)`
 *   `IsNCat(n+1, C) = Pi (x y : Obj C), IsNCat(n, Hom_C(x, y))`
 */
export declare function isNCatSemanticType(n: number, C: VCat, paths: VPathOperations): VGrpd;
/** Extract `hom_to_path : Obj(Hom_C(x, y)) -> (x =_{Obj C} y)` from `disc : IsDiscreteCat(C)`. */
export declare function extractHomToPathVal(C: VCat, disc: Value, x: Value, y: Value, alpha: Value): Value;
export declare function mkWalkingIsOneCatVal(walkingEndCat: VCat, paths: VPathOperations): Value;
export declare function mkWalkingArrowIsOneCatVal(walkingArrowCat: VCat, paths: VPathOperations): Value;
/** `IsPropGrpd(P)` := `Pi (p : P) (q : P), p =_P q`. */
export declare function isPropGrpdSemanticType(P: VGrpd): VGrpd;
/**
 * `Sieve(K, U)` :=
 *   `Sigma (R0 : Pi (V : Obj K), Hom_K(V, U) -> Grpd 0),`
 *   `  (Pi (V : Obj K) (f : Hom_K(V, U)), IsPropGrpd(R0 V f)) x`
 *   `  (Pi (V W : Obj K) (f : Hom_K(V, U)) (g : Hom_K(W, V)), R0 V f -> R0 W (f o_K g))`
 */
export declare function sieveSemanticType(site: VCat, U: Value): VGrpd;
/** Pullback sieve `p^* R : Sieve(K, V)` along `p : Hom_K(V, U0)` (`(id_U)^* R ≡ R` by `refl`!). */
export declare function pullbackSieveVal(site: VCat, U0: Value, V: Value, p: Value, R: Value): Value;
/**
 * `SiteCovData(K)` :=
 *   `Sigma (isCov : Pi (U : Obj K), Sieve(K, U) -> Grpd 0),`
 *   `  Pi (U V : Obj K) (p : Hom_K(V, U)) (R : Sieve(K, U)), isCov U R -> isCov V (p^* R)`
 */
export declare function siteCovDataSemanticType(site: VCat): VGrpd;
export declare function evalIsCovAt(site: VCat, covVal: Value, U: Value, R: Value): VGrpd;
export declare function evalPullbackCovProof(site: VCat, covVal: Value, U0: Value, V: Value, p: Value, R: Value, c: Value): Value;
export declare function evalPshRestr(F: VFun, U: Value, V: Value, f: Value, x: Value): Value;
/** `Match_F(U, R)` for `F : Functor(Op(K), GrpdCat(0))` and `R : Sieve(K, U)`. */
export declare function pshMatchingSemanticType(site: VCat, F: VFun, U: Value, R: Value): VGrpd;
/** Canonical matching family `ρ_{F, U, R}(s) : Match_F(U, R)` induced by `s : F[U]`. */
export declare function pshToMatchVal(site: VCat, F: VFun, U: Value, R: Value, s: Value): Value;
/** Pullback matching family `p^* m : Match_F(V, p^* R)` along `p : Hom_K(V, U0)`. */
export declare function pullbackMatchVal(site: VCat, U0: Value, V: Value, p: Value, R: Value, m: Value): Value;
/** Yoneda-reindexed restriction `(a_J P)[q](s) : (a_J P)[V]` along `q : Hom_K(V, U)`. */
export declare function sheafRestrVal(site: VCat, covVal: Value, pshFun: VFun, U: Value, V: Value, q: Value, rawS: Value): Value;
/** Presheaf functor `sheafifyFunVal(K, cov, P) : Functor(Op(K), GrpdCat(0))`. */
export declare function sheafifyFunVal(site: VCat, covVal: Value, pshFun: VFun): VFun;
export declare function mkSheafGlueVal(site: VCat, covVal: Value, pshFun: VFun, baseObj: Value, targetObj: Value, reindex: Value, sieve: Value, covProof: Value, match: Value): Value;
export declare function sheafPullbackTypeAndVal(site: VCat, covVal: Value, pshFun: VFun, baseObj: Value, targetObj: Value, reindex: Value, sieve: Value, covProof: Value, match: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
export declare function sheafSilentTypeAndVal(site: VCat, covVal: Value, pshFun: VFun, obj: Value, sieve: Value, covProof: Value, sec: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
/** `IsSetPsh(K, Y)` := `Pi (U : Obj K), IsSetGrpd(Y[U])`. */
export declare function isSetPshSemanticType(site: VCat, Y: VFun): VGrpd;
/** `IsSheaf(K, cov, Y)` := `Pi (U : Obj K) (R : Sieve(K, U)), isCov(U, R) -> QuasiInverse(Y[U], Match_Y(U, R), rho)`. */
export declare function isSheafSemanticType(site: VCat, covVal: Value, Y: VFun): VGrpd;
/**
 * `PshHom(K, F, G)` :=
 *   `Sigma (map : Pi (U : Obj K), F[U] -> G[U]),`
 *   `  Pi (U V : Obj K) (f : Hom_K(V, U)) (x : F[U]), G[f](map U x) =_{G[V]} map V (F[f](x))`
 */
export declare function pshHomSemanticType(site: VCat, F: VFun, G: VFun): VGrpd;
export declare function sheafRecTypeAndVal(site: VCat, covVal: Value, pshFun: VFun, targetPshFun: VFun, targetIsSet: Value, targetIsSheaf: Value, baseHom: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
export declare function groupoidifyLawType(law: 'beta' | 'eta', cat: VCat, targetGrpd: VGrpd): VGrpd;
export declare function groupoidifyLawTypeAndVal(law: 'beta' | 'eta', cat: VCat, targetGrpd: VGrpd, input: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
export declare function groupoidifyRecBetaTypeAndVal(cat: VCat, targetGrpd: VGrpd, fun: VFun, src: Value, dst: Value, arrow: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
export declare function groupoidifyHomotopySignature(cat: VCat, targetGrpd: VGrpd, lhsMap: Value, rhsMap: Value, ptEqVal?: Value): {
    readonly grpC: VGrpd;
    readonly is1GrpdTy: VGrpd;
    readonly mapTy: VGrpd;
    readonly ptEqTy: VGrpd;
    readonly mkEdgeNatTy: (ptEq: Value) => VGrpd;
};
export declare function groupoidifyHomotopyTypeAndVal(cat: VCat, targetGrpd: VGrpd, targetIs1Grpd: Value, lhsMap: Value, rhsMap: Value, ptEq: Value, edgeNat: Value, rawScrutinee: Value): {
    readonly ty: VGrpd;
    readonly val: Value;
};
