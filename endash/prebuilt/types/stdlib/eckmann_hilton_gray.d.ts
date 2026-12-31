/**
 * Phase H1 Standard Library: Directed Interval `WalkingArrow` (`0 --seg--> 1`),
 * Native Arrow-Diagram Reconstruction (`ArrowDiag`), and Eckmann–Hilton Commutativity
 * vs. the Directed Gray Square Interchanger (`src/stdlib/eckmann_hilton_gray.ts`).
 *
 * Every theorem in this module is checked directly by the `endash` kernel with
 * **zero** axioms (`axiomsUsed.size === 0`).
 */
import { CatTerm, Term } from '../ast';
import { TransfMode } from '../duality';
import { ElabEnv } from '../elab/env';
export declare const walkingArrowObjG: Term;
export declare const homArrow00Cat: CatTerm;
export declare const homArrow01Cat: CatTerm;
export declare const homArrow10Cat: CatTerm;
export declare const homArrow11Cat: CatTerm;
export declare const homArrow00G: Term;
export declare const homArrow01G: Term;
export declare const homArrow10G: Term;
export declare const homArrow11G: Term;
export declare const idWalkingArrowZero: Term;
export declare const idWalkingArrowOne: Term;
/**
 * Contextual displayed functor eliminator `walkingArrowIndFuncd(level, R, D, u0, u1, sigma)`
 * inhabiting `Functord(WalkingArrow, R, D)` := `Transf('lax', WalkingArrow, CatCart(level), R, D)`!
 */
export declare function walkingArrowIndFuncd(level: number, srcFam: Term, dstFam: Term, zeroFun: Term, oneFun: Term, segCoherence: Term): Term;
/**
 * Dependent section eliminator `walkingArrowIndSec(level, D, zeroObj, oneObj, segCell)`
 * inhabiting `Obj(Pi(WalkingArrow, D))`!
 */
export declare function walkingArrowIndSec(level: number, D: Term, zeroObj: Term, oneObj: Term, segCell: Term): Term;
/**
 * `walkingArrowCodeFromOne : Functor(WalkingArrow, CatCart(0))` sending
 * `0 |-> Path(Empty)`, `1 |-> TerminalCat`, and `seg |-> termFun(Path(Empty))`.
 */
export declare const walkingArrowCodeFromOne: Term;
/**
 * `walkingArrowHom10Empty : Obj(Hom(WalkingArrow, 1, 0)) -> Empty`
 * Transporting `tt : Obj(TerminalCat)` along `p : Hom(WalkingArrow, 1, 0)` via
 * `walkingArrowCodeFromOne` lands judgmentally in `Obj(Path(Empty)) === Empty`!
 */
export declare const walkingArrowHom10EmptyTy: Term;
export declare const walkingArrowHom10EmptyProof: Term;
/** `TypeEquiv(Obj(Hom(WalkingArrow, 1, 0)), Empty)` */
export declare const walkingArrowHom10EquivEmptyTy: Term;
export declare const walkingArrowHom10EquivEmptyProof: Term;
/** `walkingArrowZeroNeOne : (WalkingArrow.zero = WalkingArrow.one) -> Empty` */
export declare const walkingArrowZeroNeOneTy: Term;
export declare const walkingArrowZeroNeOneProof: Term;
/** `NC-10a`: `walkingArrowSegNotIso : IsIsoCell(WalkingArrow, 0, 1, seg) -> Empty` */
export declare const walkingArrowSegNotIsoTy: Term;
export declare const walkingArrowSegNotIsoProof: Term;
/**
 * Groupoidification witness `walkingArrowToCircle : Functor(WalkingArrow, Path(Circle))`
 * sending `0 |-> Circle.base`, `1 |-> Circle.base`, and `seg |-> Circle.loop` (which IS invertible!).
 */
export declare const walkingArrowToCircleFun: Term;
/**
 * `walkingArrowCodeFromZero : Functor(WalkingArrow, CatCart(0))` := `Const(TerminalCat)`.
 * Paired with `walkingArrowDecodeFromZero : Functord(WalkingArrow, Const(1), Rep(0))`,
 * proves uniqueness of both `Hom(0, 0)` and `Hom(0, 1)`!
 */
export declare const walkingArrowRepZero: Term;
export declare const walkingArrowConstTermFam: Term;
export declare const walkingArrowDecodeFromZero: Term;
/**
 * Directed normalization 2-cell `walkingArrowNormFromZero(x, p)` in `Hom(WalkingArrow, 0, x)`
 * from `p` (`p o id_0 === p`) to `decode_0[x](tt)` (`id_0` at `x=0`, `seg` at `x=1`).
 * Evaluates judgmentally to `id` on both closed `id_0` and closed `seg`!
 */
export declare function walkingArrowNormFromZeroCell(x: Term, p: Term): Term;
/** `walkingArrowHom00Unique : Pi (p : Hom(WalkingArrow, 0, 0)), p = id_0` */
export declare const walkingArrowHom00UniqueTy: Term;
export declare const walkingArrowHom00UniqueProof: Term;
/** `walkingArrowHom01Unique : Pi (p : Hom(WalkingArrow, 0, 1)), p = seg` */
export declare const walkingArrowHom01UniqueTy: Term;
export declare const walkingArrowHom01UniqueProof: Term;
/**
 * Self-duality involution `walkingArrowFlipToOp : Functor(WalkingArrow, Op(WalkingArrow))`
 * sending `0 |-> 1`, `1 |-> 0`, and `seg |-> seg^op`.
 */
export declare const walkingArrowFlipToOp: Term;
export declare const walkingArrowFlipFromOp: Term;
/** `walkingArrowHom11Unique : Pi (p : Hom(WalkingArrow, 1, 1)), p = id_1` */
export declare const walkingArrowHom11UniqueTy: Term;
export declare const walkingArrowHom11UniqueProof: Term;
export declare const walkingArrowHom00EquivUnitTy: Term;
export declare const walkingArrowHom00EquivUnitProof: Term;
export declare const walkingArrowHom01EquivUnitTy: Term;
export declare const walkingArrowHom01EquivUnitProof: Term;
export declare const walkingArrowHom11EquivUnitTy: Term;
export declare const walkingArrowHom11EquivUnitProof: Term;
/**
 * Arrow-diagram category `[WalkingArrow, C]_mode`.
 * For `mode = 'oplax'`, this is Chapter 31's native arrow category `D(C) = Functor_oplax(WalkingArrow, C)`,
 * where morphisms from `d : a -> b` to `d' : a' -> b'` are commutative squares `(u : a -> a', v : b -> b')`!
 */
export declare function arrowDiagCat(mode: TransfMode, C: CatTerm): CatTerm;
export declare function oplaxArrowDiagCat(C: CatTerm): CatTerm;
/** Introduce an arrow diagram `arrowIntro(C, a, b, f) : Functor(WalkingArrow, C)`. */
export declare function arrowIntro(C: CatTerm, a: Term, b: Term, f: Term): Term;
export declare function arrowSrc(C: CatTerm, d: Term): Term;
export declare function arrowDst(C: CatTerm, d: Term): Term;
export declare function arrowCell(C: CatTerm, d: Term): Term;
/**
 * Constructive diagram reconstruction transformations (`0` axioms, contrasting `emdash2`'s
 * postulated `one_cat_diagram_reconstruction_iso`!):
 * For ANY `C : StrictCat` (or `GrayCat`) and ANY `d : Functor(WalkingArrow, C)`,
 * builds both `to_d : arrowIntro(C, d[0], d[1], d[seg]) =>_mode d` and
 * `from_d : d =>_mode arrowIntro(C, d[0], d[1], d[seg])` with `id` endpoint components!
 */
export declare function arrowDiagramReconstructTo(mode: 'lax' | 'oplax', C: CatTerm, d: Term): Term;
export declare function arrowDiagramReconstructFrom(mode: 'lax' | 'oplax', C: CatTerm, d: Term): Term;
/**
 * Judgmental arrow introduction/evaluation beta & reconstruction endpoint theorem (proved by `refl`!):
 * For all `C : StrictCat 0`, `a b : Obj C`, `f : Hom_C(a, b)`, and `d : Functor(WalkingArrow, C)`:
 * - `arrowCell(C, arrowIntro(C, a, b, f)) = f` by `refl`, AND
 * - `(arrowDiagramReconstructFrom(d) o arrowDiagramReconstructTo(d))[0] = id_{d[0]}` by `refl`, AND
 * - `(arrowDiagramReconstructFrom(d) o arrowDiagramReconstructTo(d))[1] = id_{d[1]}` by `refl`!
 */
export declare const arrowIntroCellBetaTy: Term;
export declare const arrowIntroCellBetaProof: Term;
export declare const arrowDiagramReconstructRoundtripZeroTy: Term;
export declare const arrowDiagramReconstructRoundtripZeroProof: Term;
/**
 * **Eckmann–Hilton Theorem on HoTT 2-Loops `Ω²(X, x0)` (`Grpd 0`)**:
 *   `Π (X : Grpd 0) (x0 : X) (p q : refl(x0) = refl(x0)), eqTrans p q = eqTrans q p`
 *
 * Exploits `endash`'s flat associative path spines (`refl ∙ u === u` and `u ∙ refl === u`
 * judgmentally!) so both left and right whiskering at `refl(x0)` reduce judgmentally
 * to `ap id`, giving a crisp 2-`eqJ` proof with `0` axioms!
 */
export declare const grpdEckmannHiltonTy: Term;
export declare const grpdEckmannHiltonProof: Term;
/**
 * **Judgmental Middle-Four Interchange in ANY `C : StrictCat 0`** (proved literally by `refl`!):
 * For `H1 := Hom_C(x, x)` and `horiz(beta, alpha) := compProdFun(H1)[(alpha, beta)]`:
 *   `horiz(beta2, alpha2) o horiz(beta1, alpha1) === horiz(beta2 o beta1, alpha2 o alpha1)`!
 */
export declare const strictCatMiddleFourInterchangeTy: Term;
export declare const strictCatMiddleFourInterchangeProof: Term;
/**
 * **Judgmental (`refl`) Middle-Four Interchange on Concrete Strict Transformations in `CatCart(0)`**:
 * On concrete strict transformations (such as `constTransf(seg)` and `idTransf` on `WalkingArrow`),
 * `(beta2 * alpha2) o (beta1 * alpha1)` and `(beta2 o beta1) * (alpha2 o alpha1)` convert **judgmentally** (`refl`!)!
 */
export declare const catCartMiddleFourInterchangeReflTy: Term;
export declare const catCartMiddleFourInterchangeReflProof: Term;
/**
 * **1-Token Pointwise Eckmann–Hilton in `CatCart(0)`**:
 * For ANY `A : StrictCat 0` and ANY two strict natural endomorphisms
 * `alpha, beta : Transf('cart', A, A, id_A, id_A)`, at every `x : Obj A`,
 *   `(beta o_v alpha)[x] = (alpha o_v beta)[x]`
 * is witnessed in a single kernel primitive token by `strictNatEq(A, A, id_A, id_A, alpha, x, x, beta[x])`!
 */
export declare const catCartEckmannHiltonPointwiseTy: Term;
export declare const catCartEckmannHiltonPointwiseProof: Term;
/**
 * **Directed Gray Square Interchanger in `CatLax`** (contrasting `StrictCat` Eckmann–Hilton!):
 * Given `alpha : Transf('lax', A, B, F0, F1)` and `beta : Transf('lax', B, C, G0, G1)`,
 * the two horizontal whiskering composites in `Functor_cat('lax', A, C)` are:
 * - `grayWhiskerPath1 := (G1 ◁ alpha) o_v (beta ▷ F0)` (`x |-> G1[alpha_x] o beta_{F0[x]}`), and
 * - `grayWhiskerPath2 := (beta ▷ F1) o_v (G0 ◁ alpha)` (`x |-> beta_{F1[x]} o G0[alpha_x]`).
 *
 * At every `x : Obj A`, `tlaxity('lax', B, C, G0, G1, beta, F0[x], F1[x])[alpha_x]` provides the
 * **directed Gray interchanger 2-cell** `grayInterchangerAtObj` from `Path1[x]` to `Path2[x]`!
 */
export declare function grayWhiskerPath1(A: CatTerm, B: CatTerm, C: CatTerm, F0: Term, F1: Term, G0: Term, G1: Term, alpha: Term, beta: Term): Term;
export declare function grayWhiskerPath2(A: CatTerm, B: CatTerm, C: CatTerm, F0: Term, F1: Term, G0: Term, G1: Term, alpha: Term, beta: Term): Term;
export declare function grayInterchangerAtObj(A: CatTerm, B: CatTerm, C: CatTerm, F0: Term, F1: Term, G0: Term, G1: Term, alpha: Term, beta: Term, x: Term): Term;
export declare const grayExF0: Term;
export declare const grayExF1: Term;
export declare const grayExAlpha: Term;
export declare const grayExG0: Term;
export declare const grayExG1: Term;
export declare const grayExBeta: Term;
export declare const grayExPath1: Term;
export declare const grayExPath2: Term;
export declare const grayExInterchangerCell: Term;
/**
 * Positive Gray Interchanger Computation Theorem (proved by `refl`!):
 * Evaluating `grayExInterchangerCell` at `tt : Obj(1)` yields `walkingArrowSeg : 0 -> 1` judgmentally!
 */
export declare const grayExInterchangerEvalEqSegTy: Term;
export declare const grayExInterchangerEvalEqSegProof: Term;
/**
 * **Gray Interchanger Non-Collapse Theorem (`NC-10a` — `grayExPath1 ≠ grayExPath2`)**:
 * Unlike `StrictCat` (where middle-four interchange equates both horizontal whiskering orders),
 * in `CatLax` `grayExPath1 = grayExPath2` implies `0 = 1` in `Obj(WalkingArrow)` -> `Empty`!
 */
export declare const grayExWhiskeringNeTy: Term;
export declare const grayExWhiskeringNeProof: Term;
export declare function installWalkingArrowAndEckmannHilton(env: ElabEnv): ElabEnv;
