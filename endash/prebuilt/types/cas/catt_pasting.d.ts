/**
 * Browser-Pure Globular Weak `(∞, ω)` Pasting Scheme (`CaTT`) & LCF Witness Engine
 * (`endash/src/cas/catt_pasting.ts`).
 *
 * Strictly outside the frozen `22,251 LOC` `v2.5.0` TCB (`0 LOC` TCB delta, `0` Node built-ins,
 * `0` `src/stdlib/*` imports, `0` `any` casts, `0` postulated axioms):
 *   1. Inductive Dyadic Batanin Pasting Trees (`BataninTree`, Dean–Finster–Markakis–Reutter–Vicary
 *      2024) & Finster–Mimram (2017) `CaTT` Globular Context Compiler
 *      (`suspendPsCtx`, `gluePsCtx0`, `compileBataninTreeToPsCtx`);
 *   2. Decidable Finster–Mimram `Ps`-Stack Context Automaton (`validatePsContext`), Parity
 *      `d`-Source / `d`-Target Boundary Calculator (`psBoundaryVarSet`), Globular Boundary
 *      Evaluator (`cattGlobSrc`, `cattGlobDst`), & Fullness-Enforcing Coherence Checker
 *      (`validateCattCoh`, `validateCattExpr`);
 *   3. Canonical Weak `(∞, ω)` Operations & Genuine Simpson Weak-Unit Coherators
 *      (`buildCattId1`, `buildCattComp1`, `buildCattWeakUnit1`, `buildCattWeakUnitSelf2`,
 *      `buildCattEckmannHiltonWeakUnit3`, `buildCattAssoc1`, `buildCattPentagon3`,
 *      `buildCattVComp2`, `buildCattHComp2`, `buildCattInterchange3`);
 *   4. LCF-Certified `.en` Tactic `by cas_pasting` (`installCattPastingTacticsOnly`), which:
 *      - Synthesizes explicit `WType`-encoded `CattTerm` coherence witnesses for existential goals
 *        `Sigma (w : CattTerm), isValidCattCell Γ d u v w = true` after independent CAS validation;
 *      - Certifies ground pasting, globularity, coherence, and `StrictCat` / `CatLax` realization
 *        equations via explicit Core `refl` witnesses re-checked by `src/check.ts`;
 *      - Fails closed with `EndashElabError('TACTIC_FAILURE', ...)` on non-pasting contexts
 *        (`[NON_PS_CONTEXT]`), non-globular boundaries (`[NON_GLOBULAR_BOUNDARY]`), or non-full
 *        coherence terms that drop context variables (`[NON_FULL_COH_VARS]`).
 */
import { ElabEnv } from '../elab/env';
import { VGrpd } from '../value';
export type BataninTree = {
    readonly tag: 'bt-leaf';
} | {
    readonly tag: 'bt-node';
    readonly suspended: BataninTree;
    readonly tail: BataninTree;
};
export declare const btLeaf: BataninTree;
export declare const btNode: (suspended: BataninTree, tail: BataninTree) => BataninTree;
/**
 * A declaration `(id : ★)` (`dim = 0`) or `(id : srcVar →_{dim-1} dstVar)` (`dim >= 1`)
 * inside a raw globular telescope `CattRawCtx`.
 */
export interface CattVarDecl {
    readonly id: number;
    readonly dim: number;
    readonly srcVar: number;
    readonly dstVar: number;
}
export type CattRawCtx = readonly CattVarDecl[];
export type CattExpr = {
    readonly tag: 'catt-var';
    readonly id: number;
} | {
    readonly tag: 'catt-coh';
    readonly psCtx: CattRawCtx;
    readonly dim: number;
    readonly src: CattExpr;
    readonly dst: CattExpr;
    readonly args: readonly CattExpr[];
};
export declare const cattVarExpr: (id: number) => CattExpr;
export declare const cattCohExpr: (psCtx: CattRawCtx, dim: number, src: CattExpr, dst: CattExpr, args: readonly CattExpr[]) => CattExpr;
export type CattErrorCode = 'NON_PS_CONTEXT' | 'NON_GLOBULAR_BOUNDARY' | 'NON_FULL_COH_VARS' | 'ILL_TYPED_CATT_TERM';
export type CattValidationResult = {
    readonly ok: true;
} | {
    readonly ok: false;
    readonly errorCode: CattErrorCode;
    readonly reason: string;
};
export declare const PS_CTX_POINT: CattRawCtx;
/**
 * Formal suspension `Σ(ctx)`: prepends fresh 0-cells `(0 : ★)` and `(1 : ★)` and shifts every
 * declaration `v` of `ctx` up by `+1` dimension (`id -> id + 2`), turning 0-cells of `ctx` into
 * 1-cells `0 →_0 1`.
 */
export declare function suspendPsCtx(ctx: CattRawCtx): CattRawCtx;
/**
 * Returns the terminal 0-cell variable ID `∂⁺_0(ctx)` of a non-empty context `ctx`
 * (the unique 0-cell variable that is not the source of any 1-cell, or the last 0-cell).
 */
export declare function psTarget0Var(ctx: CattRawCtx): number;
/**
 * Horizontal `0`-gluing `left ⋈₀ right`: identifies variable `0` (`∂⁻_0(right)`) of `right`
 * with `∂⁺_0(left)` and shifts remaining variable IDs of `right` by `left.length - 1`.
 */
export declare function gluePsCtx0(left: CattRawCtx, right: CattRawCtx): CattRawCtx;
/**
 * Compiles any dyadic Batanin tree `T` into its Finster–Mimram pasting context `Γ(T)` via
 * `Γ(leaf) = (x₀ : ★)` and `Γ(node(L, R)) = Σ(Γ(L)) ⋈₀ Γ(R)` (Dean et al. 2024).
 */
export declare function compileBataninTreeToPsCtx(tree: BataninTree): CattRawCtx;
/**
 * Decides whether `ctx` is a valid Finster–Mimram pasting-scheme context (`IsPsContext`)
 * via the deterministic right-boundary `Ps`-stack automaton:
 *   - Must begin with `(0 : ★)` (initial stack `[0]`) and have odd length `1 + 2k`;
 *   - Each subsequent pair `(y, c)` at dimension `r = y.dim` (`0 <= r < stack.length`) must:
 *     1. Have sequential IDs `y.id === idx` and `c.id === idx + 1`;
 *     2. Truncate the active boundary stack to `[v_0, ..., v_r]`;
 *     3. If `r === 0`, declare `(y : ★)` (`y.srcVar === y.id && y.dstVar === y.id`);
 *        if `r > 0`, match the exact globular boundary of `v_r`
 *        (`y.srcVar === decl(v_r).srcVar && y.dstVar === decl(v_r).dstVar`);
 *     4. Declare `c` of dimension `r + 1` from `v_r` to `y` (`c.srcVar === v_r && c.dstVar === y.id`),
 *        producing the updated active stack `[v_0, ..., v_{r-1}, y.id, c.id]`.
 */
export declare function validatePsContext(ctx: CattRawCtx): CattValidationResult;
export declare function psMaxDim(ctx: CattRawCtx): number;
/**
 * Computes the `d`-source (`pol = '-'`) or `d`-target (`pol = '+'`) boundary variable ID set
 * `∂^±_d(ctx)` of a pasting context `ctx`:
 *   - All variables of dimension `< d`; plus
 *   - Variables `v` of dimension `=== d` that do not appear as the target (`pol = '-'`)
 *     or source (`pol = '+'`) of any `(d + 1)`-cell in `ctx`.
 */
export declare function psBoundaryVarSet(ctx: CattRawCtx, d: number, pol: '-' | '+'): ReadonlySet<number>;
export declare function cattSubstExpr(args: readonly CattExpr[], expr: CattExpr): CattExpr;
export declare function cattIdSub(ctx: CattRawCtx): readonly CattExpr[];
/**
 * Collects all context variable IDs occurring heritably in `expr` AND in the globular boundary
 * types of variables mentioned by `expr` (`FV_Γ(expr)` in Finster–Mimram 2017).
 */
export declare function cattFullFreeVarSet(ctx: CattRawCtx, expr: CattExpr): ReadonlySet<number>;
export declare function cattExprDim(ctx: CattRawCtx, expr: CattExpr): number | null;
export declare function cattGlobSrc(ctx: CattRawCtx, expr: CattExpr): CattExpr;
export declare function cattGlobDst(ctx: CattRawCtx, expr: CattExpr): CattExpr;
export declare function cattExprEq(a: CattExpr, b: CattExpr): boolean;
/**
 * Validates a Finster–Mimram coherence formation `coh(psCtx : src →_dim dst)` enforcing:
 *   1. `validatePsContext(psCtx)` (`[NON_PS_CONTEXT]`);
 *   2. Recursive validity and exact dimension `dim` of `src` and `dst`;
 *   3. Globular parallelism (`dim >= 1 => globSrc(src) = globSrc(dst) && globDst(src) = globDst(dst)`,
 *      `[NON_GLOBULAR_BOUNDARY]`);
 *   4. Variable fullness (`[NON_FULL_COH_VARS]`):
 *      - Unbiased algebraic composition (`maxDim(psCtx) === dim + 1`):
 *        `FV(src) === ∂⁻_dim(psCtx)` and `FV(dst) === ∂⁺_dim(psCtx)`;
 *      - Coherator / weak unit / associator / pentagon / interchange (`maxDim(psCtx) <= dim`):
 *        `FV(src) ∪ FV(dst) === Vars(psCtx)`.
 */
export declare function validateCattCoh(psCtx: CattRawCtx, dim: number, src: CattExpr, dst: CattExpr): CattValidationResult;
export declare function validateCattExpr(ctx: CattRawCtx, expr: CattExpr): CattValidationResult;
export declare const BT_POINT: BataninTree;
export declare const BT_ARROW: BataninTree;
export declare const BT_COMP1: BataninTree;
export declare const BT_CHAIN3: BataninTree;
export declare const BT_CHAIN4: BataninTree;
export declare const BT_GLOBE2: BataninTree;
export declare const BT_VCOMP2: BataninTree;
export declare const BT_HCOMP2: BataninTree;
export declare const BT_MIDDLE_FOUR2: BataninTree;
export declare const PS_CTX_ARROW: CattRawCtx;
export declare const PS_CTX_COMP1: CattRawCtx;
export declare const PS_CTX_CHAIN3: CattRawCtx;
export declare const PS_CTX_CHAIN4: CattRawCtx;
export declare const PS_CTX_GLOBE2: CattRawCtx;
export declare const PS_CTX_VCOMP2: CattRawCtx;
export declare const PS_CTX_HCOMP2: CattRawCtx;
export declare const PS_CTX_MIDDLE_FOUR2: CattRawCtx;
/** Weak 1-identity `id_1(x) : x →_0 x` (`coh((x₀ : ★) : x₀ →_0 x₀)[x]`). */
export declare function buildCattId1(x: CattExpr): CattExpr;
/** Weak 2-identity `id_2(x, y, f) : f ⇒_1 f` (`coh((x₀ →[f] x₁) : f →_1 f)[x, y, f]`). */
export declare function buildCattId2(x: CattExpr, y: CattExpr, f: CattExpr): CattExpr;
/** Binary 1-composition `comp_1(g, f) : x →_0 z` for `f : x → y` and `g : y → z`. */
export declare function buildCattComp1(x: CattExpr, y: CattExpr, f: CattExpr, z: CattExpr, g: CattExpr): CattExpr;
/** Vertical 2-composition `vcomp_2(β, α) : f₀ ⇒_1 f₂` for `α : f₀ ⇒ f₁`, `β : f₁ ⇒ f₂`. */
export declare function buildCattVComp2(x: CattExpr, y: CattExpr, f0: CattExpr, f1: CattExpr, alpha: CattExpr, f2: CattExpr, beta: CattExpr): CattExpr;
/** Horizontal 2-composition `hcomp_2(β, α) : comp_1(g₀, f₀) ⇒_1 comp_1(g₁, f₁)`. */
export declare function buildCattHComp2(x: CattExpr, y: CattExpr, f0: CattExpr, f1: CattExpr, alpha: CattExpr, z: CattExpr, g0: CattExpr, g1: CattExpr, beta: CattExpr): CattExpr;
/** Genuine Simpson weak self-unitor `weakUnit1(x) : comp_1(id_1(x), id_1(x)) ⇒_1 id_1(x)`. */
export declare function buildCattWeakUnit1(x: CattExpr): CattExpr;
/** Weak associator `assoc_1(f, g, h) : comp_1(h, comp_1(g, f)) ⇒_1 comp_1(comp_1(h, g), f)`. */
export declare function buildCattAssoc1(x0: CattExpr, x1: CattExpr, f: CattExpr, x2: CattExpr, g: CattExpr, x3: CattExpr, h: CattExpr): CattExpr;
/**
 * 3-cell weak-unit self-coherator `weakUnitSelf2(x)` comparing the two canonical 2-cells
 * `((id_1(x) ∘ id_1(x)) ∘ id_1(x)) ⇒_1 id_1(x)` (whiskering left vs. reassociating right).
 */
export declare function buildCattWeakUnitSelf2(x: CattExpr): CattExpr;
/**
 * 3-cell Eckmann–Hilton weak-unit interchange coherator `eckmannHiltonWeakUnit3(x)` comparing
 * `vcomp_2(wu, hcomp_2(wu, wu))` against `hcomp_2(wu, id_2) ; wu` on `(id ∘ id) ∘ (id ∘ id) ⇒ id`.
 */
export declare function buildCattEckmannHiltonWeakUnit3(x: CattExpr): CattExpr;
/** Mac Lane 3-cell pentagon coherator `pentagon_3(f, g, h, k)` in `PS_CTX_CHAIN4`. */
export declare function buildCattPentagon3(x0: CattExpr, x1: CattExpr, f: CattExpr, x2: CattExpr, g: CattExpr, x3: CattExpr, h: CattExpr, x4: CattExpr, k: CattExpr): CattExpr;
/** 3-cell middle-four interchange coherator `interchange_3` in `PS_CTX_MIDDLE_FOUR2`. */
export declare function buildCattInterchange3(x0: CattExpr, x1: CattExpr, f0: CattExpr, f1: CattExpr, a0: CattExpr, f2: CattExpr, a1: CattExpr, x2: CattExpr, g0: CattExpr, g1: CattExpr, b0: CattExpr, g2: CattExpr, b1: CattExpr): CattExpr;
export declare function installCattPastingTacticsOnly(env: ElabEnv): ElabEnv;
export type { VGrpd };
