/**
 * Phase SD-5 (`Wave C1`) LCF Globular Weak `(∞, ω)` `CaTT` Pasting Bridge
 * (`endash/src/stdlib/catt_pasting_bridge.ts`).
 *
 * Strictly outside the frozen `22,251 LOC` `v2.5.0` TCB (`0 LOC` TCB delta, `0` axioms):
 *   - Encodes dyadic Batanin trees (`BataninTree`), raw globular contexts (`CattRawCtx`),
 *     and `CaTT` coherence terms (`CattExpr`) into Core `Term`s targeting the `0`-axiom
 *     `WType` definitions in `HigherCategory.CaTTGlobularWeakOmega`;
 *   - Provides `verifyCattCohInKernel` and `verifyForgedCattCohRejectedInKernel` so both
 *     positive LCF coherence certificates and forged/invalid certificates (`NC-43a` iii)
 *     are re-checked directly by the trusted kernel `checkTerm` (`src/check.ts`).
 */
import { Term } from '../ast';
import { GlobalEnv } from '../context';
import { ElabEnv } from '../elab/env';
import { BataninTree, CattExpr, CattRawCtx, CattVarDecl } from '../cas/catt_pasting';
export declare const CATT_VAR_DECL_CORE_TY: Term;
export declare const CATT_RAW_CTX_CORE_TY: Term;
export declare function encodeCattVarDeclTerm(d: CattVarDecl): Term;
export declare function encodeCattRawCtxTerm(ctx: CattRawCtx): Term;
export declare function encodeBataninTreeTerm(tree: BataninTree): Term;
export declare function encodeCattExprListSubTerm(args: readonly CattExpr[]): Term;
export declare function encodeWTypeCattExprTerm(expr: CattExpr): Term;
/**
 * Verifies a `CaTT` expression `expr` in context `ctx` directly inside the trusted kernel
 * `checkTerm` (`src/check.ts`) by checking `refl : isValidCattTerm ctx expr = true`!
 * Fails closed with `EndashTypeError` if `ctx` is not a ps-context, boundaries are not
 * parallel/globular, or `FV` variable fullness is violated (`NC-43a` iii).
 */
export declare function verifyCattExprCertInKernel(globals: GlobalEnv, ctx: CattRawCtx, expr: CattExpr): void;
export declare function installCattPastingBridge(env: ElabEnv): ElabEnv;
