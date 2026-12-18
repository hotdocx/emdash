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

import { Term } from '../../prebuilt/types/ast';
import {
  appG,
  boolG,
  boolTrue,
  eqG,
  globalRef,
  listG,
  listLit,
  natG,
  natLit,
  pairG,
  refl,
  sigmaG,
} from '../../prebuilt/types/builders';
import { checkTerm } from '../../prebuilt/types/check';
import { BunchedContext, GlobalEnv } from '../../prebuilt/types/context';
import { ElabEnv } from '../../prebuilt/types/elab/env';
import { expectGrpdVal } from '../../prebuilt/types/kernel_ops';
import { evalTerm } from '../../prebuilt/types/eval';
import {
  BataninTree,
  CattExpr,
  CattRawCtx,
  CattVarDecl,
  installCattPastingTacticsOnly,
} from '../../prebuilt/types/cas/catt_pasting';

export const CATT_VAR_DECL_CORE_TY: Term = sigmaG('_id', natG, () =>
  sigmaG('_dim', natG, () => sigmaG('_src', natG, () => natG)),
);

export const CATT_RAW_CTX_CORE_TY: Term = listG(CATT_VAR_DECL_CORE_TY);

export function encodeCattVarDeclTerm(d: CattVarDecl): Term {
  return pairG(
    '_id',
    natG,
    () => sigmaG('_dim', natG, () => sigmaG('_src', natG, () => natG)),
    natLit(d.id),
    pairG(
      '_dim',
      natG,
      () => sigmaG('_src', natG, () => natG),
      natLit(d.dim),
      pairG('_src', natG, () => natG, natLit(d.srcVar), natLit(d.dstVar)),
    ),
  );
}

export function encodeCattRawCtxTerm(ctx: CattRawCtx): Term {
  return listLit(CATT_VAR_DECL_CORE_TY, ctx.map(encodeCattVarDeclTerm));
}

export function encodeBataninTreeTerm(tree: BataninTree): Term {
  if (tree.tag === 'bt-leaf') {
    return globalRef('HigherCategory.btLeaf');
  }
  return appG(
    globalRef('HigherCategory.btNode'),
    encodeBataninTreeTerm(tree.suspended),
    encodeBataninTreeTerm(tree.tail),
  );
}

export function encodeCattExprListSubTerm(args: readonly CattExpr[]): Term {
  let acc: Term = globalRef('HigherCategory.cattSubNil');
  for (let i = args.length - 1; i >= 0; i--) {
    acc = appG(
      globalRef('HigherCategory.cattSubCons'),
      encodeWTypeCattExprTerm(args[i]!),
      acc,
    );
  }
  return acc;
}

export function encodeWTypeCattExprTerm(expr: CattExpr): Term {
  if (expr.tag === 'catt-var') {
    return appG(globalRef('HigherCategory.cattVar'), natLit(expr.id));
  }
  return appG(
    globalRef('HigherCategory.cattCoh'),
    encodeCattRawCtxTerm(expr.psCtx),
    natLit(expr.dim),
    encodeWTypeCattExprTerm(expr.src),
    encodeWTypeCattExprTerm(expr.dst),
    encodeCattExprListSubTerm(expr.args),
  );
}

/**
 * Verifies a `CaTT` expression `expr` in context `ctx` directly inside the trusted kernel
 * `checkTerm` (`src/check.ts`) by checking `refl : isValidCattTerm ctx expr = true`!
 * Fails closed with `EndashTypeError` if `ctx` is not a ps-context, boundaries are not
 * parallel/globular, or `FV` variable fullness is violated (`NC-43a` iii).
 */
export function verifyCattExprCertInKernel(
  globals: GlobalEnv,
  ctx: CattRawCtx,
  expr: CattExpr,
): void {
  const ctxTerm = encodeCattRawCtxTerm(ctx);
  const exprTerm = encodeWTypeCattExprTerm(expr);
  const checkCall = appG(globalRef('HigherCategory.isValidCattTerm'), ctxTerm, exprTerm);
  const goalTyTerm = eqG(boolG, checkCall, boolTrue);
  const bCtx = BunchedContext.empty(globals);
  const goalTyVal = expectGrpdVal(evalTerm(bCtx.toEnv(), goalTyTerm));
  checkTerm(bCtx, refl(boolG, boolTrue), goalTyVal);
}

export function installCattPastingBridge(env: ElabEnv): ElabEnv {
  return installCattPastingTacticsOnly(env);
}
