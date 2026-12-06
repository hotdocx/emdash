/**
 * Browser-Pure LCF Higher Computability, Partial Combinatory Algebra, Transducer Trace,
 * & Realizability Witness Engine (`endash/src/cas/computability_realizability.ts`).
 *
 * Strictly outside the frozen `19,346 LOC` TCB (`0 LOC` TCB delta, `0` Node built-ins,
 * `0` `src/stdlib/*` imports, `0` `any` casts, `0` postulated axioms):
 *   1. Untrusted Combinatory / Kleene SKI+Nat Evaluator & Bracket Abstraction Compiler
 *      (`CombExpr`, `evalCombWithFuel`, `compileLambdaToSk`, `encodeCombCode`, `decodeCombCode`);
 *   2. Untrusted Mealy Finite-State Transducer & Bounded 1-Tape / Register Machine Simulator
 *      (`MealyRule`, `simulateMealyTransducer`, `TapeRule`, `simulateBoundedTapeMachine`);
 *   3. Three LCF-Certified `.en` Proof Tactics (`installComputabilityTacticsOnly`):
 *      - `by cas_pca`: certifies ground combinatory/PCA reductions `<lhs> = <rhs>` or
 *        bounded fuel evaluations `Sigma (fuel : Nat), <lhs fuel> = <rhs fuel>` by
 *        synthesizing explicit `(natLit(fuel), refl)` Core proof terms re-checked by `src/check.ts`;
 *      - `by cas_trace`: certifies Mealy transducer / tape-machine execution traces and
 *        finite-return halting bounds `Sigma (steps : Nat), <run steps> = <expected>`;
 *      - `by cas_realizer`: synthesizes 1-witness `Sigma (e : Nat), <P e> = <rhs>` or
 *        2-witness `(code, fuel)` certificates `Sigma (e : Nat), Sigma (fuel : Nat), <eval e fuel> = <rhs>`
 *        via bounded Dove/Cantor diagonal search `(0, 0), (0, 1), (1, 0), ...` and reifies
 *        kernel-checked `(natLit(e), (natLit(fuel), refl))` witnesses (`axiomsUsed.size === 0`).
 */
import { ElabEnv } from '../elab/env';
import { VGrpd } from '../value';
export type CombExpr = {
    readonly tag: 'c-s';
} | {
    readonly tag: 'c-k';
} | {
    readonly tag: 'c-i';
} | {
    readonly tag: 'c-nat';
    readonly val: number;
} | {
    readonly tag: 'c-succ';
} | {
    readonly tag: 'c-var';
    readonly name: string;
} | {
    readonly tag: 'c-app';
    readonly fn: CombExpr;
    readonly arg: CombExpr;
};
export declare const combS: CombExpr;
export declare const combK: CombExpr;
export declare const combI: CombExpr;
export declare const combSucc: CombExpr;
export declare const combNat: (val: number) => CombExpr;
export declare const combVar: (name: string) => CombExpr;
export declare const combApp: (fn: CombExpr, ...args: readonly CombExpr[]) => CombExpr;
/**
 * Turner-optimized SKI bracket abstraction (`[x] M`), eliminating free variable `x`
 * from `body` to synthesize closed `s-m-n` and Kleene second-recursion realizers.
 */
export declare function bracketAbstract(varName: string, body: CombExpr): CombExpr;
export declare function compileLambdaToSk(params: readonly string[], body: CombExpr): CombExpr;
export interface CombEvalResult {
    readonly halted: boolean;
    readonly stepsUsed: number;
    readonly value: CombExpr;
    readonly trace: readonly CombExpr[];
}
export declare function evalCombWithFuel(expr: CombExpr, maxFuel: number): CombEvalResult;
/**
 * Cantor pairing `π(a, b) = (a + b)(a + b + 1)/2 + b` for Gödel coding of combinatory terms.
 */
export declare function cantorPairNat(a: number, b: number): number;
export declare function cantorUnpairNat(z: number): readonly [number, number];
export interface MealyStepOutput<S, O> {
    readonly nextState: S;
    readonly output: O;
}
export interface MealyTraceResult<S, O> {
    readonly finalState: S;
    readonly outputs: readonly O[];
    readonly stateTrace: readonly S[];
}
export declare function simulateMealyTransducer<S, I, O>(initialState: S, stepFn: (state: S, input: I) => MealyStepOutput<S, O>, inputs: readonly I[]): MealyTraceResult<S, O>;
export type HeadMove = 'L' | 'R' | 'S';
export interface TapeTransition {
    readonly nextState: number;
    readonly writeSym: number;
    readonly move: HeadMove;
    readonly halt?: boolean;
}
export interface TapeSimulationResult {
    readonly halted: boolean;
    readonly stepsUsed: number;
    readonly finalState: number;
    readonly headPos: number;
    readonly tapeWindow: ReadonlyMap<number, number>;
}
export declare function simulateBoundedTapeMachine(initialState: number, initialTape: readonly number[], delta: (state: number, readSym: number) => TapeTransition | undefined, maxSteps: number): TapeSimulationResult;
export declare function installComputabilityTacticsOnly(env: ElabEnv): ElabEnv;
export type { VGrpd };
