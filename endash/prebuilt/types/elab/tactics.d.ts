/**
 * Composable Proof-Mode Refiner & Tactics for `endash` (`endash/src/elab/tactics.ts`).
 *
 * Strict Trust Boundary:
 *   Every tactic script executes in an untrusted `ProofState` backed by
 *   `ElabSession` contextual metavariables and compiles down to a 100%
 *   metavariable-free kernel `Term` that is re-verified from scratch by the
 *   trusted kernel (`checkTerm` / `declareTheorem`).
 *
 * Supported Tactics (`T.*`):
 *   - `intro` / `intros`, `assumption`, `exact`, `refine` (partial term templates
 *     with `_` / `?hole` subgoals), `apply`, `have`
 *   - `rfl`, `symm`, `trans`, `congrArg`
 *   - `split`, `left`, `right`, `exfalso`, `contradiction`, `injection`
 *   - `cases` (on `Bool`, `Nat`, `Option`, `Sum`, `Prod`/`Sigma`, `List`, `Empty`,
 *     including equation-remembering `cases hEq : expr`)
 *   - `induction` (on `Nat` & `List`, supporting `generalizing: [...]`!)
 *   - `rw` / `rwSeq` (forward & reverse `eqJ` rewriting in goal or hypotheses)
 *   - `simp` / `simpOnly` (fuel-bounded proof-producing `@[simp]` rewriter)
 *   - `decide` (NbE evaluation of `[DecidableEq]` / `Decidable P` witnesses)
 */
import { Term } from '../ast';
import { VGrpd, Value } from '../value';
import { ElabBinder, ElabTerm, Plicity } from './elab_ast';
import { DefTransparency, ElabDeclInfo, ElabEnv } from './env';
import { ElabSession, LocalVarEntry } from './unify';
export interface ProofGoal {
    readonly metaId: number;
    readonly locals: readonly LocalVarEntry[];
    readonly targetTy: VGrpd;
    readonly targetTyTerm?: Term;
}
export declare class ProofState {
    readonly session: ElabSession;
    goals: ProofGoal[];
    constructor(session: ElabSession, initialGoals: ProofGoal[]);
    get env(): ElabEnv;
    popCurrentGoal(tacticName: string): ProofGoal;
    solveGoal(goal: ProofGoal, term: Term): void;
    newSubgoal(locals: readonly LocalVarEntry[], targetTy: VGrpd, name?: string, targetTyTerm?: Term): {
        readonly goal: ProofGoal;
        readonly term: Term;
        readonly val: Value;
    };
}
export type Tactic = (state: ProofState) => void;
export declare function formatGoal(session: ElabSession, goal: ProofGoal): string;
export interface ElabTacticTheoremOptions {
    readonly name: string;
    readonly binders?: readonly ElabBinder[];
    readonly ty: ElabTerm;
    readonly proof: Tactic | readonly Tactic[];
    readonly isSimp?: boolean;
    readonly priority?: number;
    readonly asDef?: boolean;
    readonly transparency?: DefTransparency;
}
/**
 * Prove a proposition `ty` under leading `binders` using `proof` tactic(s) and
 * register the verified opaque `theorem` in `env`.
 *
 * Just like Lean 4's `theorem foo {α} (xs : List α) : ... := by ...`, all
 * parameters in `binders` are automatically introduced into the initial tactic
 * goal context!
 */
export declare function elabTacticTheorem(env: ElabEnv, opts: ElabTacticTheoremOptions): ElabDeclInfo;
/**
 * Standalone `proveTerm(env, expectedTySurface, tactic)` returning the checked kernel `Term`.
 */
export declare function proveTerm(env: ElabEnv, expectedTySurface: ElabTerm, proof: Tactic | readonly Tactic[]): Term;
export interface CasesOptions {
    readonly eqName?: string;
    readonly false?: Tactic | readonly Tactic[];
    readonly true?: Tactic | readonly Tactic[];
    readonly zero?: Tactic | readonly Tactic[];
    readonly succ?: (predName: string) => Tactic | readonly Tactic[];
    readonly none?: Tactic | readonly Tactic[];
    readonly some?: (valName: string) => Tactic | readonly Tactic[];
    readonly inl?: (valName: string) => Tactic | readonly Tactic[];
    readonly inr?: (valName: string) => Tactic | readonly Tactic[];
    readonly pair?: (fstName: string, sndName: string) => Tactic | readonly Tactic[];
    readonly nil?: Tactic | readonly Tactic[];
    readonly cons?: (headName: string, tailName: string) => Tactic | readonly Tactic[];
}
export interface InductionOptions {
    readonly generalizing?: readonly string[];
    readonly zero?: Tactic | readonly Tactic[];
    readonly succ?: (predName: string, ihName: string) => Tactic | readonly Tactic[];
    readonly nil?: Tactic | readonly Tactic[];
    readonly cons?: (headName: string, tailName: string, ihName: string) => Tactic | readonly Tactic[];
}
export declare const T: {
    /** Run multiple tactics in sequence. */
    seq: (...tactics: readonly Tactic[]) => Tactic;
    /** Focus the current top goal and require `tac` to solve it completely. */
    focus: (tac: Tactic | readonly Tactic[]) => Tactic;
    /** Introduce one `Pi` binder into the local context. */
    intro: (name?: string, plicity?: Plicity) => Tactic;
    /** Introduce multiple `Pi` binders in order. */
    intros: (...names: readonly string[]) => Tactic;
    /** Solve the goal using an exact matching local hypothesis. */
    assumption: () => Tactic;
    /** Close goal directly with an elaborated term `surface`. */
    exact: (surface: ElabTerm | string) => Tactic;
    /**
     * `refine(template)`: elaborate `template` (which may contain `E.hole()`s!)
     * against the current goal, turning every remaining unsolved non-instance
     * metavariable into a new subgoal in creation order!
     */
    refine: (template: ElabTerm) => Tactic;
    /**
     * `apply(lemma)`: instantiate `lemma`'s parameters with holes until its
     * codomain unifies with the current goal, turning remaining unsolved
     * non-instance arguments into subgoals!
     */
    apply: (fnSurface: ElabTerm | string) => Tactic;
    /** Introduce an intermediate lemma `name : tySurface` proved by `subProof`. */
    have: (name: string, tySurface: ElabTerm, subProof: Tactic | readonly Tactic[]) => Tactic;
    /** Close a reflexivity goal `lhs = rhs` when both sides unify in NbE. */
    rfl: () => Tactic;
    /** Replace goal `lhs = rhs` with `rhs = lhs` via `eqSym`. */
    symm: () => Tactic;
    /** Split `x = z` through intermediate `mid` into `x = mid` and `mid = z`. */
    trans: (midSurface: ElabTerm) => Tactic;
    /** Reduce `f x = f y` to `x = y` via `eqAp`. */
    congrArg: (fnSurface: ElabTerm | string) => Tactic;
    /**
     * Function extensionality: reduce `f = g` at `Π (x : A), B x` to `f x = g x`
     * (repeating for each name in `names`, or one binder if `names` is empty).
     */
    funext: (...names: readonly string[]) => Tactic;
    /**
     * General extensionality (`ext` / `ext x y`):
     *   - On function equality `f = g` (`Pi`), peels binders via `funext`;
     *   - On `Subtype`, applies `Subtype.ext` when available;
     *   - On non-dependent `Prod` / `Sigma`, reduces `(a1, b1) = (a2, b2)` to `a1 = a2` and `b1 = b2`.
     */
    ext: (...names: readonly string[]) => Tactic;
    /**
     * Multi-argument congruence (`congr` / `congr depth`):
     * Decomposes `f a_1 ... a_k = f b_1 ... b_k` into `a_i = b_i` subgoals for
     * non-convertible arguments using `eqAp` and `eqTrans`.
     */
    congr: (depth?: number) => Tactic;
    /**
     * Destructuring witness unpack (`obtain ⟨a, b, ...⟩ [: ty] := expr`):
     * Unpacks any `Sigma`, `Prod`, `Subtype`, `TypeEquiv`, or nominal `structure`/`class`
     * witness into named local hypotheses!
     */
    obtain: (names: readonly string[], exprSurface: ElabTerm | string, tySurface?: ElabTerm) => Tactic;
    /** Discharge the current goal with a tracked `sorry` axiom placeholder (`NC-9a`). */
    sorry: (label?: string, placeholder?: "sorry" | "goal") => Tactic;
    /** Invoke a user/AI-registered custom tactic by name (`env.registerCustomTactic`) or built-in domain tactic (`cat_assoc`). */
    custom: (name: string, ...args: readonly unknown[]) => Tactic;
    /**
     * Proof-producing 1-categorical reassociation & unit-elimination tactic (`by cat_assoc`).
     * Normalizes arbitrary `Cat1` / `LargeCat1` morphism composition trees to canonical
     * right-associated identity-free spines via `cAssoc`, `cIdLeft`, `cIdRight`, `eqSym`,
     * `eqTrans`, and `eqAp` (`0` axioms; kernel-verified via `checkTerm`).
     */
    catAssoc: () => Tactic;
    /** Call-by-name definitional reduction respecting `@[simpl_nomatch]` and optional `allow`/`block` lists. */
    cbn: (opts?: {
        readonly allow?: readonly string[];
        readonly block?: readonly string[];
        readonly at?: string;
    }) => Tactic;
    /** Definitional simplification (`dsimp` / `dsimp only [f, g]`). */
    dsimp: (opts?: {
        readonly only?: boolean;
        readonly names?: readonly string[];
        readonly at?: string;
    }) => Tactic;
    /** Explicitly unfold named definitions (including `@[irreducible]` defs) in goal or hypothesis. */
    unfold: (names: readonly string[], opts?: {
        readonly at?: string;
    }) => Tactic;
    /** Split a `Sigma` / `Prod` / `Iff` goal into component subgoals. */
    split: () => Tactic;
    /** Choose left (`inl`) branch of a `Sum` / `Or` goal. */
    left: () => Tactic;
    /** Choose right (`inr`) branch of a `Sum` / `Or` goal. */
    right: () => Tactic;
    /** Change current goal to `Empty` via `emptyElim`. */
    exfalso: () => Tactic;
    /**
     * Close any goal from an inconsistent hypothesis in `locals`:
     *   1. `h : Empty`
     *   2. `h : P` and `hn : P -> Empty` (or `hn : x = x -> Empty`)
     *   3. Constructor clash equalities (`false = true`, `0 = succ _`,
     *      `inl _ = inr _`, `[] = _ :: _`, and their symmetries)!
     */
    contradiction: () => Tactic;
    /**
     * `injection(hypName, outNames?)`: derive constructor argument equalities from
     * `succ m = succ n`, `inl a = inl b`, `inr a = inr b`, or `x :: xs = y :: ys`!
     */
    injection: (hypName: string, outNames?: readonly string[]) => Tactic;
    /**
     * Case analysis on a local variable or expression (`Bool`, `Nat`, `Option`,
     * `Sum`, `Prod`/`Sigma`, `List`, `Empty`), supporting `eqName` (`cases h : e`).
     */
    cases: (target: string | ElabTerm, opts: CasesOptions) => Tactic;
    /**
     * Structural induction on `Nat` or `List` variable `varName`, supporting
     * `generalizing: [...]` and automatic generalization of dependent hypotheses!
     */
    induction: (varName: string, opts: InductionOptions) => Tactic;
    /**
     * Rewrite goal (or hypothesis `opts.at`) using equality lemma/proof `lemma`
     * (forward by default, or RHS -> LHS when `opts.reverse === true`).
     */
    rw: (lemma: ElabTerm | string, opts?: {
        readonly reverse?: boolean;
        readonly at?: string;
    }) => Tactic;
    /** Execute a sequence of rewrite steps (`[lem1, { sym: lem2 }, ...]`). */
    rwSeq: (steps: readonly (ElabTerm | string | {
        readonly sym: ElabTerm | string;
        readonly at?: string;
    })[]) => Tactic;
    /**
     * Proof-producing fuel-bounded `@[simp]` simplifier (`maxSteps = 80`).
     * Repeatedly rewrites using `extraLemmas` + registered `@[simp]` theorems/defs,
     * then closes via `rfl`, `Unit`, `assumption`, or `contradiction` (unless
     * `onlyRewrite: true`).
     */
    simp: (extraLemmas?: readonly (ElabTerm | string)[], opts?: {
        readonly maxSteps?: number;
        readonly onlyRewrite?: boolean;
        readonly onlyLemmas?: boolean;
    }) => Tactic;
    /** Simplify using ONLY `extraLemmas` + local equalities (without global `@[simp]` rules). */
    simpOnly: (extraLemmas: readonly (ElabTerm | string)[], opts?: {
        readonly maxSteps?: number;
        readonly onlyRewrite?: boolean;
    }) => Tactic;
    /** Simplify without requiring the goal to be completely closed. */
    simpRw: (extraLemmas?: readonly (ElabTerm | string)[], maxSteps?: number) => Tactic;
    /**
     * Close a decidable ground proposition `P` (or `a = b` / `a ≠ b` via
     * `[DecidableEq α]`) by evaluating its `Decidable` witness via NbE!
     */
    decide: () => Tactic;
};
