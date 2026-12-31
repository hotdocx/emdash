/**
 * Bunched Modal & Duality-Tracked Contexts for `endash`.
 *
 * A context `Γ` is an ordered list of stages separated by semicolons `;`:
 *   Γ = Stage_0 ; Stage_1 ; ... ; Stage_{m-1}
 *
 * Within each stage, variables form a symmetric Cartesian comma-bunch `,`.
 *
 * Key structural laws enforced by `BunchedContext`:
 * 1. Object/groupoid variables (`mode = 'obj'`) may be referenced from any stage
 *    and under any category duality lock (since `Obj(Dual(σ, C)) ≡ Obj(C)`!).
 * 2. Functorial variables (`mode = 'fun'`) track an active `Duality` lock `lock`
 *    (initialized to `DUAL_ID`). Applying `lockDuality(τ)` (e.g. entering the
 *    contravariant first slot of `Hom_A(-, +)` or `Dual(τ, -)`) composes `τ` onto
 *    functorial variables in the active scope. Using `x` requires `lock ≡ DUAL_ID`!
 *    Hence `λ^f x. Hom_A(x, x)` is immediately rejected (`x` needed at `T` and `Id`).
 * 3. Semicolon boundaries `;` forbid unordered exchange across `;` and forbid
 *    lax diagonal contraction (using the same functorial variable across a
 *    non-`Cart` application).
 */
import { Term, VarSym } from './ast';
import { Duality } from './duality';
import { Env, VCat, VGrpd, Value } from './value';
export type BindingMode = 'obj' | 'fun' | 'nat';
export interface ContextEntry {
    readonly sym: VarSym;
    readonly mode: BindingMode;
    readonly stageIndex: number;
    /** Semantic `Grpd` type classifying `val` (`Obj(cat)` when `cat` is set). */
    readonly type: VGrpd;
    /** Semantic category when bound as `'fun'` or `'nat'` (or a category variable). */
    readonly cat?: VCat;
    /** Accumulated duality lock relative to the binding site (`DUAL_ID` means unflipped). */
    readonly lock: Duality;
    /** Semantic value assigned to this variable during NbE evaluation while typechecking. */
    readonly evalValue: Value;
}
export declare class EndashModeError extends Error {
    readonly code: 'UNBOUND_VARIABLE' | 'UNBOUND_GLOBAL' | 'DUPLICATE_GLOBAL_DECL' | 'DUALITY_LOCK_MISMATCH' | 'MODE_MISMATCH' | 'STAGE_EXCHANGE_FORBIDDEN' | 'LAX_DIAGONAL_FORBIDDEN' | 'DUALITY_POLARITY_FORBIDDEN';
    constructor(code: 'UNBOUND_VARIABLE' | 'UNBOUND_GLOBAL' | 'DUPLICATE_GLOBAL_DECL' | 'DUALITY_LOCK_MISMATCH' | 'MODE_MISMATCH' | 'STAGE_EXCHANGE_FORBIDDEN' | 'LAX_DIAGONAL_FORBIDDEN' | 'DUALITY_POLARITY_FORBIDDEN', message: string);
}
export interface GlobalDeclEntry {
    /** The judgment in which type, value and all dependencies were checked. */
    readonly ordinary: boolean;
    readonly name: string;
    readonly kind: 'def' | 'theorem' | 'axiom';
    readonly typeTerm: Term;
    readonly valueTerm?: Term;
    /** Exact checked bindings used by both the statement and its proof or body. */
    readonly dependencies: readonly GlobalDeclEntry[];
    readonly type: VGrpd;
    readonly evalValue: Value;
    /** Topological unfolding height (`1 + max_{g in refs(body)} height(g)` for `def`, `0` otherwise). */
    readonly height: number;
    /** Transitive set of `axiom` declaration names on which this declaration depends (`NC-9a`). */
    readonly axiomsUsed: ReadonlySet<string>;
}
/**
 * Immutable, strictly acyclic global declaration environment (`def` & opaque `theorem`).
 * Every entry is checked in an earlier `GlobalEnv` snapshot before insertion, so
 * cyclic or forward-referencing declarations are structurally impossible (`NC-7a`).
 */
export declare class GlobalEnv {
    readonly ordinary: boolean;
    private readonly decls_;
    private readonly values_;
    private constructor();
    static empty(): GlobalEnv;
    /** An ordinary groupoidal signature. Never reuse a directed derivation here. */
    static ordinaryPaths(): GlobalEnv;
    has(name: string): boolean;
    get(name: string): GlobalDeclEntry | undefined;
    valueMap(): ReadonlyMap<string, Value>;
    lookup(name: string): GlobalDeclEntry;
    extendChecked(entry: GlobalDeclEntry): GlobalEnv;
    /** Shared checks are valid only with the exact dependency interpretation. */
    extendAllChecked(entries: readonly GlobalDeclEntry[]): GlobalEnv;
    get size(): number;
    entries(): IterableIterator<GlobalDeclEntry>;
}
export declare class BunchedContext {
    private readonly entries_;
    readonly stageCount: number;
    readonly level: number;
    readonly globals: GlobalEnv;
    private constructor();
    static empty(globals?: GlobalEnv): BunchedContext;
    /** Extend the current comma-bunch `,` with an object/groupoid variable (`x :^obj T`). */
    extendObj(sym: VarSym, type: VGrpd, evalValue: Value): BunchedContext;
    /**
     * Extend the current comma-bunch `,` (`newStage = false`) or start a new
     * semicolon stage `;` (`newStage = true`) with a functorial variable `x :^f A`.
     */
    extendFun(sym: VarSym, cat: VCat, type: VGrpd, evalValue: Value, newStage?: boolean): BunchedContext;
    /** Start a new ordered semicolon stage `;` with a natural variable `a :^n A`. */
    extendNat(sym: VarSym, cat: VCat, type: VGrpd, evalValue: Value): BunchedContext;
    /**
     * Apply a category duality lock `sigma` to functorial variables:
     * - Variables in the top stage receive `composeDuality(sigma, entry.lock)`;
     * - Variables in earlier `;`-stages receive the right-shifted base duality
     *   `composeDuality(familyBaseShift^k(sigma), entry.lock)`!
     */
    lockDuality(sigma: Duality): BunchedContext;
    /**
     * Enter an object-only position (e.g. `Obj(C)` or an ordinary `Grpd` expression
     * that forgets positive-dimensional cells): functorial variables remain usable as
     * objects regardless of duality lock because `Obj(Dual(σ, A)) ≡ Obj(A)`, whereas
     * raw `'nat'` variables may only appear in functorial endpoint expressions when
     * explicitly projected as objects.
     */
    asObjectPosition(): BunchedContext;
    lookup(sym: VarSym): ContextEntry;
    /**
     * Look up a variable in term position, enforcing functorial duality locks and
     * preventing raw `'nat'` variables from escaping outside functorial/cell positions.
     */
    useVar(sym: VarSym, allowNatAsObj?: boolean): ContextEntry;
    /** Extract the runtime NbE valuation `Env` (`O(1)` shared globals + local binders). */
    toEnv(): Env;
    entries(): IterableIterator<ContextEntry>;
}
