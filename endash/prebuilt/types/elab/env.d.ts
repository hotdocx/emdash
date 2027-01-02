/**
 * Untrusted Elaborator Environment (`ElabEnv`) for `endash`.
 *
 * Wraps the trusted kernel's acyclic `GlobalEnv` with usability metadata that
 * never enters the trusted computing base:
 *   - Hierarchical namespaces (`Nat.*`, `List.*`, `withNamespace`, `openNamespace`)
 *   - Leading binder plicity signatures (`explicit` | `implicit` | `instance`)
 *   - Structure / class field metadata (supporting dot-projection `s.field`)
 *   - `@[instance]` provider registry & pluggable bounded synthesizer hook
 *   - `@[simp]` rewrite lemma registry
 */
import { CoreSignature, Term } from '../ast';
import { OperatorTable } from '../parser/pratt';
import type { OperatorSpec, SurfaceCommand } from '../parser/surface_ast';
import { BunchedContext, GlobalDeclEntry, GlobalEnv } from '../context';
import { VGrpd, Value } from '../value';
import { Plicity } from './elab_ast';
export interface RegisteredBinder {
    readonly name: string;
    readonly plicity: Plicity;
}
export type ElabDeclKind = 'def' | 'theorem' | 'axiom' | 'ctor' | 'proj';
export type DefTransparency = 'reducible' | 'semireducible' | 'simpl_nomatch' | 'irreducible';
export interface UniverseTemplate {
    readonly command: Extract<SurfaceCommand, {
        tag: 'sc-def' | 'sc-theorem';
    }>;
    readonly namespace: string;
    readonly openNamespaces: readonly string[];
    readonly bindings: readonly (readonly [string, number])[];
    readonly visible: readonly string[];
    readonly instances: readonly InstanceEntry[];
    readonly simpLemmas: readonly SimpLemmaEntry[];
    readonly operators: readonly OperatorSpec[];
}
export interface ElabDeclInfo {
    /** Only elaborator-created axioms carry a placeholder provenance. */
    readonly placeholder?: 'sorry' | 'goal';
    readonly template?: UniverseTemplate;
    readonly origin?: string;
    readonly fullName: string;
    readonly kind: ElabDeclKind;
    readonly binders: readonly RegisteredBinder[];
    readonly typeTerm: Term;
    readonly valueTerm?: Term;
    readonly transparency?: DefTransparency;
    readonly kernelEntry: GlobalDeclEntry;
}
export declare function assertSameDeclaration(left: ElabDeclInfo, right: ElabDeclInfo): void;
export interface StructureFieldMeta {
    readonly name: string;
    readonly projFullName: string;
    readonly isParentSubobject?: boolean;
}
export interface StructureInfo {
    readonly fullName: string;
    readonly isClass: boolean;
    readonly ctorFullName: string;
    readonly paramBinders: readonly RegisteredBinder[];
    readonly fields: readonly StructureFieldMeta[];
    readonly parentClassNames: readonly string[];
}
export interface InstanceEntry {
    readonly declFullName: string;
    readonly className: string;
    readonly priority: number;
    readonly order: number;
}
export interface SimpLemmaEntry {
    readonly declFullName: string;
    readonly priority: number;
    readonly order: number;
}
export type CrossRefNamespace = 'tag' | 'book' | 'ha' | 'ega' | 'sga' | 'weil' | 'rh' | 'kerodon' | 'stacks' | 'cisinski' | 'mathlib' | 'symmetry' | 'hct' | 'eff' | 'vol0' | 'vol1' | 'vol2' | 'vol3';
export interface CrossRefTagEntry {
    readonly declFullName: string;
    readonly namespace: CrossRefNamespace;
    readonly code: string;
    readonly title?: string;
}
/**
 * Pluggable callback invoked by `elaborate.ts` to discharge pending `[C ...]`
 * instance holes once `elab/typeclass.ts` is loaded.
 */
export type InstanceSynthesizerHook = (env: ElabEnv, ctx: BunchedContext, localInstances: readonly {
    readonly symId: number;
    readonly name: string;
    readonly ty: VGrpd;
}[], goalTy: VGrpd, parentSession?: unknown, seedLocals?: unknown) => Term;
export declare function registerDefaultInstanceSynthesizer(fn: InstanceSynthesizerHook): void;
export declare class ElabEnv {
    private _globals;
    private _origin;
    private readonly _globalValMap;
    private readonly _decls;
    private readonly _irreducibleDefs;
    private readonly _structures;
    private readonly _classes;
    private readonly _instances;
    private readonly _simpLemmas;
    private readonly _crossRefTags;
    private readonly _nsStack;
    private readonly _openNs;
    private _nextOrder;
    private _synthesizer;
    constructor(init?: {
        origin?: string;
        globals?: GlobalEnv;
        globalValMap?: ReadonlyMap<number | string, Value>;
        decls?: Map<string, ElabDeclInfo>;
        structures?: Map<string, StructureInfo>;
        classes?: Set<string>;
        instances?: InstanceEntry[];
        simpLemmas?: SimpLemmaEntry[];
        crossRefTags?: CrossRefTagEntry[];
        nsStack?: string[];
        openNs?: string[];
        nextOrder?: number;
        synthesizer?: InstanceSynthesizerHook;
    });
    static empty(signature?: CoreSignature): ElabEnv;
    /** O(1)-style shallow structural clone for isolated test/tactic branching. */
    clone(): ElabEnv;
    get globals(): GlobalEnv;
    globalValueMap(): ReadonlyMap<string, Value>;
    emptyContext(): BunchedContext;
    setInstanceSynthesizer(fn: InstanceSynthesizerHook): void;
    getInstanceSynthesizer(): InstanceSynthesizerHook | undefined;
    get currentNamespace(): string;
    qualifyName(name: string): string;
    withNamespace<T>(ns: string, body: () => T): T;
    withExactNamespace<T>(ns: string, body: () => T): T;
    openNamespace(ns: string): void;
    withOpenNamespace<T>(ns: string, body: () => T): T;
    tryGetDeclExact(fullName: string): ElabDeclInfo | undefined;
    registerTemplate(command: UniverseTemplate['command'], operators: OperatorTable, bindings: ReadonlyMap<string, number>): void;
    templateScope(owner: ElabDeclInfo, template: UniverseTemplate): ElabEnv;
    getDefTransparency(fullName: string): DefTransparency;
    hasIrreducibleDefs(): boolean;
    /**
     * Resolve a raw or partially qualified name against:
     *   1. Current namespace stack from innermost to outermost,
     *   2. Exact root declaration name,
     *   3. Opened namespaces (failing with `AMBIGUOUS_IDENT` if >1 distinct target matches).
     */
    resolveDecl(rawName: string): ElabDeclInfo;
    commitVerifiedDecl(nextGlobals: GlobalEnv, info: Omit<ElabDeclInfo, 'kernelEntry'>): ElabDeclInfo;
    registerStructureInfo(info: StructureInfo): void;
    getStructureInfo(name: string): StructureInfo | undefined;
    allStructures(): ReadonlyMap<string, StructureInfo>;
    isClass(fullName: string): boolean;
    registerInstance(declFullName: string, className: string, priority?: number): void;
    getInstancesForClass(className: string): readonly InstanceEntry[];
    getAllInstances(): readonly InstanceEntry[];
    registerSimpLemma(declFullName: string, priority?: number): void;
    getSimpLemmas(): readonly SimpLemmaEntry[];
    /**
     * Register a Stacks/Book/HA/EGA cross-reference attribute (`NC-13c`):
     *   - Rejects unknown declarations (`UNKNOWN_IDENT`);
     *   - Rejects duplicate `(declFullName, namespace, code)` on the same declaration (`DUPLICATE_TAG`);
     *   - Enforces global uniqueness of `@[tag "XXXX"]` across distinct declarations (`DUPLICATE_TAG`).
     */
    registerCrossRefTag(declFullName: string, namespace: CrossRefNamespace, code: string, title?: string): void;
    getTagsForDecl(declFullName: string): readonly CrossRefTagEntry[];
    getAllCrossRefTags(): readonly CrossRefTagEntry[];
    queryCrossRefTags(filter?: string, namespace?: CrossRefNamespace): readonly CrossRefTagEntry[];
    lookupExactTag(codeOrSpec: string): readonly CrossRefTagEntry[];
    declCount(): number;
    allDecls(): ReadonlyMap<string, ElabDeclInfo>;
    private _customTactics?;
    private _sorryCounter;
    nextSorryAxiomName(prefix?: string): string;
    /**
     * Return the sorted list of `axiom` names transitively used by `name` (`NC-9a`).
     */
    printAxioms(name: string): readonly string[];
    /**
     * Mechanically assert in O(1) that `name` depends on ZERO axioms or `sorry`s (`NC-9a`).
     */
    assertAxiomFree(name: string): void;
    registerCustomTactic(name: string, handler: unknown): void;
    registerTactic(name: string, handler: unknown): void;
    getCustomTactic(name: string): unknown;
    allCustomTactics(): ReadonlyMap<string, unknown>;
    private _operators?;
    setOperatorTable(tbl: OperatorTable): void;
    getOperatorTable(): OperatorTable | undefined;
    /**
     * Merge an already kernel-verified imported `ElabEnv` into `this` idempotently
     * (supporting diamond imports `A -> B, C -> D` while rejecting conflicting
     * duplicate declarations across independent modules, `NC-9b`).
     */
    mergeImported(other: ElabEnv): void;
    private importIntoClone;
}
