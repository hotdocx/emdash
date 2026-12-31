/**
 * Zero-Trust LCF Core Snapshot Serializer & Verified Hydrator
 * (`endash/src/cache/core_snapshot.ts`).
 *
 * Unlike binary module caches that trust disk files blindly, `core_snapshot.ts`
 * serializes elaborated Core `Term`s + `ElabEnv` metadata into deterministic JSON
 * (handling `BigInt` inside `Duality`) and reconstructs `GlobalEnv` **exclusively**
 * by invoking `declareDef`, `declareTheorem`, and `declareAxiom` inside the trusted
 * `endash` kernel (`src/check.ts`)!
 *
 * Soundness (`NC-12b`):
 *   - Mutating any `valueTerm` or `typeTerm` is deterministically rejected by
 *     `checkGrpd` / `checkTerm` (`EndashTypeError` / `EndashModeError`);
 *   - Scrambling topological order or injecting a forward/cyclic `global-ref` is
 *     rejected because `declareDef`/`declareTheorem` checks against the strictly
 *     preceding `GlobalEnv`;
 *   - Smuggling an `axiom` or `sorry`-tainted declaration when `requireAxiomFree`
 *     is enabled (`default: true`) is rejected with `EndashElabError('AXIOM_TAINTED')`.
 *   - 100% browser-safe (zero `node:*` built-in imports).
 */
import { Term } from '../ast';
import { GlobalDeclEntry } from '../context';
import { CrossRefTagEntry, DefTransparency, ElabDeclKind, ElabEnv, UniverseTemplate, InstanceEntry, RegisteredBinder, SimpLemmaEntry, StructureInfo } from '../elab/env';
import '../elab/typeclass';
import { OperatorTable } from '../parser/pratt';
import { OperatorSpec } from '../parser/surface_ast';
export type GlobalDeclKind = GlobalDeclEntry['kind'];
export type EndashSnapshotErrorCode = 'INVALID_SNAPSHOT_FORMAT' | 'CACHE_KEY_MISMATCH' | 'MISSING_PROOF_TERM' | 'UNKNOWN_POOL_DECL' | 'UNKNOWN_STDLIB_MODULE';
export declare class EndashSnapshotError extends Error {
    readonly code: EndashSnapshotErrorCode;
    constructor(code: EndashSnapshotErrorCode, message: string);
}
export interface SerializedGlobalDecl {
    readonly placeholder?: 'sorry';
    readonly origin?: string;
    readonly template?: UniverseTemplate;
    readonly fullName: string;
    readonly globalKind: GlobalDeclKind;
    readonly elabKind: ElabDeclKind;
    readonly binders: readonly RegisteredBinder[];
    readonly typeTerm: Term;
    readonly valueTerm?: Term;
    readonly transparency?: DefTransparency;
}
export interface SerializedElabSnapshot {
    readonly format: 'endash-core-snapshot-v2' | 'endash-ordinary-snapshot-v1';
    readonly moduleId?: string;
    readonly decls: readonly SerializedGlobalDecl[];
    readonly structures: readonly StructureInfo[];
    readonly classes: readonly string[];
    readonly instances: readonly InstanceEntry[];
    readonly simpLemmas: readonly SimpLemmaEntry[];
    readonly crossRefTags?: readonly CrossRefTagEntry[];
    readonly operators: readonly OperatorSpec[];
}
export interface SerializedModuleManifest {
    readonly moduleId: string;
    readonly declNames: readonly string[];
    readonly structures: readonly StructureInfo[];
    readonly classes: readonly string[];
    readonly instances: readonly InstanceEntry[];
    readonly simpLemmas: readonly SimpLemmaEntry[];
    readonly crossRefTags?: readonly CrossRefTagEntry[];
    readonly operators: readonly OperatorSpec[];
}
interface NativeBundleInputs {
    readonly kernelPinSha256: string;
    readonly authoringPinSha256: string;
}
export interface SerializedStdlibBundle extends Partial<NativeBundleInputs> {
    readonly format: 'endash-stdlib-bundle-v2';
    readonly poolDecls: readonly SerializedGlobalDecl[];
    readonly modules: Readonly<Record<string, SerializedModuleManifest>>;
}
export interface SerializedModuleDeltaSnapshot {
    readonly format: 'endash-module-ensnap-v2';
    readonly payloadSha256: string;
    readonly moduleId: string;
    readonly cacheKeySha256: string;
    readonly kernelPinSha256: string;
    readonly sourceSha256: string;
    readonly imports: readonly {
        readonly moduleId: string;
        readonly cacheKeySha256: string;
    }[];
    readonly declaredNames: readonly string[];
    readonly deltaDecls: readonly SerializedGlobalDecl[];
    readonly deltaStructures: readonly StructureInfo[];
    readonly deltaClasses: readonly string[];
    readonly deltaInstances: readonly InstanceEntry[];
    readonly deltaSimpLemmas: readonly SimpLemmaEntry[];
    readonly deltaCrossRefTags: readonly CrossRefTagEntry[];
    readonly deltaOperators: readonly OperatorSpec[];
}
export interface SerializedEnEnsnapBundle {
    readonly format: 'endash-en-ensnap-bundle-v2';
    readonly kernelPinSha256: string;
    readonly authoringPinSha256?: string;
    readonly modules: Readonly<Record<string, SerializedModuleDeltaSnapshot>>;
}
export interface LoadSnapshotOptions {
    /** Explicitly select the ordinary signature. A file cannot change the caller's judgment. */
    readonly ordinaryPaths?: boolean;
    /** Reject any `axiom` or `axiomsUsed.size > 0` declaration (`default: true`). */
    readonly requireAxiomFree?: boolean;
}
export declare function sha256HexPure(content: string): string;
export declare function computeEnsnapCacheKeyPure(params: {
    readonly kernelPinSha256: string;
    readonly authoringPinSha256?: string;
    readonly moduleId: string;
    readonly sourceSha256: string;
    readonly imports: readonly {
        readonly moduleId: string;
        readonly cacheKeySha256: string;
    }[];
}): string;
/**
 * Bottom-up $O(1)$ topological pre-inflator for `dagNodes` (`NC-20a` Part 1a):
 * Because `stringifySnapshotJson` emits `dagNodes` in strict post-order, every valid
 * `{ __dagRef: idx }` inside `dagRawNodes[i]` MUST satisfy `0 <= idx < i`.
 *
 * Pre-inflating `dagRawNodes` once in index order:
 *   1. Deterministically rejects out-of-bounds (`idx < 0 || idx >= n`), self-cyclic (`idx === i`),
 *      and forward/mutually-cyclic (`idx > i`) DAG references in $O(1)$;
 *   2. Marks every shared DAG subtree with non-enumerable `DAG_INFLATED_SYM` so downstream
 *      module/declaration hydration resolves `{ __dagRef: idx }` in $O(1)$ without `WeakSet`s!
 */
export declare function preinflateSharedDagNodes(dagRawNodes: readonly unknown[]): {
    readonly nodes: readonly unknown[];
    readonly maxVarSymId: number;
};
/**
 * Sharded structural AST graph interner (`64` hash-table shards, per-subtree `WeakMap`
 * memoization, and non-enumerable `Symbol` canonical IDs) so multi-thousand-declaration
 * `.en` library bundles never hit V8's single-`Map` / `WeakMap` `2^23..2^24` table-size cap!
 */
export declare class AstGraphInterner {
    private _nextCanonId;
    private readonly _canonSym;
    private readonly _astPools;
    constructor();
    get maxCanonId(): number;
    getCanonId(obj: object): number | undefined;
    private _setCanonId;
    private _valueStructuralKey;
    intern<T>(subRoot: T): T;
}
export declare function stringifySnapshotJson(value: unknown, pretty?: boolean, existingInterner?: AstGraphInterner): string;
export declare function parseSnapshotJson<T>(rawJson: string): T;
export declare function extractSerializedDecl(env: ElabEnv, g: GlobalDeclEntry): SerializedGlobalDecl;
export declare function serializeElabSnapshotObject(env: ElabEnv, operators?: OperatorTable, moduleId?: string): SerializedElabSnapshot;
export declare function serializeElabSnapshot(env: ElabEnv, operators?: OperatorTable, moduleId?: string, pretty?: boolean): string;
export declare function loadVerifiedElabSnapshotObject(snap: SerializedElabSnapshot, opts?: LoadSnapshotOptions): {
    readonly env: ElabEnv;
    readonly operators: OperatorTable;
};
export declare function loadVerifiedElabSnapshot(rawJson: string, opts?: LoadSnapshotOptions): {
    readonly env: ElabEnv;
    readonly operators: OperatorTable;
};
export declare function serializeStdlibBundleObject(modulesInTopologicalOrder: readonly {
    readonly moduleId: string;
    readonly env: ElabEnv;
    readonly operators?: OperatorTable;
}[], inputs?: NativeBundleInputs): SerializedStdlibBundle;
export declare function serializeStdlibBundle(modulesInTopologicalOrder: readonly {
    readonly moduleId: string;
    readonly env: ElabEnv;
    readonly operators?: OperatorTable;
}[], pretty?: boolean, inputs?: NativeBundleInputs): string;
/**
 * Zero-Trust Verified Stdlib Bundle Cache:
 * Verifies every declaration in `poolDecls` **through `declareDef`/`declareTheorem`**
 * at most once, and materializes per-module `ElabEnv` clones in `< 1 ms`!
 */
export declare class VerifiedStdlibBundleCache {
    private readonly kernelPinSha256;
    private readonly authoringPinSha256;
    private _poolGlobals;
    private readonly _rawPoolByName;
    private readonly _rawPoolOrder;
    private readonly _requireAxiomFree;
    private readonly _verifiedDecls;
    private readonly _manifests;
    private readonly _moduleEnvCache;
    private readonly _lazyDecodeDecl?;
    private constructor();
    matchesInputs(active: NativeBundleInputs): boolean;
    private _ensureDeclVerified;
    /** Force kernel verification of every declaration in `poolDecls`. */
    verifyAll(): this;
    static fromBundleObject(bundle: SerializedStdlibBundle, opts?: LoadSnapshotOptions & {
        readonly skipVarScan?: boolean;
        readonly lazyDecodeDecl?: (d: SerializedGlobalDecl) => SerializedGlobalDecl;
    }): VerifiedStdlibBundleCache;
    static fromJson(rawJson: string, opts?: LoadSnapshotOptions): VerifiedStdlibBundleCache;
    get verifiedDeclCount(): number;
    hasModule(moduleId: string): boolean;
    moduleIds(): readonly string[];
    getModuleEnv(moduleId: string, attachRuntimeHooks?: (modId: string, env: ElabEnv) => void): ElabEnv | undefined;
}
export declare function serializeElabDeltaSnapshotObject(params: {
    readonly moduleId: string;
    readonly cacheKeySha256: string;
    readonly kernelPinSha256: string;
    readonly sourceSha256: string;
    readonly imports: readonly {
        readonly moduleId: string;
        readonly cacheKeySha256: string;
    }[];
    readonly baseEnv: ElabEnv;
    readonly baseOperators: OperatorTable;
    readonly fullEnv: ElabEnv;
    readonly fullOperators: OperatorTable;
    readonly declaredNames: readonly string[];
}): SerializedModuleDeltaSnapshot;
export declare function serializeElabDeltaSnapshot(params: Parameters<typeof serializeElabDeltaSnapshotObject>[0], pretty?: boolean): string;
/**
 * Zero-Trust Incremental Delta Loader (`NC-14a` Part 1):
 * Re-checks every `deltaDecls` entry over `baseEnv.globals` exclusively through
 * `declareDef`, `declareTheorem`, and `declareAxiom` in `src/check.ts`!
 */
export declare function loadVerifiedElabDeltaSnapshotObject(baseEnv: ElabEnv, baseOperators: OperatorTable, snap: SerializedModuleDeltaSnapshot, opts?: LoadSnapshotOptions & {
    readonly skipVarScan?: boolean;
}): {
    readonly env: ElabEnv;
    readonly operators: OperatorTable;
    readonly declaredNames: readonly string[];
};
export declare function loadVerifiedElabDeltaSnapshot(baseEnv: ElabEnv, baseOperators: OperatorTable, rawJson: string, opts?: LoadSnapshotOptions): {
    readonly env: ElabEnv;
    readonly operators: OperatorTable;
    readonly declaredNames: readonly string[];
};
export declare function serializeEnEnsnapBundle(kernelPinSha256: string, modules: Readonly<Record<string, SerializedModuleDeltaSnapshot>>, pretty?: boolean, existingInterner?: AstGraphInterner, authoringPinSha256?: string): string;
/**
 * Zero-Trust `.ensnap` Library Bundle Hydrator (`NC-16a` Part 1):
 * Verifies transitive SHA-256 `sourceSha256` & `cacheKeySha256` headers before
 * hydrating `.en` library modules exclusively through `declareDef`/`declareTheorem`!
 *
 * - If a `.en` file or any upstream `.en` import is modified (`cacheKeySha256` mismatch),
 *   `verifyAndHydrateModule` returns `null` so `ModuleLoader` transparently re-elaborates.
 * - If a matching-header `.ensnap` entry has a tampered proof term, mutated type, or
 *   smuggled `sorry`/`axiom`, `loadVerifiedElabDeltaSnapshotObject` fails closed!
 */
export declare class VerifiedEnEnsnapBundleCache {
    private readonly _kernelPinSha256;
    private readonly _bundleAuthoringPinSha256;
    private readonly _rawModules;
    private readonly _requireAxiomFree;
    private readonly _lazyDecodeDelta?;
    private readonly _peekDeltaHeader?;
    private readonly _everVerifiedModules;
    private readonly _verifiedMemo;
    private constructor();
    get kernelPinSha256(): string;
    get authoringPinSha256(): string | undefined;
    hasModule(moduleId: string): boolean;
    moduleIds(): readonly string[];
    get verifiedModuleCount(): number;
    /** Inventory after independent replay. Expose no mutable snapshot records. */
    verifiedInventory(moduleId: string): {
        sourceSha256: string;
        payloadSha256: string;
        cacheKeySha256: string;
        imports: {
            moduleId: string;
            cacheKeySha256: string;
        }[];
        declaredNames: string[];
        records: {
            name: string;
            origin: string | undefined;
            kind: "def" | "theorem" | "axiom";
            form: ElabDeclKind;
            listed: boolean;
            instance: boolean;
        }[];
    };
    clearHydratedEnvs(): void;
    verifyAndHydrateModule(moduleId: string, expectedSourceSha256: string, expectedCacheKeySha256: string, buildBase: () => {
        readonly baseEnv: ElabEnv;
        readonly baseOperators: OperatorTable;
    }, cloneResult?: boolean): {
        readonly env: ElabEnv;
        readonly operators: OperatorTable;
        readonly declaredNames: readonly string[];
    } | null;
    static fromBundleObject(bundle: SerializedEnEnsnapBundle, opts?: LoadSnapshotOptions & {
        readonly lazyDecodeDelta?: (d: SerializedModuleDeltaSnapshot) => SerializedModuleDeltaSnapshot;
        readonly peekDeltaHeader?: (d: SerializedModuleDeltaSnapshot) => Partial<SerializedModuleDeltaSnapshot> | null;
    }): VerifiedEnEnsnapBundleCache;
    static fromJson(rawJson: string, opts?: LoadSnapshotOptions): VerifiedEnEnsnapBundleCache;
}
export {};
