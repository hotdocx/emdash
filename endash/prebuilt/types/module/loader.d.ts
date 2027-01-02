/**
 * Browser-Safe VFS & Node FS Acyclic `.en` Module Loader (`endash/src/module/loader.ts`).
 *
 * Inspired by `src/v3_2/lf_fragment_module_workspace.ts`, decoupled from Node `fs`
 * by default (`MemoryModuleProvider` uses zero Node built-ins) with optional
 * `NodeFsModuleProvider` for loading `.en` files from disk, diamond-import
 * `ElabEnv` deduplication, cyclic-import detection (`NC-9b`), and content-keyed
 * snapshot caching.
 */
import { GlobalDeclKind, SerializedModuleDeltaSnapshot, VerifiedEnEnsnapBundleCache, VerifiedStdlibBundleCache } from '../cache/core_snapshot';
import { SignatureOptions } from '../ast';
import { ElabEnv } from '../elab/env';
import { OperatorTable } from '../parser/pratt';
import { CommandOutput, ModuleRunOptions, ModuleRunResult } from './desugar';
import { attachBuiltinStdlibCrossRefTags, attachBuiltinStdlibRuntimeHooks } from './stdlib_tactic_hooks';
export { attachBuiltinStdlibCrossRefTags, attachBuiltinStdlibRuntimeHooks };
export type EndashModuleErrorCode = 'MODULE_NOT_FOUND' | 'CYCLIC_IMPORT' | 'DUPLICATE_MODULE';
export declare class EndashModuleError extends Error {
    readonly code: EndashModuleErrorCode;
    constructor(code: EndashModuleErrorCode, message: string);
}
export interface ModuleSourceEntry {
    readonly moduleId: string;
    readonly filePath: string;
    readonly source: string;
}
export interface ModuleSourceProvider {
    resolve(moduleId: string): ModuleSourceEntry | undefined;
}
/**
 * Pure in-memory Virtual File System provider (100% browser-safe, zero Node built-ins).
 */
export declare class MemoryModuleProvider implements ModuleSourceProvider {
    private readonly _files;
    constructor(initial?: Readonly<Record<string, string>>);
    register(moduleId: string, source: string, filePath?: string): void;
    resolve(moduleId: string): ModuleSourceEntry | undefined;
    delete(moduleId: string): void;
}
export declare const ALL_BUILTIN_STDLIB_MODULES: readonly string[];
export declare function nativeSourceModules(): readonly string[];
export interface EnElaborationMemoEntry {
    readonly delta: SerializedModuleDeltaSnapshot;
    readonly outputs: readonly CommandOutput[];
}
export interface EnElaborationMemoStats {
    readonly size: number;
    readonly hits: number;
    readonly misses: number;
    readonly skippedTainted: number;
}
export interface HostEnDiskCacheProvider {
    read(cacheKey: string, expectedModuleId: string, expectedSourceSha256: string, filePath: string): EnElaborationMemoEntry | undefined;
    write(cacheKey: string, entry: EnElaborationMemoEntry, filePath: string): void;
}
export interface HostWorkspacePins {
    readonly kernelPinSha256: string;
    readonly authoringPinSha256: string;
}
export declare function getHostEnDiskCacheProvider(): HostEnDiskCacheProvider | null;
export declare function setHostEnDiskCacheProvider(provider: HostEnDiskCacheProvider | null): void;
export declare function setHostWorkspacePinsProvider(provider: (() => HostWorkspacePins | null) | null): void;
export declare function clearEnElaborationMemo(): void;
export declare function getEnElaborationMemoStats(): EnElaborationMemoStats;
export declare function getEnElaborationMemoEntry(cacheKey: string): EnElaborationMemoEntry | undefined;
export declare function setEnElaborationMemoEntry(cacheKey: string, entry: EnElaborationMemoEntry): void;
export declare function withEnElaborationMemoDisabled<T>(fn: () => T): T;
export declare function setHostStdlibBundleProvider(provider: (() => VerifiedStdlibBundleCache | null) | null): void;
export declare function registerVerifiedStdlibBundle(bundle: VerifiedStdlibBundleCache | null): void;
export declare function getRegisteredVerifiedStdlibBundle(): VerifiedStdlibBundleCache | null;
export declare function setHostEnEnsnapBundleProvider(provider: (() => VerifiedEnEnsnapBundleCache | null) | null): void;
export declare function registerVerifiedEnEnsnapBundle(bundle: VerifiedEnEnsnapBundleCache | null): void;
export declare function getRegisteredVerifiedEnEnsnapBundle(): VerifiedEnEnsnapBundleCache | null;
export declare function withEnEnsnapBundleDisabled<T>(fn: () => T): T;
export declare function preloadHostBundles(): void;
/**
 * Elaborate all built-in stdlib modules from scratch (ignoring any disk snapshot)
 * for snapshot generation and full uncached conformance verification.
 */
export declare function buildAllFreshStdlibSnapshots(): readonly CompiledModuleSnapshot[];
export declare function withFreshLibrary<T>(run: () => T): T;
export interface CompiledModuleSnapshot {
    readonly moduleId: string;
    readonly sourceKey: string;
    readonly env: ElabEnv;
    readonly operators: OperatorTable;
    readonly outputs: readonly CommandOutput[];
    readonly declaredNames: readonly string[];
}
export interface SourceReceipt {
    readonly moduleId: string;
    readonly sourceKey: string;
    readonly declarations: readonly {
        readonly name: string;
        readonly kind: GlobalDeclKind;
        readonly typeSha256: string;
        readonly bodySha256?: string;
    }[];
    readonly metadataSha256: string;
}
export declare class ModuleLoader {
    private readonly _providers;
    private readonly _compiledCache;
    private readonly _headers;
    private readonly signature;
    private readonly embeddedSources;
    private readonly nativeData;
    constructor(providers?: readonly ModuleSourceProvider[], options?: SignatureOptions);
    private sourceEnv;
    private builtin;
    private resolveEntry;
    prepareSource(id: string, source: string, frozen?: ElabEnv, file?: string): {
        base: ElabEnv;
        parsed: import("..").SurfaceModule;
        check: (hooks?: Pick<ModuleRunOptions, "allowIncompleteProofs" | "onTacticStep">) => ModuleRunResult;
        specification: () => {
            checked: ModuleRunResult;
            goals: import("./desugar").ChallengeGoal[];
        };
    };
    evictModule(moduleId: string): void;
    loadModuleReadOnly(moduleId: string): CompiledModuleSnapshot;
    /** Independently elaborate the entire source dependency graph, even
     * if a valid but different Core proof was supplied in a cached delta. */
    verifySourceCorrespondence(snapshot: CompiledModuleSnapshot): SourceReceipt;
    /**
     * Load and kernel-verify `moduleId` and all its transitive `import`s, detecting
     * any import cycle (`CYCLIC_IMPORT`, `NC-9b`) and caching compiled snapshots.
     */
    loadModule(moduleId: string, activeStack?: readonly string[]): CompiledModuleSnapshot;
    private loadModuleInternal;
}
export declare function scanLeadingImports(source: string, file?: string): {
    readonly moduleId: string;
    readonly line: number;
    readonly col: number;
}[];
export { NodeEnDiskCacheStats, NodeFsModuleProvider, clearNodeEnDiskCache, clearNodeEnDiskCacheStats, getNodeEnDiskCacheDir, getNodeEnDiskCacheStats, setNodeEnDiskCacheDir, } from './node_fs_provider';
