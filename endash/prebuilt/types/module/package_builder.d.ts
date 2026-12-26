/**
 * Lake-Style Content-Addressed Incremental `.en` Package Builder & Zero-Trust `.ensnap` Cache
 * (`endash/src/module/package_builder.ts`, Phase B1 & `NC-14a` Part 1).
 *
 * Computes transitive SHA-256 content & dependency hashes:
 *   `cacheKeySha256 = sha256({ format, kernelPinSha256, moduleId, sourceSha256, imports })`
 *
 * Soundness (`NC-14a` Part 1):
 *   1. Modifying any upstream `.en` module changes its `sourceSha256` -> changes its
 *      `cacheKeySha256` -> automatically invalidates all downstream `.ensnap.json` caches,
 *      while leaving independent sibling modules cached!
 *   2. Every cached `.ensnap.json` hit is re-verified through the trusted kernel
 *      (`declareDef` / `declareTheorem` in `src/check.ts` via `loadVerifiedElabDeltaSnapshot`).
 *      If an `.ensnap.json` file with a matching header has a tampered `valueTerm`, mutated
 *      `typeTerm`, or smuggled `sorry` / `axiom`, loading fails closed immediately!
 */
import { AstGraphInterner, SerializedModuleDeltaSnapshot } from '../cache/core_snapshot';
import { ModuleAssumptions } from './assumptions';
import { CompiledModuleSnapshot } from './loader';
import { computeAuthoringPinSha256, computeKernelPinSha256 } from './node_fs_provider';
export { computeAuthoringPinSha256, computeKernelPinSha256 };
export declare function sha256Hex(content: string): string;
export interface PackageModuleBuildEntry {
    readonly assumptions: ModuleAssumptions;
    readonly moduleId: string;
    readonly filePath: string;
    readonly ensnapPath: string;
    readonly status: 'elaborated' | 'cached-verified';
    readonly cacheKeySha256: string;
    readonly sourceSha256: string;
    readonly declaredCount: number;
    readonly elapsedMs: number;
    /** Process high-water mark through this module. Never serialized into a snapshot. */
    readonly peakRssKiB: number;
}
export interface PackageBuildOptions {
    /** Root directory (or directories) containing `.en` package modules. */
    readonly sourceDirs: readonly string[];
    /** Output directory for `<Module/Path>.ensnap.json` artifacts (`skipDiskWrite` skips writing individual files). */
    readonly outDir: string;
    /** Optional explicit module IDs to build (defaults to all `.en` files under `sourceDirs[0]`). */
    readonly targetModules?: readonly string[];
    /** Reject `axiom` / `sorry`-tainted modules (`default: true`). */
    readonly requireAxiomFree?: boolean;
    /** Optional override for TCB pin testing. */
    readonly kernelPinOverride?: string;
    /** Optional override for frontend authoring pin testing. */
    readonly authoringPinOverride?: string;
    /** Force cold from-source `.en` elaboration (`0` reused `.ensnap` entries). */
    readonly forceColdBuild?: boolean;
    /** Keep `SerializedModuleDeltaSnapshot` objects in memory without writing individual `.ensnap.json` files. */
    readonly collectDeltasInMemoryOnly?: boolean;
    /** Optional shared `AstGraphInterner` for incremental streaming deduplication across modules. */
    readonly astInterner?: AstGraphInterner;
    /** Evict `compiled` `ElabEnv` snapshots once no remaining downstream module imports them. */
    readonly evictUnneededCompiledEnvs?: boolean;
    /** Optional zero-trust reuse of persistent host `.encache` entries (verified via `src/check.ts`). */
    readonly reuseHostDiskCache?: boolean;
    /** Optional previous `.ensnap` bundle map for zero-trust incremental rebuilds (verified via `src/check.ts`). */
    readonly previousDeltas?: Map<string, SerializedModuleDeltaSnapshot>;
}
export interface PackageBuildResult {
    readonly kernelPinSha256: string;
    readonly authoringPinSha256: string;
    readonly outDir: string;
    readonly modules: readonly PackageModuleBuildEntry[];
    readonly elaboratedCount: number;
    readonly cachedCount: number;
    readonly freshCount: number;
    readonly reusedCount: number;
    readonly replayedCount: number;
    readonly totalDeclaredCount: number;
    readonly totalElapsedMs: number;
    readonly compiledSnapshots: ReadonlyMap<string, CompiledModuleSnapshot>;
    readonly deltaSnapshots?: ReadonlyMap<string, SerializedModuleDeltaSnapshot>;
}
export declare function buildEnPackage(opts: PackageBuildOptions): PackageBuildResult;
/**
 * Elaborate all `.en` library submodules under subdirectories of `stdlibEnDir`
 * (`CategoryTheory.*`, `Combinatorics.*`, `GroupTheory.*`, `HigherAlgebra.*`, etc.,
 * excluding top-level `*Showcase.en` files) from scratch against the verified built-in
 * stdlib snapshot and serialize a single structurally hash-consed shared-DAG
 * `endash-en-ensnap-bundle-v2` JSON artifact (`dist/stdlib-en-ensnaps.json`).
 */
export declare function buildEnLibraryEnsnapBundle(opts: {
    readonly stdlibEnDir: string;
    readonly kernelPinSha256?: string;
    readonly authoringPinSha256?: string;
    readonly requireAxiomFree?: boolean;
    readonly previousBundleJson?: string;
    readonly forceColdBuild?: boolean;
}): {
    readonly rawBundleJson: string;
    readonly modules: readonly PackageModuleBuildEntry[];
    readonly kernelPinSha256: string;
    readonly authoringPinSha256: string;
    readonly moduleCount: number;
    readonly freshCount: number;
    readonly reusedCount: number;
    readonly replayedCount: number;
    readonly declCount: number;
    readonly elapsedMs: number;
};
