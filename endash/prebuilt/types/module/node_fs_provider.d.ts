/**
 * Node.js Filesystem `.en` Module Resolver, Disk Core-Snapshot Hook, &
 * Zero-Trust Persistent Disk `.encache` Provider (`endash/src/module/node_fs_provider.ts`).
 *
 * Kept in its own module so browser bundles (`src/browser.ts` -> `dist/endash-browser.js`)
 * contain ZERO `node:*`, `fs`, `path`, or `process` references (`NC-12b` Part 3).
 */
import { ModuleSourceEntry, ModuleSourceProvider } from './loader';
export declare function computeKernelPinSha256(customSrcDir?: string): string;
export declare function computeAuthoringPinSha256(customSrcDir?: string): string;
export declare class NodeFsModuleProvider implements ModuleSourceProvider {
    private readonly _roots;
    constructor(roots: readonly string[]);
    resolve(moduleId: string): ModuleSourceEntry | undefined;
}
export declare function resolveBundledOrSourcePath(...candidatesRelativeToDirname: string[]): string | undefined;
export interface NodeEnDiskCacheStats {
    readonly hits: number;
    readonly misses: number;
    readonly writes: number;
}
export declare function getNodeEnDiskCacheDir(): string | null;
export declare function setNodeEnDiskCacheDir(dir: string | null | undefined, opts?: {
    readonly allowVirtualFiles?: boolean;
}): void;
export declare function getNodeEnDiskCacheStats(): NodeEnDiskCacheStats;
export declare function clearNodeEnDiskCacheStats(): void;
export declare function clearNodeEnDiskCache(): void;
