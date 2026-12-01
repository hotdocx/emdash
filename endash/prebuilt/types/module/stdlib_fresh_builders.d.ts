/**
 * Fresh Uncached Built-in Stdlib Module Builders (`endash/src/module/stdlib_fresh_builders.ts`).
 *
 * Used during `scripts/build.mjs` snapshot generation and uncached Node tests (`ENDASH_DISABLE_SNAPSHOT_CACHE=1`),
 * while replaced in `dist/endash-browser.js` with a lightweight `Init.Prelude` + `endash-stdlib-pack.js`
 * stub so the browser engine stays `< 190 KiB` gzipped regardless of library growth!
 */
import { ElabEnv } from '../elab/env';
export declare function installWalkingEndSurfaceDecls(env: ElabEnv): ElabEnv;
export declare function buildFreshBuiltinStdlibModule(moduleId: string, getDep: (depId: string) => ElabEnv | undefined, existingHydrated?: ElabEnv): ElabEnv | undefined;
