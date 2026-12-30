/**
 * Zero-Stdlib-Import Runtime Tactic & Cross-Reference Hook Registrar
 * (`endash/src/module/stdlib_tactic_hooks.ts`).
 *
 * Keeps `dist/endash-browser.js` decoupled from `src/stdlib/*.ts` proof builders
 * while attaching all custom `.en` tactics (`dosen_cut`, `cas_basis_change`, `cas_les_lift`,
 * `cas_cech_p1`, `cas_ext`, `cas_spectral_seq`) when hydrating modules from
 * `VerifiedStdlibBundleCache`.
 */
import { CrossRefNamespace, ElabEnv } from '../elab/env';
import { installDosenCutTacticOnly as attachDosenCutTacticLightweight } from './dosen_cut';
export { attachDosenCutTacticLightweight };
export declare function attachGeometryTacticsLightweight(env: ElabEnv): ElabEnv;
export declare const BUILTIN_STDLIB_CROSS_REF_TAGS: readonly {
    readonly decl: string;
    readonly namespace: CrossRefNamespace;
    readonly code: string;
    readonly title: string;
}[];
export declare function attachBuiltinStdlibCrossRefTags(env: ElabEnv): void;
export declare function attachBuiltinStdlibRuntimeHooks(_moduleId: string, env: ElabEnv): void;
