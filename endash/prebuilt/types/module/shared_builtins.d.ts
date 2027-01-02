import { ElabEnv } from '../elab/env';
type Installer = {
    readonly imports: readonly string[];
    readonly install?: (base: ElabEnv) => ElabEnv;
};
export declare const nativeModules: ReadonlyMap<string, Installer>;
export {};
