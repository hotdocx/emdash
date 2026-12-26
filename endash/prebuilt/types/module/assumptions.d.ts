import { ElabEnv } from '../elab/env';
export interface ModuleAssumptions {
    readonly axiomFree: boolean;
    readonly localAxioms: readonly string[];
    readonly importedAxioms: readonly string[];
    readonly unfinished: readonly string[];
    readonly editorGoals: readonly string[];
    readonly taintedDecls: readonly {
        readonly name: string;
        readonly axioms: readonly string[];
    }[];
}
export declare function moduleAssumptions(env: ElabEnv, names: readonly string[]): ModuleAssumptions;
export declare function describeAssumptions(info: ModuleAssumptions): string;
