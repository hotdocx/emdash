import { Term } from '../ast';
import { ElabEnv } from '../elab/env';
/** Public operations are ordinary checked declarations, including both
 * coherence laws for the selected inverse of a fibrewise equivalence. */
export declare function installEquivalenceOperations(env: ElabEnv): void;
export declare function pathFromInverseData(A: Term, B: Term, e: Term): Term;
/** Each level is a closed group of checked declarations. Keep the
 * conversion of inverse data one level higher for the universe itself. */
export declare function specializeUnivalence(env: ElabEnv, owner: string, levels: readonly number[], onDeclaredName?: (name: string) => void): string | undefined;
