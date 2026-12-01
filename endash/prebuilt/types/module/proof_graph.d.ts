/**
 * Browser-Safe Proof-Graph, Transitive Closure, & Anti-Goodhart Unused-Proof-Binder
 * Auditor (`endash/src/module/proof_graph.ts`).
 *
 * Extracts the complete acyclic declaration dependency graph (`collectGlobalRefsInTerm`),
 * module summary DAG, `0`-axiom status, `@[tag]`/`@[book]`/`@[ha]`/`@[ega]`/`@[rh]`
 * cross-reference index, and mechanical `DISCARDED_PROOF_ARGUMENT` findings (`termMentionsVar`).
 *
 * 100% browser-safe (zero `node:*` built-in imports), `0` `any` casts, and `0 LOC` TCB delta.
 */
import { CrossRefTagEntry, ElabDeclKind, ElabEnv } from '../elab/env';
export interface ProofGraphNode {
    readonly id: string;
    readonly moduleId: string;
    readonly kind: ElabDeclKind;
    readonly axiomFree: boolean;
    readonly deps: readonly string[];
    readonly tags: readonly CrossRefTagEntry[];
}
export interface ProofGraphModuleSummary {
    readonly moduleId: string;
    readonly declCount: number;
    readonly theoremCount: number;
    readonly defCount: number;
    readonly tagCount: number;
    readonly dependsOnModules: readonly string[];
}
export interface ProofGraphAtlas {
    readonly format: 'endash-proof-graph-v1';
    readonly modules: readonly ProofGraphModuleSummary[];
    readonly nodes: readonly ProofGraphNode[];
    readonly tags: readonly CrossRefTagEntry[];
    readonly stats: {
        readonly moduleCount: number;
        readonly totalDecls: number;
        readonly axiomFreeDecls: number;
        readonly totalEdges: number;
        readonly totalTags: number;
    };
}
/**
 * Build a deduplicated `ProofGraphAtlas` across an ordered list of `(moduleId, env)` snapshots.
 * Each declaration is owned by the first module in topological order that introduces it.
 */
export declare function buildProofGraphAtlas(modulesInOrder: readonly {
    readonly moduleId: string;
    readonly env: ElabEnv;
}[]): ProofGraphAtlas;
/**
 * Compute the transitive Core `global-ref` dependency closure of `rootDeclFullName`
 * across either a `ProofGraphAtlas` or an `ElabEnv` (walking both `typeTerm` and `valueTerm`).
 *
 * Cycle-safe, deterministic, 100% browser-safe (`0` Node built-ins), and `0 LOC` TCB delta.
 */
export declare function computeTransitiveDeclClosure(source: ProofGraphAtlas | ElabEnv, rootDeclFullName: string): ReadonlySet<string>;
export interface DiscardedProofArgFinding {
    readonly declName: string;
    readonly binderName: string;
    readonly binderTypeHead: string;
    readonly message: string;
}
export interface TheoremDataProjectionFinding {
    readonly declName: string;
    readonly theoremName: string;
    readonly projectionTag: 'fst-grpd' | 'snd-grpd';
    readonly message: string;
}
/**
 * Audit elaborated kernel `valueTerm` bodies for proof-discarding lambdas (`NC-24c` Part 2a):
 * flags any `lam-grpd` whose binder domain is a relational/proof predicate (`RatLe`, `Rle1`,
 * `RealLe`, `sintLe`, `ExactPadicValNat`, `NatDvd1`, `IsValidDyadicPageFn`, `HeightLe`, `Eq`,
 * `-> Empty`, non-zero `Nat.leProp`, etc.) where `!termMentionsVar(body, sym.id)`.
 */
export declare function auditDiscardedProofArguments(env: ElabEnv, declNames?: readonly string[]): readonly DiscardedProofArgFinding[];
/**
 * OCaml Proof/Data Extraction Separation Lint (`THEOREM_DATA_PROJECTION`, `NC-25a` Part 2):
 * rejects any computational `def` (`info.kind === 'def'`) whose `typeTerm` or `valueTerm`
 * projects non-proof computational data (`.fst` / `.snd`) out of a `theorem` declaration.
 */
export declare function auditTheoremDataProjections(env: ElabEnv, declNames?: readonly string[]): readonly TheoremDataProjectionFinding[];
