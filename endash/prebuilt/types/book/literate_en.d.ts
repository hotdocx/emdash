/**
 * Verso-Style Literate ```en Code-Block Extractor & Kernel Verifier
 * (`endash/src/book/literate_en.ts`, `0 LOC` TCB delta).
 *
 * Supports three fenced modes inside book Markdown chapters:
 *   - ```` ```en ```` or ```` ```en check ````: cumulative chapter session; imports and
 *     prior verified chapter declarations remain in scope, and every new declaration must
 *     elaborate & pass `printAxioms === []` (`0` axioms).
 *   - ```` ```en isolated ````: clean isolated `.en` module session; must pass with `0` axioms.
 *   - ```` ```en invalid ```` or ```` ```en fail ````: negative-control teaching block; MUST
 *     be rejected by the parser, elaborator, type checker, or `0`-axiom gate — if it succeeds,
 *     the compiler emits `LITERATE_EXPECTED_FAILURE_PASSED`!
 */
import { MemoryModuleProvider, ModuleLoader, ModuleSourceProvider } from '../module/loader';
import { BookViolation, LiterateBlockResult, LiterateEnBlock } from './schema';
export declare function clearLiterateVerificationMemo(): void;
export declare function getLiterateVerificationMemoStats(): {
    readonly hits: number;
    readonly misses: number;
    readonly size: number;
};
/**
 * Extract all fenced ```` ```en ... ```` blocks from a Markdown file while recording
 * exact 1-based starting line numbers and ignoring 4-backtick outer showcase wrappers.
 */
export declare function extractLiterateEnBlocks(markdown: string, meta: {
    readonly volumeSlug: string;
    readonly sourceId: string;
    readonly filePath: string;
}): readonly LiterateEnBlock[];
/**
 * Elaborate and kernel-verify all literate ```` ```en ```` blocks in a single chapter.
 */
export declare function verifyChapterLiterateBlocks(blocks: readonly LiterateEnBlock[], extraProviders: readonly ModuleSourceProvider[], sharedContext?: {
    readonly mem: MemoryModuleProvider;
    readonly loader: ModuleLoader;
}): {
    readonly results: readonly LiterateBlockResult[];
    readonly violations: readonly BookViolation[];
};
