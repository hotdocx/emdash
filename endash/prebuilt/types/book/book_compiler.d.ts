/**
 * Multi-Volume Book & 3-Artefact Blueprint Compiler (`endash/src/book/book_compiler.ts`).
 *
 * Validates:
 *   1. `books/series.json` acyclic volume DAG & monotonic `volumeNumber` ordering;
 *   2. Per-volume `book.json` manifests, top HTML anchors, Markdown math/table hygiene,
 *      and internal `#anchor` links;
 *   3. Every `<!-- evidence:ID -->` marker against `evidence.json`, verifying that every
 *      `checked` and `formal-consequence` owner resolves to an existing `0`-axiom
 *      `GlobalEnv` declaration (`printAxioms === []`) + existing reviewer file;
 *   4. Every fenced ```` ```en ```` and ```` ```en invalid ```` literate code block;
 *   5. `@vol0[...]`, `@vol1[...]`, `@ha[...]`, and `@kerodon[...]` cross-references
 *      (enforcing downward-only volume citations so `vol0 -> vol1` is rejected!);
 *   6. `books/catalogs/lurie-ha-map.json` 3-artefact synchronization; and
 *   7. Optional SHA-256 cryptographic source pins in `docs/ENDASH_DIRECT_KERNEL_OVERVIEW_ARTICLE.md`.
 */
import '../module/node_fs_provider';
import { BookCheckReport, BookEvidenceFile, BookManifest, BookQueryResult, BookSeriesManifest, BookViolation, CompiledSectionSummary, HigherComputabilityCatalog, LurieHaCatalog, RhSpineCatalog, StacksEgaCatalog, VolumeSeriesEntry } from './schema';
export interface CheckBookSeriesOptions {
    readonly booksDir: string;
    readonly endashRoot?: string;
    readonly extraEnDirs?: readonly string[];
    readonly rejectOrphanEvidence?: boolean;
    readonly verifyArticlePins?: boolean;
    readonly skipLiterateCheck?: boolean;
    readonly focusVolumeSlug?: string;
}
export interface LoadedVolumeData {
    readonly seriesEntry: VolumeSeriesEntry;
    readonly volumeDir: string;
    readonly manifest: BookManifest;
    readonly evidence: BookEvidenceFile;
    readonly sections: readonly {
        readonly summary: CompiledSectionSummary;
        readonly markdown: string;
    }[];
    readonly allAnchors: ReadonlySet<string>;
}
export interface FullCheckedSeriesBundle {
    readonly report: BookCheckReport;
    readonly series: BookSeriesManifest;
    readonly catalog: LurieHaCatalog;
    readonly agCatalog?: StacksEgaCatalog;
    readonly rhCatalog?: RhSpineCatalog;
    readonly hctCatalog?: HigherComputabilityCatalog;
    readonly volumes: readonly LoadedVolumeData[];
}
export declare function stripFencedAndInlineCode(markdown: string): string;
export declare function slugifyHeading(raw: string): string;
export declare function auditInlineBookText(markdown: string, relFile: string, volumeSlug: string, isVerifiedQualifiedEndashRef: (name: string) => boolean): BookViolation[];
export declare function checkReviewer(reviewer: {
    readonly file: string;
    readonly caseId: string;
}, cases: Readonly<Record<string, {
    readonly file: string;
    readonly tier: string;
}>>): boolean;
export declare function compileAndCheckBookSeries(options: CheckBookSeriesOptions): FullCheckedSeriesBundle;
export declare function checkBookSeries(options: CheckBookSeriesOptions): BookCheckReport;
/**
 * Search across volumes, chapters, `evidence.json` claims, and `lurie-ha-map.json`
 * entries (powering MCP `endash_query_book`).
 */
export declare function queryBookSeries(booksDir: string, query: string, options?: {
    readonly volumeSlug?: string;
    readonly limit?: number;
}): BookQueryResult;
