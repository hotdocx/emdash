/**
 * Strongly-Typed Schemas for the `endash` Multi-Volume Monograph & 3-Artefact
 * Blueprint Compiler (`endash/src/book/schema.ts`, `0 LOC` TCB delta, `0` `any` casts).
 */
export interface VolumeSeriesEntry {
    readonly id: string;
    readonly slug: string;
    readonly volumeNumber: number;
    readonly title: string;
    readonly shortTitle?: string;
    readonly dir: string;
    readonly dependsOnVolumes: readonly string[];
    readonly required: boolean;
}
export interface BookSeriesManifest {
    readonly format: 'endash-book-series-v1';
    readonly seriesId: string;
    readonly seriesTitle: string;
    readonly seriesSubtitle?: string;
    readonly catalogPath: string;
    readonly agCatalogPath?: string;
    readonly rhCatalogPath?: string;
    readonly hctCatalogPath?: string;
    readonly volumes: readonly VolumeSeriesEntry[];
}
export interface BookSourceEntry {
    readonly id: string;
    readonly kind: 'frontmatter' | 'chapter' | 'appendix' | 'backmatter';
    readonly path: string;
}
export interface BookManifest {
    readonly version: number;
    readonly id: string;
    readonly volumeNumber: number;
    readonly title: string;
    readonly subtitle?: string;
    readonly displayTitle: string;
    readonly edition: string;
    readonly editionVersion: string;
    readonly publicationDate: string;
    readonly status: string;
    readonly authors: readonly string[];
    readonly license: {
        readonly spdx: string;
        readonly name: string;
        readonly file: string;
        readonly url: string;
    };
    readonly provenance?: {
        readonly credits?: string;
        readonly thirdPartySources?: string;
    };
    readonly evidence: string;
    readonly renderer?: {
        readonly documentSlug: string;
        readonly output: string;
        readonly layout?: string;
    };
    readonly sources: readonly BookSourceEntry[];
}
export interface EvidenceOwnerRef {
    readonly module: string;
    readonly symbol: string;
}
export interface EvidenceReviewerRef {
    readonly caseId: string;
    readonly file: string;
    readonly symbol: string;
}
export interface BookEvidenceClaim {
    readonly status: 'checked' | 'formal-consequence' | 'mathematical-development' | 'research-boundary';
    readonly statement: string;
    /** Wider discussion. Only the explicit statement has checked owners. */
    readonly mathematicalContext?: string;
    readonly owners: readonly EvidenceOwnerRef[];
    readonly reviewers: readonly EvidenceReviewerRef[];
}
export interface BookEvidenceFile {
    readonly version: number;
    readonly kernel: string;
    readonly volumeId: string;
    readonly zeroAxiomsRequired: boolean;
    readonly statuses: readonly string[];
    readonly claims: Readonly<Record<string, BookEvidenceClaim>>;
}
export interface LurieHaOwnerRef {
    readonly kind: 'stdlib' | 'en';
    readonly module: string;
    readonly symbol: string;
}
export interface LurieHaItem {
    readonly haRef: string;
    readonly kerodonTag: string;
    readonly stacksTag?: string;
    readonly egaRef?: string;
    readonly sgaRef?: string;
    readonly weilRef?: string;
    readonly rhRef?: string;
    readonly cisinskiRef?: string;
    readonly mathlibRef?: string;
    readonly symmetryRef?: string;
    readonly title: string;
    readonly classicalMechanism: string;
    readonly syntheticEndashMechanism: string;
    /** Precise claim about the listed formal owners, separate from the literature topic. */
    readonly formalScope: string;
    readonly status: 'proved-0-axioms' | 'planned-wave7' | 'future-horizon';
    readonly vol0Prereqs: readonly string[];
    readonly vol1Section?: string;
    readonly endashOwners: readonly LurieHaOwnerRef[];
}
export interface LurieHaCatalog {
    readonly format: 'endash-lurie-ha-map-v1';
    readonly sourceWork: {
        readonly author: string;
        readonly title: string;
        readonly edition: string;
        readonly companion?: string;
    };
    readonly items: readonly LurieHaItem[];
}
export interface StacksEgaItem {
    readonly stacksTag: string;
    readonly egaRef: string;
    readonly sgaRef?: string;
    readonly weilRef?: string;
    readonly rhRef?: string;
    readonly mathlibRef?: string;
    readonly symmetryRef?: string;
    readonly weilNote?: string;
    readonly title: string;
    readonly classicalMechanism: string;
    readonly syntheticEndashMechanism: string;
    /** Precise claim about the listed formal owners, separate from the literature topic. */
    readonly formalScope: string;
    readonly status: 'proved-0-axioms' | 'planned-wave11' | 'future-horizon';
    readonly vol0Prereqs: readonly string[];
    readonly vol1Prereqs?: readonly string[];
    readonly vol2Section?: string;
    readonly endashOwners: readonly LurieHaOwnerRef[];
}
export interface StacksEgaCatalog {
    readonly format: 'endash-stacks-ega-map-v1';
    readonly sourceWork: {
        readonly author: string;
        readonly title: string;
        readonly edition: string;
        readonly companion?: string;
    };
    readonly items: readonly StacksEgaItem[];
}
export type RhSpineEngineId = 'curve-rh-unconditional' | 'curve-rh-finite-fields' | 'engine-1-smith-dvr-quotient-slopes' | 'engine-2-laplace-resultant-lte-vandermonde-multiplicity' | 'engine-3-fourier-gauss-genus-theta-growth-windows' | 'engine-4-dyadic-pages-sha-window-intersection' | 'engine-5-strip-reflection-and-landau-mellin';
export type RhSpineItemStatus = 'proved-0-axioms' | 'proved-0-axioms-universal' | 'proved-0-axioms-certified-instances' | 'classical-literature-boundary' | 'bridge-hypothesis-boundary' | 'planned-wave15';
export interface RhSpineItem {
    readonly id: string;
    readonly engine: RhSpineEngineId;
    readonly rhRef: string;
    readonly stacksTag?: string;
    readonly egaRef?: string;
    readonly weilRef?: string;
    readonly haRef?: string;
    readonly title: string;
    readonly leanRhMechanism: string;
    readonly endashMechanism: string;
    readonly status: RhSpineItemStatus;
    readonly targetVolume?: 'vol1' | 'vol2';
    readonly sectionAnchor?: string;
    readonly endashOwners: readonly LurieHaOwnerRef[];
    readonly certifiedScope?: string;
    readonly literatureCitation?: string;
    readonly bridgeJustification?: string;
    readonly upstreamLeanRef?: string;
    readonly recordFields?: readonly string[];
    readonly interfaceRecordOwner?: LurieHaOwnerRef;
}
export interface RhSpineCatalog {
    readonly format: 'endash-rh-spine-map-v1' | 'endash-rh-spine-map-v2';
    readonly sourceWork: {
        readonly author: string;
        readonly title: string;
        readonly edition: string;
        readonly companion?: string;
    };
    readonly items: readonly RhSpineItem[];
}
export type HigherComputabilityItemStatus = 'proved-0-axioms' | 'planned-vol3';
export interface HigherComputabilityItem {
    readonly id: string;
    readonly hctRef: string;
    readonly effRef?: string;
    readonly title: string;
    readonly classicalMechanism: string;
    readonly syntheticEndashMechanism: string;
    /** Precise claim about the listed formal owners, separate from the literature topic. */
    readonly formalScope: string;
    readonly status: HigherComputabilityItemStatus;
    readonly vol0Prereqs: readonly string[];
    readonly vol3Section?: string;
    readonly endashOwners: readonly LurieHaOwnerRef[];
    readonly constructiveBoundaryNote?: string;
}
export interface HigherComputabilityCatalog {
    readonly format: 'endash-higher-computability-map-v1';
    readonly sourceWork: {
        readonly author: string;
        readonly title: string;
        readonly edition: string;
        readonly companion?: string;
    };
    readonly items: readonly HigherComputabilityItem[];
}
export type LiterateBlockMode = 'check' | 'isolated' | 'invalid';
export interface LiterateEnBlock {
    readonly volumeSlug: string;
    readonly sourceId: string;
    readonly filePath: string;
    readonly blockIndex: number;
    readonly startLine: number;
    readonly mode: LiterateBlockMode;
    readonly rawInfo: string;
    readonly code: string;
}
export interface LiterateBlockResult {
    readonly block: LiterateEnBlock;
    readonly ok: boolean;
    readonly moduleId: string;
    readonly declaredNames: readonly string[];
    readonly outputs: readonly string[];
    readonly errorMessage?: string;
    readonly elapsedMs: number;
}
export type BookViolationCode = 'INVALID_SERIES_MANIFEST' | 'CYCLE_IN_VOLUME_DAG' | 'UPWARD_VOLUME_DEPENDENCY' | 'MISSING_REQUIRED_VOLUME' | 'MISSING_SOURCE_FILE' | 'MISSING_TOP_ANCHOR' | 'UNBALANCED_MATH_DELIMITER' | 'MALFORMED_MARKDOWN_TABLE' | 'BROKEN_INTERNAL_ANCHOR' | 'BROKEN_EVIDENCE_CLAIM' | 'ORPHAN_EVIDENCE_CLAIM' | 'MISSING_EVIDENCE_OWNER' | 'AXIOM_TAINTED_WITNESS' | 'MISSING_EVIDENCE_REVIEWER' | 'LITERATE_EN_BLOCK_FAILED' | 'LITERATE_EN_AXIOM_TAINTED' | 'LITERATE_EXPECTED_FAILURE_PASSED' | 'UPWARD_VOLUME_CITATION' | 'BROKEN_VOLUME_XREF' | 'BROKEN_HA_XREF' | 'BROKEN_KERODON_XREF' | 'BROKEN_STACKS_XREF' | 'BROKEN_CISINSKI_XREF' | 'BROKEN_MATHLIB_XREF' | 'BROKEN_SYMMETRY_XREF' | 'BROKEN_EGA_XREF' | 'BROKEN_SGA_XREF' | 'BROKEN_WEIL_XREF' | 'BROKEN_RH_XREF' | 'BROKEN_HCT_XREF' | 'BROKEN_EFF_XREF' | 'UNVERIFIED_HA_MAP_OWNER' | 'BROKEN_HA_MAP_SECTION' | 'UNVERIFIED_AG_MAP_OWNER' | 'BROKEN_AG_MAP_SECTION' | 'BROKEN_RH_SPINE_MAP' | 'BROKEN_HCT_CATALOG' | 'UNVERIFIED_HCT_OWNER' | 'AMBIGUOUS_RH_SPINE_STATUS' | 'MISSING_CERTIFIED_INSTANCE_SCOPE' | 'UNVERIFIED_RH_SPINE_OWNER' | 'UNDOCUMENTED_LITERATURE_BOUNDARY' | 'UNDOCUMENTED_BRIDGE_BOUNDARY' | 'ARTICLE_SHA256_DRIFT' | 'UNVERIFIED_INLINE_ENDASH_SYMBOL' | 'EPISTEMIC_CITATION_VIOLATION' | 'EXTERNAL_CDN_ASSET_FORBIDDEN';
export interface BookViolation {
    readonly code: BookViolationCode;
    readonly volumeSlug?: string;
    readonly filePath?: string;
    readonly line?: number;
    readonly message: string;
}
export interface CompiledSectionSummary {
    readonly id: string;
    readonly kind: BookSourceEntry['kind'];
    readonly path: string;
    readonly title: string;
    readonly topAnchor: string;
    readonly anchors: readonly string[];
    readonly evidenceIds: readonly string[];
    readonly literateBlockCount: number;
}
export interface CompiledVolumeSummary {
    readonly slug: string;
    readonly id: string;
    readonly volumeNumber: number;
    readonly title: string;
    readonly displayTitle: string;
    readonly editionVersion: string;
    readonly dependsOnVolumes: readonly string[];
    readonly sectionCount: number;
    readonly totalClaims: number;
    readonly checkedClaims: number;
    readonly literateBlocksChecked: number;
    readonly sections: readonly CompiledSectionSummary[];
}
export interface BookCheckReport {
    readonly ok: boolean;
    readonly seriesId: string;
    readonly seriesTitle: string;
    readonly volumes: readonly CompiledVolumeSummary[];
    readonly catalogStats: {
        readonly totalItems: number;
        readonly provedZeroAxiomItems: number;
        readonly plannedItems: number;
        readonly futureItems: number;
    };
    readonly agCatalogStats?: {
        readonly totalItems: number;
        readonly provedZeroAxiomItems: number;
        readonly plannedItems: number;
        readonly futureItems: number;
    };
    readonly rhCatalogStats?: {
        readonly totalItems: number;
        readonly provedZeroAxiomItems: number;
        readonly provedUniversalItems: number;
        readonly provedCertifiedInstanceItems: number;
        readonly classicalLiteratureBoundaryItems: number;
        readonly bridgeHypothesisBoundaryItems: number;
        readonly plannedItems: number;
    };
    readonly hctCatalogStats?: {
        readonly totalItems: number;
        readonly provedZeroAxiomItems: number;
        readonly plannedItems: number;
    };
    readonly literateResults: readonly LiterateBlockResult[];
    readonly violations: readonly BookViolation[];
    readonly elapsedMs: number;
}
export interface BookBuildResult {
    readonly report: BookCheckReport;
    readonly outDir: string;
    readonly writtenFiles: readonly string[];
}
export interface BookQueryMatch {
    readonly kind: 'section' | 'evidence' | 'ha-catalog' | 'ag-catalog' | 'rh-catalog' | 'hct-catalog' | 'literate-en';
    readonly volumeSlug?: string;
    readonly id: string;
    readonly title: string;
    readonly status?: string;
    readonly snippet: string;
    readonly owners?: readonly string[];
}
export interface BookQueryResult {
    readonly ok: boolean;
    readonly query: string;
    readonly count: number;
    readonly matches: readonly BookQueryMatch[];
}
