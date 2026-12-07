/**
 * Strongly-Typed Schemas for the `endash` 4th-Artefact Multi-Resolution
 * Slidedeck & Literate Slide-Book Compiler (`endash/src/book/deck_schema.ts`,
 * `0 LOC` TCB delta, `0` external runtime dependencies).
 */
import { LiterateBlockMode } from './schema';
export type DeckZoomLevel = 'L0' | 'L1' | 'L2';
export type DeckAudience = 'broad' | 'specialist' | 'formal-audit';
export type DeckEpistemicStatus = 'checked' | 'formal-consequence' | 'proved-0-axioms-universal' | 'proved-0-axioms-certified-instances' | 'classical-literature-boundary' | 'bridge-hypothesis-boundary' | 'mathematical-development' | 'research-boundary';
export type SlideKind = 'title' | 'theorem' | 'derivation' | 'diagram' | 'code-comparison' | 'epistemic-map';
export type SlideRevealMode = 'staggered' | 'instant';
export type DeckPacingMode = 'brisk' | 'seminar' | 'study' | 'deep';
export interface DeckPacingMultipliers {
    readonly brisk: number;
    readonly seminar: number;
    readonly study: number;
    readonly deep: number;
}
export interface DeckPacingProfile {
    readonly defaultMode: DeckPacingMode;
    readonly multipliers: DeckPacingMultipliers;
    readonly defaultPostSlideHoldSec?: number;
}
export type PosterRegionRef = 'hero' | 'bridge' | 'card-1' | 'card-2' | 'card-3' | 'card-4' | 'card-5' | 'card-6' | 'card-7' | 'card-8' | 'card-9';
export interface SlideDiagramNode {
    readonly name: string;
    readonly label: string;
    readonly left: number;
    readonly top: number;
}
export interface SlideDiagramArrow {
    readonly from: string;
    readonly to: string;
    readonly label?: string;
    readonly label_alignment?: 'over' | 'under' | 'left' | 'right';
    readonly curve?: number;
    readonly shift?: number;
    readonly style?: {
        readonly name?: 'arrow' | 'adjunction' | 'corner';
        readonly body?: {
            readonly name?: 'solid' | 'dashed' | 'dotted' | 'squiggly' | 'barred';
        };
        readonly head?: {
            readonly name?: 'normal' | 'epi' | 'none' | 'maps to' | 'harpoon';
        };
        readonly tail?: {
            readonly name?: 'none' | 'mono' | 'hook' | 'maps to';
        };
        readonly level?: number;
    };
}
export interface SlideDiagramSpec {
    readonly version?: number;
    readonly nodes: readonly SlideDiagramNode[];
    readonly arrows: readonly SlideDiagramArrow[];
}
export interface SlideFormula {
    readonly label?: string;
    readonly latex: string;
}
export interface SlideCodeBlock {
    readonly mode: LiterateBlockMode;
    readonly label: string;
    readonly code: string;
}
export interface DeckSlide {
    readonly id: string;
    readonly kind: SlideKind;
    readonly kicker?: string;
    readonly heading: string;
    readonly epistemicBadge?: DeckEpistemicStatus;
    readonly revealMode?: SlideRevealMode;
    readonly holdSec?: number;
    readonly posterCardRef?: PosterRegionRef;
    readonly bullets?: readonly string[];
    readonly formulas?: readonly SlideFormula[];
    readonly diagram?: SlideDiagramSpec;
    readonly codeBlocks?: readonly SlideCodeBlock[];
    readonly narration: string;
    readonly bookProse?: string;
    readonly crossRefs?: readonly string[];
}
export interface DeckUnit {
    readonly id: string;
    readonly level: DeckZoomLevel;
    readonly title: string;
    readonly summary: string;
    readonly volumeSlug: 'series' | 'vol0' | 'vol1' | 'vol2' | 'vol3';
    readonly sectionAnchor?: string;
    readonly evidenceIds: readonly string[];
    readonly rhSpineIds?: readonly string[];
    readonly hctIds?: readonly string[];
    readonly epistemicStatus: DeckEpistemicStatus;
    readonly audienceTags: readonly DeckAudience[];
    readonly requires: readonly string[];
    readonly introduces: readonly string[];
    readonly bridgeIn?: DeckSlide;
    readonly slides: readonly DeckSlide[];
}
export interface PronunciationRule {
    readonly token: string;
    readonly spoken: string;
    readonly kind: 'identifier' | 'math' | 'acronym';
}
export interface DeckPresetArc {
    readonly id: string;
    readonly title: string;
    readonly summary: string;
    readonly targetUnitIds: readonly string[];
    readonly recommendedAudience: DeckAudience;
    readonly recommendedMinutes: number;
}
export interface DeckSeriesManifest {
    readonly format: 'endash-deck-series-v1';
    readonly seriesId: string;
    readonly title: string;
    readonly voiceProfile: {
        readonly voiceId: string;
        readonly wordsPerMinute: number;
        readonly minSlideSec: number;
        readonly maxSlideSec: number;
    };
    readonly pacingProfile?: DeckPacingProfile;
    readonly lexicon: readonly PronunciationRule[];
    readonly presetArcs: readonly DeckPresetArc[];
    readonly unitFiles: readonly string[];
}
export type DeckViolationCode = 'INVALID_DECK_MANIFEST' | 'DUPLICATE_DECK_UNIT_ID' | 'MISSING_DECK_UNIT_FILE' | 'CYCLE_IN_CONCEPT_DAG' | 'BROKEN_VOLUME_OR_SECTION_ANCHOR' | 'BROKEN_DECK_EVIDENCE_ID' | 'BROKEN_DECK_RH_SPINE_ID' | 'BROKEN_DECK_HCT_ID' | 'INVALID_POSTER_CARD_REF' | 'EPISTEMIC_STATUS_OVERCLAIM' | 'MISSING_EPISTEMIC_BADGE_ON_THEOREM_SLIDE' | 'UNVERIFIED_INLINE_ENDASH_SYMBOL' | 'UNBALANCED_SLIDE_MATH' | 'TIMELINE_DEIXIS_IN_NARRATION' | 'RAW_TEX_IN_SPEECH' | 'RAW_TEX_IN_NARRATION' | 'SLIDE_PACING_OUT_OF_BOUNDS' | 'INVALID_DECK_PACING_CONFIG' | 'INVALID_SLIDE_DIAGRAM' | 'LITERATE_SLIDE_BLOCK_FAILED' | 'LITERATE_SLIDE_EXPECTED_FAILURE_PASSED' | 'EMPTY_SLIDE_DECK_UNIT';
export interface DeckViolation {
    readonly code: DeckViolationCode;
    readonly unitId?: string;
    readonly slideId?: string;
    readonly filePath?: string;
    readonly message: string;
}
export interface NormalizedSlideTiming {
    readonly slide: DeckSlide;
    readonly isBridgeIn: boolean;
    readonly spokenNarration: string;
    readonly wordCount: number;
    readonly durationSec: number;
}
export interface CompiledDeckUnit {
    readonly unit: DeckUnit;
    readonly filePath: string;
    readonly bridgeTiming?: NormalizedSlideTiming;
    readonly slideTimings: readonly NormalizedSlideTiming[];
    readonly baseDurationSec: number;
    readonly bridgeDurationSec: number;
    readonly literateCheckedCount: number;
    readonly unitSha256: string;
}
export interface DeckCheckReport {
    readonly ok: boolean;
    readonly seriesId: string;
    readonly unitCount: number;
    readonly slideCount: number;
    readonly literateBlocksChecked: number;
    readonly totalBaseDurationSec: number;
    readonly units: readonly CompiledDeckUnit[];
    readonly violations: readonly DeckViolation[];
    readonly elapsedMs: number;
}
export interface SliceQuery {
    readonly presetArcId?: string;
    readonly targetUnitIds?: readonly string[];
    readonly targetConcept?: string;
    readonly volumeSlug?: 'series' | 'vol0' | 'vol1' | 'vol2' | 'vol3';
    readonly audience: DeckAudience;
    readonly maxMinutes?: number;
}
export interface ScheduledDeckUnit {
    readonly unit: DeckUnit;
    readonly includeBridgeIn: boolean;
    readonly missingPrerequisites: readonly string[];
    readonly startSec: number;
    readonly durationSec: number;
    readonly endSec: number;
    readonly slides: readonly (NormalizedSlideTiming & {
        readonly absStartSec: number;
        readonly absEndSec: number;
    })[];
}
export interface AssembledSlice {
    readonly sliceId: string;
    readonly title: string;
    readonly audience: DeckAudience;
    readonly requestedMaxMinutes?: number;
    readonly totalDurationSec: number;
    readonly totalSlides: number;
    readonly bridgeCount: number;
    readonly units: readonly ScheduledDeckUnit[];
}
export interface SlideWordTiming {
    readonly text: string;
    readonly startMs: number;
    readonly endMs: number;
}
export interface SlideAudioOverride {
    readonly audioRelPath?: string;
    readonly durationSec: number;
    readonly pauseAfterSec?: number;
    readonly words?: readonly SlideWordTiming[];
}
export interface EmitHyperFramesOptions {
    readonly renderMath?: (latex: string, displayMode: boolean) => string;
    readonly audioBySlideKey?: Readonly<Record<string, SlideAudioOverride>>;
    readonly paceMode?: DeckPacingMode;
    readonly paceMultiplier?: number;
}
export interface HyperFramesBundle {
    readonly format: 'hyperframes-project-bundle-v1';
    readonly sliceId: string;
    readonly totalDurationSec: number;
    readonly rootHtml: string;
    readonly files: Readonly<Record<string, string>>;
    readonly sha256: string;
}
