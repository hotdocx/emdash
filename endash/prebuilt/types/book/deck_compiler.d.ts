/**
 * 4th-Artefact Multi-Resolution Slidedeck Compiler, Dynamic Slice Assembler,
 * & Deterministic HyperFrames Exporter (`endash/src/book/deck_compiler.ts`,
 * `0 LOC` TCB delta, `0` external runtime dependencies).
 */
import '../module/node_fs_provider';
import { AssembledSlice, CompiledDeckUnit, DeckCheckReport, DeckPacingMode, DeckPacingProfile, DeckSeriesManifest, DeckSlide, DeckViolation, EmitHyperFramesOptions, HyperFramesBundle, NormalizedSlideTiming, PronunciationRule, SliceQuery } from './deck_schema';
export declare function normalizeSpokenNarration(narration: string, lexicon: readonly PronunciationRule[]): string;
export declare function computeSlideTiming(slide: DeckSlide, isBridgeIn: boolean, manifest: DeckSeriesManifest, unitId: string, filePath: string, violations: DeckViolation[]): NormalizedSlideTiming;
export declare const DEFAULT_DECK_PACING_PROFILE: DeckPacingProfile;
export declare function resolveDeckPaceMultiplier(mode: DeckPacingMode, profile?: DeckPacingProfile): number;
export interface CheckDeckSeriesOptions {
    readonly decksDir: string;
    readonly booksDir: string;
    readonly endashRoot?: string;
    readonly skipLiterateCheck?: boolean;
}
export declare function checkDeckSeries(options: CheckDeckSeriesOptions): DeckCheckReport;
/**
 * Dynamically assemble a multi-resolution presentation slice for a target arc/topic,
 * audience, and optional minute budget — without any pre-written global script.
 */
export declare function assembleDeckSlice(compiledUnits: readonly CompiledDeckUnit[], manifest: DeckSeriesManifest, query: SliceQuery): AssembledSlice;
/**
 * Emit a deterministic, self-contained HyperFrames project (`index.html` +
 * isolated `<template>` sub-compositions `compositions/<id>.html` +
 * `compositions/<id>.motion.json` sidecar assertions) for any assembled slice.
 */
export declare function emitHyperFramesBundle(slice: AssembledSlice, options?: EmitHyperFramesOptions): HyperFramesBundle;
