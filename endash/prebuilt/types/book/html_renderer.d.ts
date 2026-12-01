/**
 * Zero-CDN Static Multi-Volume Monograph & 3-Artefact Blueprint Renderer
 * (`endash/src/book/html_renderer.ts`, `0 LOC` TCB delta, `0` external HTTP assets).
 *
 * Emits:
 *   - `<outDir>/index.html`: Two-Volume Series Portal + Interactive SVG 3-Artefact
 *     Blueprint Graph (Volume 0 Foundations -> Lurie *Higher Algebra* Catalog ->
 *     Volume I Chapters & `0`-Axiom Witnesses) + client-side filter;
 *   - `<outDir>/<volSlug>/index.html`: Printable (`@page`) single-page volume reader
 *     with generated TOC (`<!-- generated:book-contents -->`), generated Evidence
 *     Register (`<!-- generated:book-evidence-table -->`), verified ```` ```en ```` blocks
 *     with *"Open in Playground"* hash links, and resolved `@vol0`/`@vol1`/`@ha`/`@kerodon`
 *     cross-reference pills;
 *   - `<outDir>/blueprint.json`: Structured 3-Artefact Blueprint graph JSON.
 */
import { CheckBookSeriesOptions } from './book_compiler';
import { BookBuildResult } from './schema';
export interface BuildBookSeriesOptions extends CheckBookSeriesOptions {
    readonly outDir: string;
}
export declare function escapeHtml(raw: string): string;
export declare function renderInlineFormatting(text: string, currentVolumeSlug: string): string;
/**
 * Audit generated HTML string to enforce **zero** external HTTP/HTTPS/protocol-relative
 * stylesheet, script, image, iframe, or CSS `@import` URLs (`NC-14c` / Phase B3 gate).
 */
export declare function findExternalAssetUrlsInHtml(html: string): readonly string[];
export declare function buildBookSeriesSite(options: BuildBookSeriesOptions): BookBuildResult;
