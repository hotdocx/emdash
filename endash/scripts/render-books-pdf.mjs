#!/usr/bin/env node
/**
 * Zero-CDN KaTeX Monograph, Research Paper, & Overview Typesetter + Deterministic 6-PDF Exporter
 * (`endash/scripts/render-books-pdf.mjs`).
 *
 * Produces:
 *   - Offline KaTeX-typeset HTML in `<booksOutDir>/{index,vol0/index,vol1/index,vol2/index,vol3/index,paper/index,overview/index}.html`
 *     with local WOFF2 fonts (`<booksOutDir>/fonts/*.woff2`, `0` external CDN/HTTP URLs, `0` `.katex-error` spans);
 *   - Six deterministic, metadata-normalized, structure-ID-canonicalized, `qpdf`-compressed PDFs in `<pdfOutDir>/`:
 *       1. `endash-research-paper.pdf`
 *       2. `endash-overview-article.pdf`
 *       3. `endash-vol0-foundations.pdf`
 *       4. `endash-vol1-higher-algebra.pdf`
 *       5. `endash-vol2-algebraic-geometry.pdf`
 *       6. `endash-vol3-higher-computability.pdf`
 */

import { execFileSync } from 'node:child_process';
import crypto from 'node:crypto';
import { portableUri, visitPdfUris } from './portable-pdf-uris.mjs';
import fs from 'node:fs';
import http from 'node:http';
import { createRequire } from 'node:module';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const endashRoot = path.resolve(__dirname, '..');
const standalone = fs.existsSync(path.join(endashRoot, 'prebuilt/measurements.json'));
const parentRoot = path.resolve(endashRoot, '..');
const requireFrom = createRequire(import.meta.url);

function resolveToolModule(pkgName) {
  const searchPaths = [
    endashRoot,
    parentRoot,
    path.join(parentRoot, 'node_modules', '.pnpm'),
  ].filter((p) => fs.existsSync(p));
  const resolved = requireFrom.resolve(pkgName, { paths: searchPaths });
  return { mod: requireFrom(resolved), resolvedPath: resolved };
}

const { mod: katex, resolvedPath: katexEntry } = resolveToolModule('katex');
const { mod: playwrightMod } = resolveToolModule('playwright');
const { mod: pdfLib } = resolveToolModule('pdf-lib');

const rawCliArgs = process.argv.slice(2);
const posCliArgs = [];
let requestedPort = 0;
let htmlOnly = false;
let onlyTargetId = null;
for (let i = 0; i < rawCliArgs.length; i++) {
  if (rawCliArgs[i] === '--prepare-html') {
    htmlOnly = true;
  } else if (rawCliArgs[i] === '--port' && rawCliArgs[i + 1]) {
    requestedPort = Number(rawCliArgs[++i]);
  } else if (rawCliArgs[i] === '--only' && rawCliArgs[i + 1]) {
    onlyTargetId = rawCliArgs[++i];
  } else if (rawCliArgs[i].startsWith('--')) {
    throw new Error('Unknown or incomplete PDF option: ' + rawCliArgs[i]);
  } else {
    posCliArgs.push(rawCliArgs[i]);
  }
}

const booksOutDir = path.resolve(
  posCliArgs[0] ??
    (fs.existsSync(path.join(endashRoot, 'dist', 'books', 'index.html'))
      ? path.join(endashRoot, 'dist', 'books')
      : path.join(endashRoot, 'prebuilt', 'books')),
);
const pdfOutDir = path.resolve(posCliArgs[1] ?? path.join(booksOutDir, 'pdf'));

const overviewMdPath = fs.existsSync(path.join(endashRoot, 'public-docs', 'OVERVIEW_ARTICLE.md'))
  ? path.join(endashRoot, 'public-docs', 'OVERVIEW_ARTICLE.md')
  : path.join(endashRoot, 'OVERVIEW_ARTICLE.md');

const researchPaperMdPath = fs.existsSync(path.join(endashRoot, 'public-docs', 'RESEARCH_PAPER.md'))
  ? path.join(endashRoot, 'public-docs', 'RESEARCH_PAPER.md')
  : path.join(endashRoot, 'RESEARCH_PAPER.md');

if (!fs.existsSync(path.join(booksOutDir, 'index.html'))) {
  throw new Error(
    `Missing compiled HTML monograph at ${booksOutDir}/index.html (run 'node scripts/build.mjs' or 'endash book build' first)`,
  );
}
if (!fs.existsSync(overviewMdPath)) {
  throw new Error(`Missing overview Markdown source at ${overviewMdPath}`);
}
if (!fs.existsSync(researchPaperMdPath)) {
  throw new Error(`Missing research paper Markdown source at ${researchPaperMdPath}`);
}

// The private build prepares the exact HTML and fonts before sealing
// the receipt. A later PDF render reads those files without rewriting
// the verified site. An exported standalone checkout can rebuild its site.
const prepare = standalone || htmlOnly;

// The articles have separate edition metadata from the prover and books.
const paperSource = fs.readFileSync(researchPaperMdPath, 'utf8');
const overviewSource = fs.readFileSync(overviewMdPath, 'utf8');
const paperEdition = parseYamlFrontmatter(paperSource).frontmatter?.editionVersion;
const overviewEdition = /^- \*\*Manuscript Type\*\*: .+?\(\x60([^\x60]+)\x60, Public Edition\)/m.exec(overviewSource)?.[1];
for (const version of [paperEdition, overviewEdition]) {
  if (!version || !/^\d+\.\d+\.\d+$/.test(version)) throw new Error('Missing or invalid article edition');
}
const paperHeader = `Functorial Type Theory Without the Profunctor Ladder — endash Research Paper (${paperEdition})`;
const overviewHeader = `endash — Executive Overview Outline (${overviewEdition})`;
if (!htmlOnly) fs.mkdirSync(pdfOutDir, { recursive: true });

// ----------------------------------------------------------------------------
// 1. Copy local KaTeX WOFF2 fonts & prepare relative CSS (zero external URLs)
// ----------------------------------------------------------------------------
const katexDistDir = path.dirname(katexEntry);
const katexFontsSrc = path.join(katexDistDir, 'fonts');
const outFontsDir = path.join(booksOutDir, 'fonts');
if (prepare) fs.mkdirSync(outFontsDir, { recursive: true });

for (const f of fs.readdirSync(katexFontsSrc)) {
  if (f.endsWith('.woff2')) {
    const src = path.join(katexFontsSrc, f), font = path.join(outFontsDir, f);
    if (prepare) fs.copyFileSync(src, font);
    else if (!fs.readFileSync(src).equals(fs.readFileSync(font))) {
      throw new Error('[BOOK_FONT_DRIFT] ' + f);
    }
  }
}

const rawKatexCss = fs.readFileSync(path.join(katexDistDir, 'katex.min.css'), 'utf8');
function buildLocalKatexCss(fontsPrefix) {
  return rawKatexCss.replace(
    /url\(fonts\/([^)]+\.woff2)\)\s*format\(["']woff2["']\)(?:\s*,\s*url\(fonts\/[^)]+\)\s*format\([^)]+\))*/g,
    `url(${fontsPrefix}/$1) format("woff2")`,
  );
}

// ----------------------------------------------------------------------------
// 2. Unicode-safe LaTeX normalizer & fail-closed KaTeX HTML post-processor
// ----------------------------------------------------------------------------
const UNICODE_TEX_MAP = new Map([
  ['≃', '\\simeq '],
  ['≄', '\\not\\simeq '],
  ['≅', '\\cong '],
  ['≇', '\\ncong '],
  ['≡', '\\equiv '],
  ['≢', '\\not\\equiv '],
  ['∼', '\\sim '],
  ['≈', '\\approx '],
  ['≤', '\\le '],
  ['≥', '\\ge '],
  ['≠', '\\neq '],
  ['±', '\\pm '],
  ['∓', '\\mp '],
  ['·', '\\cdot '],
  ['⋯', '\\cdots '],
  ['…', '\\dots '],
  ['×', '\\times '],
  ['∘', '\\circ '],
  ['∙', '\\bullet '],
  ['⋆', '\\star '],
  ['⊛', '\\circledast '],
  ['⋊', '\\rtimes '],
  ['⋉', '\\ltimes '],
  ['⊣', '\\dashv '],
  ['⊢', '\\vdash '],
  ['⊥', '\\bot '],
  ['⊤', '\\top '],
  ['¬', '\\neg '],
  ['∀', '\\forall '],
  ['∃', '\\exists '],
  ['→', '\\to '],
  ['←', '\\leftarrow '],
  ['↦', '\\mapsto '],
  ['↪', '\\hookrightarrow '],
  ['↠', '\\twoheadrightarrow '],
  ['↔', '\\leftrightarrow '],
  ['⇒', '\\Rightarrow '],
  ['⇔', '\\Leftrightarrow '],
  ['∈', '\\in '],
  ['∉', '\\notin '],
  ['⊆', '\\subseteq '],
  ['⊂', '\\subset '],
  ['∪', '\\cup '],
  ['∩', '\\cap '],
  ['∅', '\\emptyset '],
  ['⊕', '\\oplus '],
  ['⊗', '\\otimes '],
  ['∧', '\\wedge '],
  ['∨', '\\vee '],
  ['∣', '\\mid '],
  ['∤', '\\nmid '],
  ['∞', '\\infty '],
  ['∂', '\\partial '],
  ['∇', '\\nabla '],
  ['√', '\\sqrt{}'],
  ['∑', '\\sum '],
  ['∏', '\\prod '],
  ['∫', '\\int '],
  ['⟨', '\\langle '],
  ['⟩', '\\rangle '],
  ['⟦', '\\llbracket '],
  ['⟧', '\\rrbracket '],
  ['♡', '\\heartsuit '],
  ['♥', '\\heartsuit '],
  ['□', '\\square '],
  ['◇', '\\Diamond '],
  ['ℓ', '\\ell '],
  ['ℕ', '\\mathbb{N}'],
  ['ℤ', '\\mathbb{Z}'],
  ['ℚ', '\\mathbb{Q}'],
  ['ℝ', '\\mathbb{R}'],
  ['ℂ', '\\mathbb{C}'],
  ['𝔽', '\\mathbb{F}'],
  ['ℙ', '\\mathbb{P}'],
  ['𝔸', '\\mathbb{A}'],
  ['𝐆', '\\mathbf{G}'],
  ['𝐱', '\\mathbf{x}'],
  ['𝐲', '\\mathbf{y}'],
  ['α', '\\alpha '],
  ['β', '\\beta '],
  ['γ', '\\gamma '],
  ['δ', '\\delta '],
  ['ε', '\\varepsilon '],
  ['ζ', '\\zeta '],
  ['η', '\\eta '],
  ['θ', '\\theta '],
  ['ι', '\\iota '],
  ['κ', '\\kappa '],
  ['λ', '\\lambda '],
  ['μ', '\\mu '],
  ['ν', '\\nu '],
  ['ξ', '\\xi '],
  ['π', '\\pi '],
  ['ρ', '\\rho '],
  ['σ', '\\sigma '],
  ['τ', '\\tau '],
  ['φ', '\\varphi '],
  ['χ', '\\chi '],
  ['ψ', '\\psi '],
  ['ω', '\\omega '],
  ['Δ', '\\Delta '],
  ['Γ', '\\Gamma '],
  ['Λ', '\\Lambda '],
  ['Ω', '\\Omega '],
  ['Φ', '\\Phi '],
  ['Π', '\\Pi '],
  ['Σ', '\\Sigma '],
  ['Θ', '\\Theta '],
  ['₀', '_0'],
  ['₁', '_1'],
  ['₂', '_2'],
  ['₃', '_3'],
  ['₄', '_4'],
  ['₅', '_5'],
  ['₆', '_6'],
  ['₇', '_7'],
  ['₈', '_8'],
  ['₉', '_9'],
  ['₊', '_+'],
  ['₋', '_-'],
  ['⁰', '^0'],
  ['¹', '^1'],
  ['²', '^2'],
  ['³', '^3'],
  ['⁴', '^4'],
  ['⁵', '^5'],
  ['⁶', '^6'],
  ['⁷', '^7'],
  ['⁸', '^8'],
  ['⁹', '^9'],
  ['ⁿ', '^n'],
]);

function unescapeHtml(str) {
  return str
    .replace(/&#39;/g, "'")
    .replace(/&#36;/g, '$')
    .replace(/&quot;/g, '"')
    .replace(/&gt;/g, '>')
    .replace(/&lt;/g, '<')
    .replace(/&amp;/g, '&');
}

function escapeHtml(str) {
  return str
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function slugifyHeading(raw) {
  return (
    raw
      .toLowerCase()
      .replace(/`+/g, '')
      .replace(/\$[^$]*\$/g, '')
      .replace(/[^a-z0-9]+/g, '-')
      .replace(/^-+|-+$/g, '') || 'section'
  );
}

function normalizeTexInput(rawTex) {
  const pre = rawTex.replace(/⁻¹/g, '^{-1}').replace(/⁻²/g, '^{-2}');
  let out = '';
  for (const ch of pre) {
    out += UNICODE_TEX_MAP.get(ch) ?? ch;
  }
  return out;
}

let renderedMathCount = 0;
const katexErrors = [];

function renderKatexSafe(rawEscapedTex, displayMode, contextLabel = 'unknown') {
  const decoded = normalizeTexInput(unescapeHtml(rawEscapedTex).trim());
  if (!decoded) return '';
  const rendered = katex.renderToString(decoded, {
    displayMode,
    throwOnError: false,
    strict: false,
    trust: false,
    output: 'htmlAndMathml',
  });
  if (rendered.includes('katex-error')) {
    katexErrors.push(`${contextLabel}: ${decoded.slice(0, 140)}`);
  }
  return rendered;
}

const PRINT_ENHANCEMENT_CSS = `
/* Publication & Print Typography Refinements */
.katex-display { margin: 0.85em 0; overflow-x: auto; overflow-y: hidden; }
.math-display { background: #f8fafc; border-left: 3px solid #94a3b8; padding: 0.45rem 0.9rem; margin: 0.95rem 0; }
.math-inline { font-style: normal; }
ol, ul { margin: 0.65rem 0 0.85rem; padding-left: 1.6rem; }
li { margin: 0.32rem 0; }
li > p { margin: 0.3rem 0; }
hr.thematic-sep { border: 0; border-top: 1px solid #cbd5e1; margin: 1.5rem 0; }
@page {
  size: letter;
  margin: 0.72in 0.65in 0.75in 0.65in;
}
@media print {
  header.topbar, aside.sidebar, .no-print { display: none !important; }
  body { background: #ffffff !important; color: #111827 !important; font-size: 10.1pt !important; line-height: 1.52 !important; }
  .layout { display: block !important; max-width: none !important; padding: 0 !important; margin: 0 !important; }
  main.reader { border: 0 !important; padding: 0 !important; border-radius: 0 !important; max-width: none !important; }
  pre {
    white-space: pre-wrap !important;
    word-break: break-word !important;
    overflow-x: visible !important;
    font-size: 7.8pt !important;
    line-height: 1.36 !important;
    padding: 0.55rem 0.7rem !important;
    border: 1px solid #cbd5e1 !important;
  }
  table { font-size: 8.1pt !important; table-layout: auto !important; width: 100% !important; word-break: break-word !important; }
  th, td { padding: 0.32rem 0.45rem !important; overflow-wrap: break-word !important; }
  tr[id^="ev-"] > td:nth-child(2) { white-space: nowrap !important; word-break: normal !important; overflow-wrap: normal !important; }
  /* Long owner identifiers must not squeeze a reviewer into a single
     column of letters when the evidence register spans several pages. */
  table:has(tr[id^="ev-"]) { table-layout: fixed !important; }
  table:has(tr[id^="ev-"]) th:nth-child(1) { width: 14%; }
  table:has(tr[id^="ev-"]) th:nth-child(2) { width: 13%; }
  table:has(tr[id^="ev-"]) th:nth-child(3) { width: 25%; }
  table:has(tr[id^="ev-"]) th:nth-child(4) { width: 29%; }
  table:has(tr[id^="ev-"]) td { overflow-wrap: anywhere !important; }
  /* Print has no horizontal scrollbar. KaTeX separates a display into
     indivisible bases at mathematical breakpoints. Leave those bases
     intact, allow a line break between them and reserve room for tags. */
  .math-display, .math-display .katex-display { overflow: visible !important; }
  .katex-display > .katex, .katex-display > .katex > .katex-html { white-space: normal !important; }
  .katex-display > .katex > .katex-html:has(> .tag) { padding-inline: 3.75em; }
  .en-literate-card, blockquote { break-inside: avoid-page; }
  h1, h2, h3, h4 { break-after: avoid-page; }
  .book-cover-page {
    width: 100% !important;
    height: 9.45in !important;
    min-height: 0 !important;
    margin: 0 !important;
    padding: 0 0.45in !important;
    border-bottom: 0 !important;
    background: #ffffff !important;
    display: flex !important;
    flex-direction: column !important;
    justify-content: center !important;
    align-items: center !important;
    box-sizing: border-box !important;
    break-inside: avoid-page !important;
    break-after: page !important;
    page-break-after: always !important;
  }
  .book-cover-page .cover-title {
    font-family: Georgia, "Times New Roman", Times, serif !important;
    font-size: 25pt !important;
    font-weight: 700 !important;
    line-height: 1.2 !important;
    color: #1f2328 !important;
    max-width: 20ch !important;
    margin: 0 auto 0.52in !important;
  }
  .book-cover-page .cover-authors {
    font-family: Georgia, "Times New Roman", Times, serif !important;
    font-size: 13.5pt !important;
    color: #24292f !important;
    margin: 0 auto 0.22in !important;
  }
  .book-cover-page .cover-edition {
    font-family: system-ui, -apple-system, sans-serif !important;
    font-size: 9.8pt !important;
    color: #57606a !important;
  }
  section.book-section + hr.section-sep { display: none !important; }
  section.book-section > h1:first-child,
  section.book-section > .anchor-target:first-child + h1,
  .book-cover-page + section.book-section > h1 {
    break-before: auto !important;
    page-break-before: auto !important;
  }
  section.book-section + hr.section-sep + section.book-section,
  section.book-section + section.book-section {
    break-before: page !important;
    page-break-before: always !important;
  }
}
`;

function upgradeHtmlFileWithKatex(htmlPath, fontsRelPrefix) {
  const relLabel = path.relative(booksOutDir, htmlPath);
  let html = fs.readFileSync(htmlPath, 'utf8');
  html = html.replace(/@page\s+:first\s*\{[^}]*\}/g, '');
  html = html.replace(/<div class="math-display">([\s\S]*?)<\/div>/g, (full, inner) =>
    inner.trimStart().startsWith('<span class="katex')
      ? full
      : `<div class="math-display">${renderKatexSafe(inner, true, relLabel)}</div>`,
  );
  html = html.replace(/<span class="math-inline">([\s\S]*?)<\/span>/g, (full, inner) =>
    inner.trimStart().startsWith('<span class="katex')
      ? full
      : `<span class="math-inline">${renderKatexSafe(inner, false, relLabel)}</span>`,
  );
  const katexCssBlock = `<style>/* katex-local-injected */\n${buildLocalKatexCss(
    fontsRelPrefix,
  )}\n${PRINT_ENHANCEMENT_CSS}</style>`;
  if (html.includes('/* katex-local-injected */')) {
    html = html.replace(/<style>\/\*\s*katex-local-injected\s*\*\/[\s\S]*?<\/style>/, () => katexCssBlock);
  } else {
    html = html.replace('</head>', `${katexCssBlock}\n</head>`);
  }
  html = html.replace(/@(<a\s+href=)/g, '$1');
  fs.writeFileSync(htmlPath, html, 'utf8');
}

// ----------------------------------------------------------------------------
// 3. CommonMark-faithful Markdown Article / Research Paper -> Zero-CDN HTML
// ----------------------------------------------------------------------------
function parseYamlFrontmatter(mdSource) {
  const m = /^---\r?\n([\s\S]*?)\r?\n---\r?\n([\s\S]*)$/.exec(mdSource);
  if (!m) return { frontmatter: null, body: mdSource };
  const fm = {};
  for (const line of m[1].split(/\r?\n/)) {
    const kv = /^([A-Za-z0-9_-]+):\s*(.+)$/.exec(line.trim());
    if (!kv) continue;
    let val = kv[2].trim();
    if ((val.startsWith('"') && val.endsWith('"')) || (val.startsWith("'") && val.endsWith("'"))) {
      val = val.slice(1, -1);
    }
    fm[kv[1]] = val;
  }
  return { frontmatter: fm, body: m[2] };
}

function isThematicBreak(trimmed) {
  return /^(?:-\s*-\s*-[- \t]*|\*\s*\*\s*\*[* \t]*|_\s*_\s*_[_ \t]*)$/.test(trimmed);
}

function matchListMarker(line) {
  const m = /^(\s*)([-*+]|\d+[.)])(\s+)(.*)$/.exec(line);
  if (!m) return null;
  const indent = m[1].length;
  const tok = m[2];
  const ordered = /^\d/.test(tok);
  const startNum = ordered ? Number.parseInt(tok, 10) : 1;
  return {
    indent,
    ordered,
    startNum,
    markerWidth: indent + tok.length + m[3].length,
    rest: m[4] ?? '',
  };
}

function isArticleBlockStartLine(line) {
  const t = line.trim();
  if (t === '') return true;
  if (isThematicBreak(t)) return true;
  if (/^#{1,6}\s+/.test(t)) return true;
  if (/^(`{3,}|~{3,})/.test(t)) return true;
  if (t.startsWith('>')) return true;
  if (t.startsWith('<!--')) return true;
  if (t.startsWith('$$')) return true;
  if (t.startsWith('|') && t.endsWith('|')) return true;
  const lm = matchListMarker(line);
  if (lm !== null && (!lm.ordered || lm.startNum === 1)) return true;
  return false;
}

function renderMarkdownArticleToHtml(mdSource, options) {
  const { label, fallbackTitle } = options;
  const { frontmatter, body } = parseYamlFrontmatter(mdSource);
  const usedSlugs = new Map();

  function allocSlug(rawHeading) {
    const base = slugifyHeading(rawHeading);
    const prev = usedSlugs.get(base) ?? 0;
    usedSlugs.set(base, prev + 1);
    return prev === 0 ? base : `${base}-${prev + 1}`;
  }

  function formatInline(raw) {
    const codeSlots = [];
    let work = raw.replace(/(?<!`)(`+)(?!`)([\s\S]*?)(?<!`)\1(?!`)/g, (_m, _ticks, rawCode) => {
      let normalized = rawCode.replace(/\r?\n/g, ' ');
      if (
        normalized.length >= 2 &&
        normalized.startsWith(' ') &&
        normalized.endsWith(' ') &&
        normalized.trim() !== ''
      ) {
        normalized = normalized.slice(1, -1);
      }
      const idx = codeSlots.length;
      codeSlots.push(`<code>${escapeHtml(normalized)}</code>`);
      return `\u0000CODE${idx}\u0000`;
    });

    work = work.replace(/\\\$/g, '\u0000ESCDOLLAR\u0000');

    const dmathSlots = [];
    work = work.replace(/\$\$([\s\S]+?)\$\$/g, (_m, tex) => {
      const idx = dmathSlots.length;
      dmathSlots.push(`<div class="math-display">${renderKatexSafe(escapeHtml(tex.trim()), true, label)}</div>`);
      return `\u0000DMATH${idx}\u0000`;
    });

    const mathSlots = [];
    work = work.replace(/\$(?!\$)([^$]+?)\$(?!\$)/g, (_m, tex) => {
      const idx = mathSlots.length;
      mathSlots.push(`<span class="math-inline">${renderKatexSafe(escapeHtml(tex), false, label)}</span>`);
      return `\u0000MATH${idx}\u0000`;
    });

    const anchorSlots = [];
    work = work.replace(/<a\s+id="([A-Za-z0-9_.:-]+)"\s*><\/a>/g, (_m, aid) => {
      const idx = anchorSlots.length;
      anchorSlots.push(`<span id="${escapeHtml(aid)}" class="anchor-target"></span>`);
      return `\u0000ANCHOR${idx}\u0000`;
    });

    work = escapeHtml(work);
    work = work.replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, '<a href="$2">$1</a>');
    work = work.replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
    work = work.replace(/\*([^*]+)\*/g, '<em>$1</em>');

    work = work.replace(/\u0000ANCHOR(\d+)\u0000/g, (_m, k) => anchorSlots[Number(k)] ?? '');
    work = work.replace(/\u0000DMATH(\d+)\u0000/g, (_m, k) => dmathSlots[Number(k)] ?? '');
    work = work.replace(/\u0000MATH(\d+)\u0000/g, (_m, k) => mathSlots[Number(k)] ?? '');
    work = work.replace(/\u0000CODE(\d+)\u0000/g, (_m, k) => codeSlots[Number(k)] ?? '');
    work = work.replace(/\u0000ESCDOLLAR\u0000/g, '&#36;');
    return work;
  }

  function renderLines(lines) {
    const out = [];
    let i = 0;

    while (i < lines.length) {
      const line = lines[i];
      const trimmed = line.trim();
      if (trimmed === '') {
        i++;
        continue;
      }
      if (trimmed.startsWith('<!--')) {
        while (i < lines.length && !lines[i].includes('-->')) i++;
        if (i < lines.length) i++;
        continue;
      }
      if (isThematicBreak(trimmed)) {
        out.push('<hr class="thematic-sep" />');
        i++;
        continue;
      }
      const fenceM = /^(\s*)(`{3,}|~{3,})([^\s`~]*)/.exec(line);
      if (fenceM) {
        const ticks = fenceM[2];
        const fChar = ticks[0];
        const lang = (fenceM[3] ?? '').trim();
        const closeRe = new RegExp(`^\\s*${fChar}{${ticks.length},}\\s*$`);
        const buf = [];
        i++;
        while (i < lines.length && !closeRe.test(lines[i])) {
          buf.push(lines[i]);
          i++;
        }
        if (i < lines.length) i++;
        out.push(`<pre><code class="lang-${escapeHtml(lang || 'text')}">${escapeHtml(buf.join('\n'))}</code></pre>`);
        continue;
      }
      const singleDisp = /^\$\$(.+?)\$\$$/.exec(trimmed);
      if (singleDisp) {
        out.push(`<div class="math-display">${renderKatexSafe(escapeHtml(singleDisp[1].trim()), true, label)}</div>`);
        i++;
        continue;
      }
      if (trimmed.startsWith('$$')) {
        const buf = [];
        const firstRest = trimmed.slice(2).trim();
        if (firstRest !== '') buf.push(firstRest);
        i++;
        while (i < lines.length) {
          const ct = lines[i].trim();
          if (ct === '$$') {
            i++;
            break;
          }
          if (ct.endsWith('$$')) {
            buf.push(ct.slice(0, -2));
            i++;
            break;
          }
          buf.push(lines[i]);
          i++;
        }
        out.push(`<div class="math-display">${renderKatexSafe(escapeHtml(buf.join('\n')), true, label)}</div>`);
        continue;
      }
      const hM = /^\s*(#{1,6})\s+(.+)$/.exec(line);
      if (hM) {
        const lvl = Math.min(4, hM[1].length);
        const rawH = hM[2].trim();
        const slug = allocSlug(rawH);
        out.push(`<h${lvl} id="${escapeHtml(slug)}">${formatInline(rawH)}</h${lvl}>`);
        i++;
        continue;
      }
      if (trimmed.startsWith('|') && trimmed.endsWith('|')) {
        const tLines = [];
        while (i < lines.length && lines[i].trim().startsWith('|') && lines[i].trim().endsWith('|')) {
          tLines.push(lines[i].trim());
          i++;
        }
        if (tLines.length >= 2) {
          const splitRow = (r) => {
            const inner = r.slice(1, -1);
            const cells = [];
            let cur = '';
            let inTicks = 0;
            let inMath = false;
            for (let k = 0; k < inner.length; k++) {
              const ch = inner[k];
              if (ch === '\\' && k + 1 < inner.length && inTicks === 0) {
                const nxt = inner[k + 1];
                if (nxt === '|') {
                  cur += '|';
                  k++;
                  continue;
                }
                cur += ch + nxt;
                k++;
                continue;
              }
              if (ch === '`' && !inMath) {
                let run = 1;
                while (k + run < inner.length && inner[k + run] === '`') run++;
                if (inTicks === 0) inTicks = run;
                else if (inTicks === run) inTicks = 0;
                cur += '`'.repeat(run);
                k += run - 1;
                continue;
              }
              if (ch === '$' && inTicks === 0) {
                inMath = !inMath;
                cur += ch;
                continue;
              }
              if (ch === '|' && inTicks === 0 && !inMath) {
                cells.push(cur.trim());
                cur = '';
                continue;
              }
              cur += ch;
            }
            cells.push(cur.trim());
            return cells;
          };
          const heads = splitRow(tLines[0]);
          const rows = tLines.slice(2).map(splitRow);
          out.push(
            `<table><thead><tr>${heads.map((h) => `<th>${formatInline(h)}</th>`).join('')}</tr></thead><tbody>${rows
              .map((r) => `<tr>${r.map((c) => `<td>${formatInline(c)}</td>`).join('')}</tr>`)
              .join('')}</tbody></table>`,
          );
        }
        continue;
      }
      if (trimmed.startsWith('>')) {
        const bqLines = [];
        while (i < lines.length && lines[i].trim().startsWith('>')) {
          bqLines.push(lines[i].trim().replace(/^>\s?/, ''));
          i++;
        }
        out.push(`<blockquote>\n${renderLines(bqLines)}\n</blockquote>`);
        continue;
      }
      const firstItem = matchListMarker(line);
      if (firstItem) {
        const baseIndent = firstItem.indent;
        const ordered = firstItem.ordered;
        const startNum = firstItem.startNum;
        const tag = ordered ? 'ol' : 'ul';
        const itemsHtml = [];

        while (i < lines.length) {
          const curMarker = matchListMarker(lines[i]);
          if (
            !curMarker ||
            curMarker.ordered !== ordered ||
            Math.abs(curMarker.indent - baseIndent) > 1
          ) {
            break;
          }
          const stripCols = curMarker.markerWidth;
          const itemLines = [curMarker.rest];
          i++;

          let inFenceChar = '';
          let inFenceLen = 0;
          let inMathBlock = false;

          while (i < lines.length) {
            const nl = lines[i];
            const nt = nl.trim();

            if (inFenceLen > 0) {
              itemLines.push(nl.slice(Math.min(stripCols, (/^\s*/.exec(nl)?.[0].length ?? 0))));
              if (new RegExp(`^\\s*${inFenceChar}{${inFenceLen},}\\s*$`).test(nl)) inFenceLen = 0;
              i++;
              continue;
            }
            if (inMathBlock) {
              itemLines.push(nl.slice(Math.min(stripCols, (/^\s*/.exec(nl)?.[0].length ?? 0))));
              if (nt === '$$' || nt.endsWith('$$')) inMathBlock = false;
              i++;
              continue;
            }
            if (nt === '') {
              let k = i + 1;
              while (k < lines.length && lines[k].trim() === '') k++;
              if (k >= lines.length) break;
              const nextLine = lines[k];
              const nextIndent = /^\s*/.exec(nextLine)?.[0].length ?? 0;
              const nextMarker = matchListMarker(nextLine);
              if (
                nextMarker &&
                Math.abs(nextMarker.indent - baseIndent) <= 1 &&
                nextMarker.ordered === ordered
              ) {
                i = k;
                break;
              }
              if (nextIndent >= baseIndent + 2) {
                itemLines.push('');
                i++;
                continue;
              }
              break;
            }
            const nlIndent = /^\s*/.exec(nl)?.[0].length ?? 0;
            const nextMarker = matchListMarker(nl);
            if (nextMarker && nextMarker.indent <= baseIndent + 1) break;
            if (
              nlIndent <= baseIndent &&
              (isThematicBreak(nt) ||
                /^#{1,6}\s+/.test(nt) ||
                nt.startsWith('<!--') ||
                (nt.startsWith('|') && nt.endsWith('|')) ||
                nt.startsWith('>') ||
                /^(`{3,}|~{3,})/.test(nt))
            ) {
              break;
            }
            const fOpen = /^(\s*)(`{3,}|~{3,})/.exec(nl);
            if (fOpen) {
              inFenceChar = fOpen[2][0];
              inFenceLen = fOpen[2].length;
            } else if (nt.startsWith('$$') && !/^\$\$.+\$\$$/.test(nt)) {
              inMathBlock = true;
            }
            itemLines.push(nl.slice(Math.min(stripCols, nlIndent)));
            i++;
          }

          const hasSubBlocks = itemLines.some((il, idx) => {
            const it = il.trim();
            if (it === '') return true;
            const subLm = idx > 0 ? matchListMarker(il) : null;
            if (subLm !== null && (!subLm.ordered || subLm.startNum === 1)) return true;
            if (/^(`{3,}|~{3,})/.test(it)) return true;
            if (it.startsWith('$$')) return true;
            if (it.startsWith('>')) return true;
            if (it.startsWith('|') && it.endsWith('|')) return true;
            return false;
          });

          if (!hasSubBlocks) {
            const joined = itemLines.map((s) => s.trim()).filter(Boolean).join(' ');
            itemsHtml.push(`<li>${formatInline(joined)}</li>`);
          } else {
            itemsHtml.push(`<li>\n${renderLines(itemLines)}\n</li>`);
          }
        }

        const startAttr = ordered && startNum !== 1 ? ` start="${startNum}"` : '';
        out.push(`<${tag}${startAttr}>\n${itemsHtml.join('\n')}\n</${tag}>`);
        continue;
      }

      const pLines = [];
      while (i < lines.length && !isArticleBlockStartLine(lines[i])) {
        pLines.push(lines[i].trim());
        i++;
      }
      if (pLines.length > 0) {
        out.push(`<p>${formatInline(pLines.join(' '))}</p>`);
      } else {
        out.push(`<p>${formatInline(lines[i].trim())}</p>`);
        i++;
      }
    }
    return out.join('\n');
  }

  const pageTitle = frontmatter?.title || fallbackTitle;
  const paperHeaderHtml = frontmatter?.title
    ? `<header class="paper-title-block">
      <h1 class="paper-title">${formatInline(frontmatter.title)}</h1>
      <div class="paper-authors">${escapeHtml(frontmatter.authors || 'The emdash and endash contributors')}</div>
      <div class="paper-meta">${escapeHtml(
        [
          frontmatter.edition,
          frontmatter.editionVersion ? `version ${frontmatter.editionVersion}` : '',
          frontmatter.publicationDate,
        ]
          .filter(Boolean)
          .join(' / '),
      )}</div>
    </header>`
    : '';

  const renderedBody = renderLines(body.split(/\r?\n/));

  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>${escapeHtml(pageTitle)}</title>
  <style>
    body { margin: 0; background: #faf9f6; color: #1b1f24; font-family: Georgia, "Times New Roman", serif; line-height: 1.62; font-size: 16px; }
    main.reader { max-width: 900px; margin: 0 auto; background: #ffffff; padding: 2.2rem 2.6rem; }
    header.paper-title-block { text-align: center; padding: 0.4rem 0 1.35rem; margin-bottom: 1.35rem; border-bottom: 2px solid #cbd5e1; }
    header.paper-title-block h1.paper-title { font-family: Georgia, "Times New Roman", Times, serif; font-size: 1.82rem; font-weight: 700; line-height: 1.24; color: #0f172a; border-bottom: 0; padding-bottom: 0; margin: 0 auto 0.85rem; max-width: 34ch; }
    header.paper-title-block .paper-authors { font-family: Georgia, "Times New Roman", Times, serif; font-size: 1.12rem; color: #1e293b; margin-bottom: 0.35rem; }
    header.paper-title-block .paper-meta { font-family: system-ui, -apple-system, sans-serif; font-size: 0.86rem; color: #64748b; }
    h1, h2, h3, h4 { font-family: system-ui, -apple-system, sans-serif; color: #0f172a; line-height: 1.26; }
    h1 { font-size: 1.55rem; border-bottom: 2px solid #d8dee4; padding-bottom: 0.4rem; margin-top: 1.9rem; }
    main.reader > h1:first-child { margin-top: 0; font-size: 1.72rem; }
    h2 { font-size: 1.26rem; margin-top: 1.65rem; }
    h3 { font-size: 1.06rem; margin-top: 1.25rem; }
    blockquote { margin: 1rem 0; padding: 0.65rem 1rem; border-left: 4px solid #1d4ed8; background: #eff6ff; border-radius: 0 6px 6px 0; font-size: 0.94em; }
    code { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 0.87em; background: #f1f5f9; padding: 0.1rem 0.3rem; border-radius: 4px; }
    pre { background: #0f172a; color: #f8fafc; padding: 0.85rem 1rem; border-radius: 6px; overflow-x: auto; font-size: 0.84rem; line-height: 1.45; }
    pre code { background: transparent; padding: 0; color: inherit; }
    table { width: 100%; border-collapse: collapse; margin: 1rem 0; font-size: 0.88rem; }
    th, td { border: 1px solid #d8dee4; padding: 0.42rem 0.58rem; text-align: left; vertical-align: top; }
    th { background: #f1f5f9; font-family: system-ui, sans-serif; }
    a { color: #1d4ed8; text-decoration: none; }
    /* katex-local-injected */
    ${buildLocalKatexCss('../fonts')}
    ${PRINT_ENHANCEMENT_CSS}
    @media print {
      main.reader { max-width: none !important; padding: 0 !important; }
      h1 { break-before: auto !important; page-break-before: auto !important; }
      header.paper-title-block h1.paper-title { font-size: 18.5pt !important; max-width: 34ch !important; }
    }
  </style>
</head>
<body>
  <main class="reader">
    ${paperHeaderHtml}
    ${renderedBody}
  </main>
</body>
</html>
`;
}

if (prepare) {
  upgradeHtmlFileWithKatex(path.join(booksOutDir, 'index.html'), './fonts');
  for (const slug of ['vol0', 'vol1', 'vol2', 'vol3']) {
    const p = path.join(booksOutDir, slug, 'index.html');
    if (fs.existsSync(p)) {
      upgradeHtmlFileWithKatex(p, '../fonts');
    }
  }

  const overviewHtmlDir = path.join(booksOutDir, 'overview');
  fs.mkdirSync(overviewHtmlDir, { recursive: true });
  fs.writeFileSync(
    path.join(overviewHtmlDir, 'index.html'),
    renderMarkdownArticleToHtml(overviewSource, {
      label: 'overview/index.html',
      fallbackTitle: overviewHeader,
    }),
    'utf8',
  );

  const paperHtmlDir = path.join(booksOutDir, 'paper');
  fs.mkdirSync(paperHtmlDir, { recursive: true });
  fs.writeFileSync(
    path.join(paperHtmlDir, 'index.html'),
    renderMarkdownArticleToHtml(paperSource, {
      label: 'paper/index.html',
      fallbackTitle: paperHeader,
    }),
    'utf8',
  );
}

if (katexErrors.length > 0) {
  throw new Error(
    `KaTeX rendering failed on ${katexErrors.length} expression(s):\n- ${katexErrors.slice(0, 10).join('\n- ')}`,
  );
}

// Verify zero external HTTP/CDN asset references across all generated HTML files
const extUrlRe =
  /<(?:script|img|iframe|link)\b[^>]*\b(?:src|href)\s*=\s*["']((?:https?:)?\/\/[^"']+)["']|url\(\s*["']?((?:https?:)?\/\/[^"')]+)["']?\s*\)/gi;
for (const rel of [
  'index.html',
  'vol0/index.html',
  'vol1/index.html',
  'vol2/index.html',
  'vol3/index.html',
  'overview/index.html',
  'paper/index.html',
]) {
  const full = path.join(booksOutDir, rel);
  const content = fs.readFileSync(full, 'utf8');
  if (!rel.startsWith('paper/') && !rel.startsWith('overview/') && !content.includes('/* katex-local-injected */')) {
    throw new Error('[BOOK_HTML_NOT_PREPARED] ' + rel);
  }
  renderedMathCount += (content.match(/<span class="katex">/g) ?? []).length;
  extUrlRe.lastIndex = 0;
  const m = extUrlRe.exec(content);
  if (m) {
    throw new Error(`Forbidden external asset URL '${m[1] || m[2]}' in ${rel}`);
  }
}

// ----------------------------------------------------------------------------
if (htmlOnly) {
  console.log('[endash books] prepared seven HTML documents with ' + renderedMathCount + ' math expressions');
  process.exit(0);
}
const { sourceSha256, fullBookAudit } = JSON.parse(fs.readFileSync(path.join(endashRoot,
  standalone ? 'prebuilt' : 'dist', 'measurements.json'), 'utf8'));
if (!/^[a-f0-9]{64}$/.test(sourceSha256)) throw new Error('Expected a completed book build');

// ----------------------------------------------------------------------------
// 4. Ephemeral Local Static Server + Playwright Chromium -> `pdf-lib` -> `qpdf`
// ----------------------------------------------------------------------------
const MIME_BY_EXT = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.woff2': 'font/woff2',
  '.svg': 'image/svg+xml',
};

function startStaticServer(rootDir, port) {
  return new Promise((resolve, reject) => {
    const srv = http.createServer((req, res) => {
      const reqUrl = new URL(req.url ?? '/', 'http://127.0.0.1');
      let rel = decodeURIComponent(reqUrl.pathname).replace(/^\/+/, '');
      if (!rel || rel.endsWith('/')) rel += 'index.html';
      const abs = path.resolve(rootDir, rel);
      if (!abs.startsWith(rootDir) || !fs.existsSync(abs) || !fs.statSync(abs).isFile()) {
        res.writeHead(404);
        res.end('Not found');
        return;
      }
      const ext = path.extname(abs).toLowerCase();
      res.writeHead(200, { 'Content-Type': MIME_BY_EXT[ext] ?? 'application/octet-stream' });
      res.end(fs.readFileSync(abs));
    });
    srv.on('error', reject);
    srv.listen(port, '127.0.0.1', () => {
      const addr = srv.address();
      resolve({
        baseUrl: `http://127.0.0.1:${addr.port}`,
        close: () => new Promise((r) => srv.close(() => r())),
      });
    });
  });
}

function canonicalizeStructureNodeIds(pdf) {
  const { PDFArray, PDFDict, PDFHexString, PDFStream, PDFString } = pdfLib;
  const pattern = /^node\d{8}$/;
  const identifiers = new Set();

  const visit = (object, seen, replace) => {
    if (!object || seen.has(object)) return;
    if (typeof object === 'object') seen.add(object);
    if (object instanceof PDFString || object instanceof PDFHexString) {
      const identifier = object.decodeText();
      if (!pattern.test(identifier)) return;
      identifiers.add(identifier);
      if (replace) return replace(identifier, object);
      return;
    }
    if (object instanceof PDFArray) {
      for (let idx = 0; idx < object.size(); idx++) {
        const val = object.get(idx);
        const rep = visit(val, seen, replace);
        if (rep) object.set(idx, rep);
      }
      return;
    }
    if (object instanceof PDFDict) {
      for (const [key, val] of object.entries()) {
        const rep = visit(val, seen, replace);
        if (rep) object.set(key, rep);
      }
      return;
    }
    if (object instanceof PDFStream) visit(object.dict, seen, replace);
  };

  for (const [, object] of pdf.context.enumerateIndirectObjects()) {
    visit(object, new Set(), null);
  }
  const ordered = [...identifiers].sort((a, b) => Number(a.slice(4)) - Number(b.slice(4)));
  const canonical = new Map(
    ordered.map((id, idx) => [id, `node${String(idx + 1).padStart(8, '0')}`]),
  );
  const replace = (id, orig) => {
    const norm = canonical.get(id);
    return orig instanceof PDFHexString ? PDFHexString.fromText(norm) : PDFString.of(norm);
  };
  for (const [ref, object] of pdf.context.enumerateIndirectObjects()) {
    const rep = visit(object, new Set(), replace);
    if (rep) pdf.context.assign(ref, rep);
  }
}

async function normalizeAndCanonicalizePdf(rawPdfPath, destPdfPath, meta) {
  const { PDFDocument, PDFName, rgb } = pdfLib;
  const fixedDate = new Date('2026-12-01T00:00:00.000Z');
  const doc = await PDFDocument.load(fs.readFileSync(rawPdfPath), { updateMetadata: false });
  doc.catalog.delete(PDFName.of('Metadata'));
  doc.setTitle(meta.title);
  doc.setAuthor('The emdash and endash contributors');
  doc.setSubject(meta.subject);
  doc.setKeywords(meta.keywords);
  doc.setCreator('endash deterministic monograph pipeline');
  doc.setProducer('endash + KaTeX + Chromium + pdf-lib + qpdf');
  doc.setCreationDate(fixedDate);
  doc.setModificationDate(fixedDate);

  // On book cover pages (`hasCoverPage === true`), mask out Chromium's running header & footer
  // strips at the very top (`y >= 742`) and bottom (`y <= 52`) of Page 1 so the cover page is
  // pure white and centered exactly like `emdash-book.pdf`, while Pages 2..N retain running headers/footers.
  if (meta.hasCoverPage && doc.getPageCount() >= 1) {
    const coverPage = doc.getPage(0);
    const { width, height } = coverPage.getSize();
    coverPage.drawRectangle({
      x: 0,
      y: height - 54,
      width,
      height: 54,
      color: rgb(1, 1, 1),
      borderWidth: 0,
    });
    coverPage.drawRectangle({
      x: 0,
      y: 0,
      width,
      height: 54,
      color: rgb(1, 1, 1),
      borderWidth: 0,
    });
  }

  canonicalizeStructureNodeIds(doc);
  visitPdfUris(doc, pdfLib, text => portableUri(text, PDF_TARGETS));

  const tmpNorm = `${rawPdfPath}.norm.pdf`;
  const tmpOpt = `${rawPdfPath}.opt.pdf`;
  fs.writeFileSync(
    tmpNorm,
    await doc.save({
      useObjectStreams: false,
      addDefaultPage: false,
      objectsPerTick: 100000,
      updateFieldAppearances: false,
    }),
  );

  execFileSync(
    'qpdf',
    [
      '--deterministic-id',
      '--object-streams=generate',
      '--recompress-flate',
      '--compression-level=9',
      tmpNorm,
      tmpOpt,
    ],
    { stdio: 'inherit' },
  );
  fs.renameSync(tmpOpt, destPdfPath);
  fs.rmSync(tmpNorm, { force: true });
}

const PDF_TARGETS = [
  {
    id: 'research-paper',
    urlPath: '/paper/index.html',
    filename: 'endash-research-paper.pdf',
    hasCoverPage: false,
    title:
      'Functorial Type Theory Without the Profunctor Ladder: Direct Glued Normalization-by-Evaluation, Certified Algebra, and Machine-Checked Geometry in endash',
    runningHeader: paperHeader,
    subject: `Standalone Research Paper for endash ${paperEdition}`,
    keywords: [
      'functorial type theory',
      'endash',
      'Normalization by Evaluation',
      'glued evaluation',
      'higher algebra',
      'algebraic geometry',
    ],
  },
  {
    id: 'overview-article',
    urlPath: '/overview/index.html',
    filename: 'endash-overview-article.pdf',
    hasCoverPage: false,
    title:
      'endash: A Direct Glued-NbE Kernel for Functorial Type Theory, Univalent Foundations, Certified Higher Algebra, and Arithmetic Geometry',
    runningHeader: overviewHeader,
    subject: `Executive Overview Outline for endash ${overviewEdition}`,
    keywords: [
      'functorial type theory',
      'endash',
      'Normalization by Evaluation',
      'Higher Algebra',
      'Algebraic Geometry',
    ],
  },
  {
    id: 'vol0-foundations',
    urlPath: '/vol0/index.html',
    filename: 'endash-vol0-foundations.pdf',
    hasCoverPage: true,
    title: 'Functorial Type Theory: Univalent Foundations for Mathematics',
    runningHeader:
      'Functorial Type Theory: Univalent Foundations for Mathematics (Volume 0 · 1.3.0-endash)',
    subject: 'Volume 0 · endash direct-kernel foundations edition; version 1.3.0-endash; status 0-axiom checked',
    keywords: ['functorial type theory', 'univalent foundations', 'categories', 'sheaves', 'endash'],
  },
  {
    id: 'vol1-higher-algebra',
    urlPath: '/vol1/index.html',
    filename: 'endash-vol1-higher-algebra.pdf',
    hasCoverPage: true,
    title: 'Functorial Type Theory, Volume I: Synthetic & Computational Higher Algebra',
    runningHeader:
      'Functorial Type Theory, Volume I: Synthetic & Computational Higher Algebra (1.1.0-endash)',
    subject:
      'Volume I · endash direct-kernel Higher Algebra edition; version 1.1.0-endash; status 0-axiom checked',
    keywords: ['higher algebra', 'spectra', 'stable categories', 'cotangent complex', 'Behrend', 'endash'],
  },
  {
    id: 'vol2-algebraic-geometry',
    urlPath: '/vol2/index.html',
    filename: 'endash-vol2-algebraic-geometry.pdf',
    hasCoverPage: true,
    title: 'Functorial Type Theory, Volume II: Synthetic & Computational Algebraic Geometry',
    runningHeader:
      'Functorial Type Theory, Volume II: Synthetic & Computational Algebraic Geometry (0.8.0-endash)',
    subject:
      'Volume II · endash direct-kernel Algebraic Geometry edition; version 0.8.0-endash; status 0-axiom checked',
    keywords: [
      'algebraic geometry',
      'schemes',
      'Grothendieck-Riemann-Roch',
      'Deligne Weil bound',
      'Dirichlet GRH',
      'endash',
    ],
  },
  {
    id: 'vol3-higher-computability',
    urlPath: '/vol3/index.html',
    filename: 'endash-vol3-higher-computability.pdf',
    hasCoverPage: true,
    title: 'Functorial Type Theory, Volume III: Synthetic & Higher Computability Theory',
    runningHeader:
      'Functorial Type Theory, Volume III: Synthetic & Higher Computability Theory (1.0.0-endash)',
    subject:
      'Volume III · endash direct-kernel Higher Computability & Realizability edition; version 1.0.0-endash; status 0-axiom checked',
    keywords: [
      'higher computability',
      'realizability',
      'effective topos',
      'Turing categories',
      'higher PCAs',
      'endash',
    ],
  },
];

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'endash-pdfs-'));
const server = await startStaticServer(booksOutDir, requestedPort);
let replayServer;
let browser = null;

try {
  const launchOpts = { headless: true };
  try {
    browser = await playwrightMod.chromium.launch(launchOpts);
  } catch {
    browser = await playwrightMod.chromium.launch({
      ...launchOpts,
      executablePath: '/usr/bin/google-chrome',
    });
  }

  // Keep both listeners open to guarantee distinct ephemeral ports.
  if (!onlyTargetId) replayServer = await startStaticServer(booksOutDir, 0);
  const summary = [];

  const selectedTargets = onlyTargetId
    ? PDF_TARGETS.filter((t) => t.id === onlyTargetId)
    : PDF_TARGETS;
  if (selectedTargets.length === 0) {
    throw new Error(`Unknown --only PDF target id: '${onlyTargetId}'`);
  }

  async function renderTarget(target, origin, outputDir) {
    const context = await browser.newContext({ locale: 'en-US', timezoneId: 'UTC' });
    const localOrigin = new URL(origin).origin;
    const page = await context.newPage();
    page.setDefaultTimeout(120_000);
    const errors = [];

    page.on('pageerror', (err) => errors.push(`pageerror: ${err.message || String(err)}`));
    page.on('console', (msg) => {
      if (msg.type() === 'error') errors.push(`console.error: ${msg.text()}`);
    });
    page.on('requestfailed', (req) => {
      errors.push(`requestfailed: ${req.url()} ${req.failure()?.errorText ?? ''}`);
    });
    page.on('request', (req) => {
      const u = new URL(req.url());
      if (['data:', 'blob:', 'about:'].includes(u.protocol)) return;
      if (u.origin !== localOrigin) errors.push(`forbidden external request: ${req.url()}`);
    });

    await page.goto(`${origin}${target.urlPath}`, { waitUntil: 'networkidle' });
    await page.evaluate(() => (document.fonts ? document.fonts.ready : Promise.resolve()));
    const katexErrCount = await page.locator('.katex-error').count();
    if (katexErrCount > 0) {
      errors.push(`rendered ${katexErrCount} .katex-error spans`);
    }
    if (errors.length > 0) {
      throw new Error(`Browser render errors for ${target.id}:\n${errors.join('\n')}`);
    }

    await page.evaluate(() => {
      const loc = window.location;
      for (const a of document.querySelectorAll('a[href]')) {
        const rawHref = a.getAttribute('href');
        if (!rawHref || rawHref.startsWith('#')) continue;
        try {
          const u = new URL(rawHref, loc.href);
          if (u.origin === loc.origin && u.pathname === loc.pathname && u.hash.length > 1) {
            const targetId = decodeURIComponent(u.hash.slice(1));
            if (document.getElementById(targetId)) {
              a.setAttribute('href', `#${targetId}`);
            }
          }
        } catch {
          // leave non-URL hrefs untouched
        }
      }
    });

    const rawPdfPath = path.join(tmpDir, `${target.id}.raw.pdf`);
    const finalPdfPath = path.join(outputDir, target.filename);

    await page.pdf({
      path: rawPdfPath,
      format: 'Letter',
      margin: { top: '0.72in', right: '0.65in', bottom: '0.75in', left: '0.65in' },
      printBackground: true,
      displayHeaderFooter: true,
      headerTemplate: `<div style="width:100%;font-family:system-ui,sans-serif;font-size:7.4pt;color:#64748b;padding:0 0.65in;display:flex;justify-content:space-between;"><span>${escapeHtml(
        target.runningHeader,
      )}</span><span>${fullBookAudit === false ? 'Preliminary edition · full audit pending' : '0-Axiom Machine-Checked'}</span></div>`,
      footerTemplate: `<div style="width:100%;font-family:system-ui,sans-serif;font-size:7.4pt;color:#64748b;padding:0 0.65in;display:flex;justify-content:space-between;"><span>https://github.com/hotdocx/endash</span><span>Page <span class="pageNumber"></span> of <span class="totalPages"></span></span></div>`,
      outline: true,
      tagged: true,
    });

    await context.close();
    await normalizeAndCanonicalizePdf(rawPdfPath, finalPdfPath, target);

    const pdfBytes = fs.readFileSync(finalPdfPath);
    const sha256 = crypto.createHash('sha256').update(pdfBytes).digest('hex');
    const infoOut = execFileSync('pdfinfo', [finalPdfPath], { encoding: 'utf8' });
    const pagesMatch = /^Pages:\s+(\d+)/m.exec(infoOut);
    const pages = pagesMatch ? Number(pagesMatch[1]) : 0;
    if (pages <= 0) {
      throw new Error(`Exported PDF ${target.filename} reported 0 pages`);
    }
    return { id: target.id,
      filename: target.filename,
      pages,
      sizeKiB: Number((pdfBytes.byteLength / 1024).toFixed(1)),
      sha256,
    };
  }

  for (const target of selectedTargets) {
    const first = await renderTarget(target, server.baseUrl, pdfOutDir);
    if (replayServer) {
      const replay = await renderTarget(target, replayServer.baseUrl, tmpDir);
      if (first.sha256 !== replay.sha256) {
        throw new Error(`Port-dependent PDF ${target.filename}: ${first.sha256} vs ${replay.sha256}`);
      }
      first.replaySha256 = replay.sha256;
    }
    summary.push(first);
    console.log(`[endash pdf] ${first.filename}: ${first.pages} pages, ${first.sizeKiB} KiB, ports=${replayServer ? 2 : 1}, sha256=${first.sha256}`);
  }

  if (!onlyTargetId) {
    fs.writeFileSync(
      path.join(pdfOutDir, 'pdf-manifest.json'),
      JSON.stringify({ format: 'endash-pdf-manifest-v2', sourceSha256, renderedMathCount, files: summary }, null, 2) +
        '\n',
      'utf8',
    );
  }
} finally {
  if (browser) await browser.close().catch(() => {});
  if (replayServer) await replayServer.close().catch(() => {});
  await server.close().catch(() => {});
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
