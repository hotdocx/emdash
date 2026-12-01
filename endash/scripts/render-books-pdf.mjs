#!/usr/bin/env node
/**
 * Zero-CDN KaTeX Monograph & Overview Article Typesetter + Deterministic 4-PDF Exporter
 * (`endash/scripts/render-books-pdf.mjs`).
 *
 * Produces:
 *   - Offline KaTeX-typeset HTML in `<booksOutDir>/{index,vol0/index,vol1/index,vol2/index,overview/index}.html`
 *     with local WOFF2 fonts (`<booksOutDir>/fonts/*.woff2`, `0` external CDN/HTTP URLs);
 *   - Four deterministic, metadata-normalized, `qpdf`-canonicalized PDFs in `<pdfOutDir>/`:
 *       1. `endash-vol0-foundations.pdf`
 *       2. `endash-vol1-higher-algebra.pdf`
 *       3. `endash-vol2-algebraic-geometry.pdf`
 *       4. `endash-overview-article.pdf`
 */

import { execFileSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import http from 'node:http';
import { createRequire } from 'node:module';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const endashRoot = path.resolve(__dirname, '..');
const parentRoot = path.resolve(endashRoot, '..');
const requireFrom = createRequire(import.meta.url);

function resolveToolModule(pkgName) {
  const searchPaths = [
    endashRoot,
    parentRoot,
    path.join(parentRoot, 'emdash2', 'print'),
    '/home/user1/emdash1/emdash2/print',
  ].filter((p) => fs.existsSync(p));
  const resolved = requireFrom.resolve(pkgName, { paths: searchPaths });
  return { mod: requireFrom(resolved), resolvedPath: resolved };
}

const { mod: katex, resolvedPath: katexEntry } = resolveToolModule('katex');
const { mod: playwrightMod } = resolveToolModule('playwright');
const { mod: pdfLib } = resolveToolModule('pdf-lib');

const booksOutDir = path.resolve(
  process.argv[2] ??
    (fs.existsSync(path.join(endashRoot, 'dist', 'books', 'index.html'))
      ? path.join(endashRoot, 'dist', 'books')
      : path.join(endashRoot, 'prebuilt', 'books')),
);
const pdfOutDir = path.resolve(process.argv[3] ?? path.join(booksOutDir, 'pdf'));
const overviewMdPath = fs.existsSync(path.join(endashRoot, 'public-docs', 'OVERVIEW_ARTICLE.md'))
  ? path.join(endashRoot, 'public-docs', 'OVERVIEW_ARTICLE.md')
  : path.join(endashRoot, 'OVERVIEW_ARTICLE.md');

if (!fs.existsSync(path.join(booksOutDir, 'index.html'))) {
  throw new Error(
    `Missing compiled HTML monograph at ${booksOutDir}/index.html (run 'node scripts/build.mjs' or 'endash book build' first)`,
  );
}

fs.mkdirSync(pdfOutDir, { recursive: true });

// ----------------------------------------------------------------------------
// 1. Copy local KaTeX WOFF2 fonts & prepare relative CSS (zero external URLs)
// ----------------------------------------------------------------------------
const katexDistDir = path.dirname(katexEntry);
const katexFontsSrc = path.join(katexDistDir, 'fonts');
const outFontsDir = path.join(booksOutDir, 'fonts');
fs.mkdirSync(outFontsDir, { recursive: true });

for (const f of fs.readdirSync(katexFontsSrc)) {
  if (f.endsWith('.woff2')) {
    fs.copyFileSync(path.join(katexFontsSrc, f), path.join(outFontsDir, f));
  }
}

const rawKatexCss = fs.readFileSync(path.join(katexDistDir, 'katex.min.css'), 'utf8');
function buildLocalKatexCss(fontsPrefix) {
  // Keep only `.woff2` local descriptors and rewrite `fonts/` -> `${fontsPrefix}/`
  return rawKatexCss.replace(
    /url\(fonts\/([^)]+\.woff2)\)\s*format\(["']woff2["']\)(?:\s*,\s*url\(fonts\/[^)]+\)\s*format\([^)]+\))*/g,
    `url(${fontsPrefix}/$1) format("woff2")`,
  );
}

// ----------------------------------------------------------------------------
// 2. Unicode-safe LaTeX normalizer & server-side KaTeX HTML post-processor
// ----------------------------------------------------------------------------
const UNICODE_TEX_MAP = new Map([
  ['≃', '\\simeq '],
  ['≅', '\\cong '],
  ['≡', '\\equiv '],
  ['≢', '\\not\\equiv '],
  ['≤', '\\le '],
  ['≥', '\\ge '],
  ['≠', '\\neq '],
  ['×', '\\times '],
  ['∘', '\\circ '],
  ['∙', '\\bullet '],
  ['⋆', '\\star '],
  ['⊣', '\\dashv '],
  ['⊢', '\\vdash '],
  ['¬', '\\neg '],
  ['∀', '\\forall '],
  ['∃', '\\exists '],
  ['→', '\\to '],
  ['←', '\\leftarrow '],
  ['↦', '\\mapsto '],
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
  ['⁻¹', '^{-1}'],
]);

function unescapeHtml(str) {
  return str
    .replace(/&#39;/g, "'")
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

function normalizeTexInput(rawTex) {
  let out = '';
  for (const ch of rawTex) {
    out += UNICODE_TEX_MAP.get(ch) ?? ch;
  }
  return out;
}

let renderedMathCount = 0;
function renderKatexSafe(rawEscapedTex, displayMode) {
  const decoded = normalizeTexInput(unescapeHtml(rawEscapedTex).trim());
  if (!decoded) return '';
  renderedMathCount++;
  return katex.renderToString(decoded, {
    displayMode,
    throwOnError: false,
    strict: false,
    trust: false,
    output: 'htmlAndMathml',
  });
}

const PRINT_ENHANCEMENT_CSS = `
/* Publication & Print Typography Refinements */
.katex-display { margin: 0.9em 0; overflow-x: auto; overflow-y: hidden; }
.math-display { background: #f8fafc; border-left: 3px solid #94a3b8; padding: 0.45rem 0.9rem; margin: 1rem 0; }
.math-inline { font-style: normal; }
@media print {
  header.topbar, aside.sidebar, .no-print { display: none !important; }
  body { background: #ffffff !important; color: #111827 !important; font-size: 10.2pt !important; line-height: 1.52 !important; }
  .layout { display: block !important; max-width: none !important; padding: 0 !important; margin: 0 !important; }
  main.reader { border: 0 !important; padding: 0 !important; border-radius: 0 !important; }
  pre {
    white-space: pre-wrap !important;
    word-break: break-word !important;
    overflow-x: visible !important;
    font-size: 7.8pt !important;
    line-height: 1.36 !important;
    padding: 0.55rem 0.7rem !important;
    border: 1px solid #cbd5e1 !important;
  }
  table { font-size: 8.2pt !important; table-layout: auto !important; word-break: break-word !important; }
  th, td { padding: 0.32rem 0.45rem !important; }
  .en-literate-card, blockquote { break-inside: avoid-page; }
  h1, h2, h3 { break-after: avoid-page; }
  section.book-section + hr.section-sep { display: none !important; }
  section.book-section + hr.section-sep + section.book-section > h1:first-child,
  section.book-section + section.book-section { break-before: page; }
}
`;

function upgradeHtmlFileWithKatex(htmlPath, fontsRelPrefix) {
  let html = fs.readFileSync(htmlPath, 'utf8');
  // Avoid double-injecting if re-run on an already upgraded HTML file
  if (!html.includes('/* katex-local-injected */')) {
    html = html.replace(
      /<div class="math-display">([\s\S]*?)<\/div>/g,
      (_m, inner) => `<div class="math-display">${renderKatexSafe(inner, true)}</div>`,
    );
    html = html.replace(
      /<span class="math-inline">([\s\S]*?)<\/span>/g,
      (_m, inner) => `<span class="math-inline">${renderKatexSafe(inner, false)}</span>`,
    );
    const katexCssBlock = `<style>/* katex-local-injected */\n${buildLocalKatexCss(
      fontsRelPrefix,
    )}\n${PRINT_ENHANCEMENT_CSS}</style>`;
    html = html.replace('</head>', `${katexCssBlock}\n</head>`);
    fs.writeFileSync(htmlPath, html, 'utf8');
  }
}

// ----------------------------------------------------------------------------
// 3. Render `OVERVIEW_ARTICLE.md` -> `<booksOutDir>/overview/index.html`
// ----------------------------------------------------------------------------
function renderMarkdownArticleToHtml(mdSource) {
  const lines = mdSource.split(/\r?\n/);
  const out = [];
  let i = 0;

  function formatInline(raw) {
    const codeSlots = [];
    let w = raw.replace(/`([^`]+)`/g, (_m, c) => {
      const idx = codeSlots.length;
      codeSlots.push(`<code>${escapeHtml(c)}</code>`);
      return `\u0000CODE${idx}\u0000`;
    });
    const mathSlots = [];
    w = w.replace(/\$([^$\n]+)\$/g, (_m, tex) => {
      const idx = mathSlots.length;
      mathSlots.push(`<span class="math-inline">${renderKatexSafe(escapeHtml(tex), false)}</span>`);
      return `\u0000MATH${idx}\u0000`;
    });
    w = escapeHtml(w);
    w = w.replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, '<a href="$2">$1</a>');
    w = w.replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
    w = w.replace(/\*([^*]+)\*/g, '<em>$1</em>');
    w = w.replace(/\u0000MATH(\d+)\u0000/g, (_m, k) => mathSlots[Number(k)] ?? '');
    w = w.replace(/\u0000CODE(\d+)\u0000/g, (_m, k) => codeSlots[Number(k)] ?? '');
    return w;
  }

  while (i < lines.length) {
    const line = lines[i];
    const trimmed = line.trim();
    if (!trimmed || (trimmed.startsWith('<!--') && trimmed.endsWith('-->'))) {
      i++;
      continue;
    }
    if (trimmed === '---') {
      out.push('<hr style="border:0;border-top:1px solid #cbd5e1;margin:1.6rem 0" />');
      i++;
      continue;
    }
    const fenceM = /^(\s*)(`{3,})([^\s`]*)/.exec(line);
    if (fenceM) {
      const ticks = fenceM[2];
      const closeRe = new RegExp(`^\\s*${ticks}\\s*$`);
      const buf = [];
      i++;
      while (i < lines.length && !closeRe.test(lines[i])) {
        buf.push(lines[i]);
        i++;
      }
      if (i < lines.length) i++;
      out.push(`<pre><code>${escapeHtml(buf.join('\n'))}</code></pre>`);
      continue;
    }
    if (trimmed === '$$') {
      const buf = [];
      i++;
      while (i < lines.length && lines[i].trim() !== '$$') {
        buf.push(lines[i]);
        i++;
      }
      if (i < lines.length) i++;
      out.push(`<div class="math-display">${renderKatexSafe(escapeHtml(buf.join('\n')), true)}</div>`);
      continue;
    }
    const hM = /^(#{1,4})\s+(.+)$/.exec(line);
    if (hM) {
      const lvl = hM[1].length;
      out.push(`<h${lvl}>${formatInline(hM[2].trim())}</h${lvl}>`);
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
        const splitRow = (r) =>
          r
            .slice(1, -1)
            .split(/(?<!\\)\|/)
            .map((c) => c.trim());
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
    if (/^[-*]\s+/.test(trimmed) || /^\d+\.\s+/.test(trimmed)) {
      const ordered = /^\d+\.\s+/.test(trimmed);
      const tag = ordered ? 'ol' : 'ul';
      const items = [];
      while (
        i < lines.length &&
        (ordered ? /^\d+\.\s+/.test(lines[i].trim()) : /^[-*]\s+/.test(lines[i].trim()))
      ) {
        items.push(
          `<li>${formatInline(lines[i].trim().replace(ordered ? /^\d+\.\s+/ : /^[-*]\s+/, ''))}</li>`,
        );
        i++;
      }
      out.push(`<${tag}>${items.join('\n')}</${tag}>`);
      continue;
    }
    const pLines = [];
    while (
      i < lines.length &&
      lines[i].trim() !== '' &&
      lines[i].trim() !== '---' &&
      !lines[i].trim().startsWith('#') &&
      !lines[i].trim().startsWith('```') &&
      !lines[i].trim().startsWith('<!--') &&
      lines[i].trim() !== '$$' &&
      !(lines[i].trim().startsWith('|') && lines[i].trim().endsWith('|')) &&
      !/^[-*]\s+/.test(lines[i].trim()) &&
      !/^\d+\.\s+/.test(lines[i].trim())
    ) {
      pLines.push(lines[i].trim());
      i++;
    }
    if (pLines.length > 0) {
      out.push(`<p>${formatInline(pLines.join(' '))}</p>`);
    } else {
      i++;
    }
  }

  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>endash — Research Overview Article (1.0.0)</title>
  <style>
    body { margin: 0; background: #faf9f6; color: #1b1f24; font-family: Georgia, "Times New Roman", serif; line-height: 1.62; font-size: 16px; }
    main.reader { max-width: 900px; margin: 0 auto; background: #ffffff; padding: 2.2rem 2.6rem; }
    h1, h2, h3, h4 { font-family: system-ui, -apple-system, sans-serif; color: #0f172a; line-height: 1.26; }
    h1 { font-size: 1.75rem; border-bottom: 2px solid #d8dee4; padding-bottom: 0.45rem; margin-top: 0; }
    h2 { font-size: 1.3rem; margin-top: 1.7rem; }
    h3 { font-size: 1.08rem; margin-top: 1.3rem; }
    code { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 0.87em; background: #f1f5f9; padding: 0.1rem 0.3rem; border-radius: 4px; }
    pre { background: #0f172a; color: #f8fafc; padding: 0.85rem 1rem; border-radius: 6px; overflow-x: auto; font-size: 0.84rem; }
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
      h1 { break-before: auto !important; }
    }
  </style>
</head>
<body>
  <main class="reader">
    ${out.join('\n')}
  </main>
</body>
</html>
`;
}

upgradeHtmlFileWithKatex(path.join(booksOutDir, 'index.html'), './fonts');
for (const slug of ['vol0', 'vol1', 'vol2']) {
  const p = path.join(booksOutDir, slug, 'index.html');
  if (fs.existsSync(p)) {
    upgradeHtmlFileWithKatex(p, '../fonts');
  }
}

const overviewHtmlDir = path.join(booksOutDir, 'overview');
fs.mkdirSync(overviewHtmlDir, { recursive: true });
const overviewHtmlPath = path.join(overviewHtmlDir, 'index.html');
fs.writeFileSync(
  overviewHtmlPath,
  renderMarkdownArticleToHtml(fs.readFileSync(overviewMdPath, 'utf8')),
  'utf8',
);

// Verify zero external HTTP/CDN asset references across all generated HTML files
const extUrlRe =
  /<(?:script|img|iframe|link)\b[^>]*\b(?:src|href)\s*=\s*["']((?:https?:)?\/\/[^"']+)["']|url\(\s*["']?((?:https?:)?\/\/[^"')]+)["']?\s*\)/gi;
for (const rel of ['index.html', 'vol0/index.html', 'vol1/index.html', 'vol2/index.html', 'overview/index.html']) {
  const full = path.join(booksOutDir, rel);
  if (!fs.existsSync(full)) continue;
  const content = fs.readFileSync(full, 'utf8');
  const m = extUrlRe.exec(content);
  if (m) {
    throw new Error(`Forbidden external asset URL '${m[1] || m[2]}' in ${rel}`);
  }
}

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

function startStaticServer(rootDir) {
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
    srv.listen(0, '127.0.0.1', () => {
      const addr = srv.address();
      resolve({
        baseUrl: `http://127.0.0.1:${addr.port}`,
        close: () => new Promise((r) => srv.close(() => r())),
      });
    });
  });
}

async function normalizeAndCanonicalizePdf(rawPdfPath, destPdfPath, meta) {
  const { PDFDocument } = pdfLib;
  const fixedDate = new Date('2026-12-01T00:00:00.000Z');
  const doc = await PDFDocument.load(fs.readFileSync(rawPdfPath), { updateMetadata: false });
  doc.setTitle(meta.title);
  doc.setAuthor('The emdash and endash contributors');
  doc.setSubject(meta.subject);
  doc.setKeywords(meta.keywords);
  doc.setCreator('endash deterministic monograph pipeline');
  doc.setProducer('endash + KaTeX + Chromium + pdf-lib + qpdf');
  doc.setCreationDate(fixedDate);
  doc.setModificationDate(fixedDate);

  const tmpNorm = `${rawPdfPath}.norm.pdf`;
  const tmpOpt = `${rawPdfPath}.opt.pdf`;
  fs.writeFileSync(
    tmpNorm,
    await doc.save({ useObjectStreams: false, addDefaultPage: false, updateFieldAppearances: false }),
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
    id: 'overview-article',
    urlPath: '/overview/index.html',
    filename: 'endash-overview-article.pdf',
    title: 'endash: A Direct Glued-NbE Kernel for Functorial Type Theory, Certified Higher Algebra, and Arithmetic Geometry',
    runningHeader: 'endash — Direct Glued-NbE Kernel & Certified Higher Algebra Overview (1.0.0)',
    subject: 'Standalone Research Overview Article for endash 1.0.0',
    keywords: ['functorial type theory', 'endash', 'Normalization by Evaluation', 'Higher Algebra', 'Algebraic Geometry'],
  },
  {
    id: 'vol0-foundations',
    urlPath: '/vol0/index.html',
    filename: 'endash-vol0-foundations.pdf',
    title: 'Volume 0 — Functorial Type Theory: Univalent Foundations for Mathematics (1.3.0-endash)',
    runningHeader: 'Volume 0 · Functorial Type Theory: Univalent Foundations for Mathematics (1.3.0-endash)',
    subject: 'endash Machine-Checked Monograph Series — Volume 0',
    keywords: ['functorial type theory', 'univalent foundations', 'categories', 'sheaves', 'endash'],
  },
  {
    id: 'vol1-higher-algebra',
    urlPath: '/vol1/index.html',
    filename: 'endash-vol1-higher-algebra.pdf',
    title: 'Volume I — Synthetic & Computational Higher Algebra (1.1.0-endash)',
    runningHeader: 'Volume I · Synthetic & Computational Higher Algebra (1.1.0-endash)',
    subject: 'endash Machine-Checked Monograph Series — Volume I',
    keywords: ['higher algebra', 'spectra', 'stable categories', 'cotangent complex', 'Behrend', 'endash'],
  },
  {
    id: 'vol2-algebraic-geometry',
    urlPath: '/vol2/index.html',
    filename: 'endash-vol2-algebraic-geometry.pdf',
    title: 'Volume II — Synthetic & Computational Algebraic Geometry (0.8.0-endash)',
    runningHeader: 'Volume II · Synthetic & Computational Algebraic Geometry (0.8.0-endash)',
    subject: 'endash Machine-Checked Monograph Series — Volume II',
    keywords: ['algebraic geometry', 'schemes', 'Grothendieck-Riemann-Roch', 'Deligne Weil bound', 'Dirichlet GRH', 'endash'],
  },
];

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'endash-pdfs-'));
const server = await startStaticServer(booksOutDir);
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

  const context = await browser.newContext({ locale: 'en-US', timezoneId: 'UTC' });
  const localOrigin = new URL(server.baseUrl).origin;
  const summary = [];

  for (const target of PDF_TARGETS) {
    const page = await context.newPage();
    page.setDefaultTimeout(120_000);
    const errors = [];

    page.on('pageerror', (err) => errors.push(`pageerror: ${err.message || String(err)}`));
    page.on('console', (msg) => {
      if (msg.type() === 'error') errors.push(`console.error: ${msg.text()}`);
    });
    page.on('request', (req) => {
      const u = new URL(req.url());
      if (['data:', 'blob:', 'about:'].includes(u.protocol)) return;
      if (u.origin !== localOrigin) errors.push(`forbidden external request: ${req.url()}`);
    });

    await page.goto(`${server.baseUrl}${target.urlPath}`, { waitUntil: 'networkidle' });
    await page.evaluate(() => (document.fonts ? document.fonts.ready : Promise.resolve()));
    if (errors.length > 0) {
      throw new Error(`Browser render errors for ${target.id}:\n${errors.join('\n')}`);
    }

    const rawPdfPath = path.join(tmpDir, `${target.id}.raw.pdf`);
    const finalPdfPath = path.join(pdfOutDir, target.filename);

    await page.pdf({
      path: rawPdfPath,
      format: 'Letter',
      margin: { top: '0.72in', right: '0.65in', bottom: '0.75in', left: '0.65in' },
      printBackground: true,
      displayHeaderFooter: true,
      headerTemplate: `<div style="width:100%;font-family:system-ui,sans-serif;font-size:7.5pt;color:#64748b;padding:0 0.65in;display:flex;justify-content:space-between;"><span>${escapeHtml(
        target.runningHeader,
      )}</span><span>0-Axiom Machine-Checked</span></div>`,
      footerTemplate: `<div style="width:100%;font-family:system-ui,sans-serif;font-size:7.5pt;color:#64748b;padding:0 0.65in;display:flex;justify-content:space-between;"><span>https://github.com/hotdocx/endash</span><span>Page <span class="pageNumber"></span> of <span class="totalPages"></span></span></div>`,
      outline: true,
      tagged: true,
    });

    await page.close();
    await normalizeAndCanonicalizePdf(rawPdfPath, finalPdfPath, target);

    const pdfBytes = fs.readFileSync(finalPdfPath);
    const sha256 = crypto.createHash('sha256').update(pdfBytes).digest('hex');
    const infoOut = execFileSync('pdfinfo', [finalPdfPath], { encoding: 'utf8' });
    const pagesMatch = /^Pages:\s+(\d+)/m.exec(infoOut);
    const pages = pagesMatch ? Number(pagesMatch[1]) : 0;
    if (pages <= 0) {
      throw new Error(`Exported PDF ${target.filename} reported 0 pages`);
    }
    summary.push({
      id: target.id,
      filename: target.filename,
      pages,
      sizeKiB: Number((pdfBytes.byteLength / 1024).toFixed(1)),
      sha256,
    });
    console.log(
      `[endash pdf] ${target.filename}: ${pages} pages, ${(pdfBytes.byteLength / 1024).toFixed(
        1,
      )} KiB, sha256=${sha256}`,
    );
  }

  fs.writeFileSync(
    path.join(pdfOutDir, 'pdf-manifest.json'),
    JSON.stringify({ format: 'endash-pdf-manifest-v1', renderedMathCount, files: summary }, null, 2) +
      '\n',
    'utf8',
  );
} finally {
  if (browser) await browser.close().catch(() => {});
  await server.close().catch(() => {});
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
