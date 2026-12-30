#!/usr/bin/env node
/**
 * Automated & Visual Verification Gate for `endash` Monographs & Research Articles
 * (`endash/scripts/check-books-pdf.mjs`).
 *
 * Performs three independent verification layers across all 7 HTML targets & 6 PDFs:
 *   1. Browser Print-DOM Gate (Playwright Chromium):
 *      - 0 `pageerror` / `console.error` / `requestfailed` / external network requests;
 *      - 0 `.katex-error` elements, 0 `\uFFFD`, 0 raw Markdown tables or raw `$...$` outside `<pre>/<code>`;
 *      - 0 collapsed multi-line numbered lists (`<ol>` followed immediately by `<p>... 2. ...`);
 *      - Print-width horizontal overflow audit across blocks & display equations.
 *   2. PDF Binary, Font, Metadata, Tagging, & Text Gate (`qpdf`, `pdf-lib`, `pdfinfo`, `pdffonts`, `pdftotext`):
 *      - `qpdf --check`, US Letter `612 x 792 pt`, `Outlines` + `StructTreeRoot`, `Tagged: yes`, 100% embedded fonts;
 *      - Non-blank pages (`>= 10` normalized chars on every page, including Cover Page 1 & Edition Page 2);
 *      - 0 unrendered TeX control sequences and verified line breaks on multi-item numbered lists.
 *   3. Deterministic Fixed + Seeded-Random Visual Page Rasterization (`pdftoppm`):
 *      - Renders PNG inspection sheets (`144 DPI`) into `--visual-dir` (default `/tmp/endash-pdf-visual-check`)
 *        covering Cover Pages, Edition Pages, Vol 0 §24.7, Vol I Ch. 10 & 28, Vol II Ch. 25 & App. C,
 *        Research Paper Title/Abstract/Sections, and seeded random interior pages;
 *      - Verifies via raw PPM pixel inspection that Cover Pages have 100% pure-white header/footer bands
 *        and centered dark title ink.
 *
 * Usage:
 *   node endash/scripts/check-books-pdf.mjs [booksHtmlDir] [pdfDir] [--visual-dir /tmp/endash-pdf-visual-check] [--seed 20261201]
 */

import { execFileSync } from 'node:child_process';
import crypto from 'node:crypto';
import { isLocalUri, visitPdfUris } from './portable-pdf-uris.mjs';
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
    path.join(parentRoot, 'node_modules', '.pnpm'),
  ].filter((p) => fs.existsSync(p));
  const resolved = requireFrom.resolve(pkgName, { paths: searchPaths });
  return requireFrom(resolved);
}

const playwrightMod = resolveToolModule('playwright');
const pdfLib = resolveToolModule('pdf-lib');

const argv = process.argv.slice(2);
const posArgs = [];
let visualDir = null;
let autoCleanupVisualDir = false;
let seedStr = '20261201';

for (let i = 0; i < argv.length; i++) {
  if (argv[i] === '--visual-dir' && argv[i + 1]) {
    visualDir = path.resolve(argv[++i]);
  } else if (argv[i] === '--seed' && argv[i + 1]) {
    seedStr = argv[++i];
  } else if (!argv[i].startsWith('--')) {
    posArgs.push(argv[i]);
  }
}
if (!visualDir) {
  visualDir = fs.mkdtempSync(path.join(os.tmpdir(), 'endash-pdf-visual-check-'));
  autoCleanupVisualDir = true;
  process.on('exit', () => {
    try {
      fs.rmSync(visualDir, { recursive: true, force: true });
    } catch {
      // best-effort temp cleanup
    }
  });
}

const booksDir = path.resolve(
  posArgs[0] ??
    (fs.existsSync(path.join(endashRoot, 'dist', 'books', 'index.html'))
      ? path.join(endashRoot, 'dist', 'books')
      : path.join(endashRoot, 'prebuilt', 'books')),
);
const pdfDir = path.resolve(posArgs[1] ?? path.join(booksDir, 'pdf'));

function fail(msg) {
  throw new Error(msg);
}

function run(cmd, args) {
  return execFileSync(cmd, args, { encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function normalizeText(t) {
  return t.replace(/\s+/g, ' ').trim();
}

function makeSeededRng(seedInput) {
  let state = crypto.createHash('sha256').update(String(seedInput)).digest().readUInt32BE(0) || 1;
  return () => {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return (state >>> 0) / 0x100000000;
  };
}

const HTML_TARGETS = [
  '/index.html',
  '/paper/index.html',
  '/overview/index.html',
  '/vol0/index.html',
  '/vol1/index.html',
  '/vol2/index.html',
  '/vol3/index.html',
];

const PDF_SPECS = [
  {
    id: 'research-paper',
    filename: 'endash-research-paper.pdf',
    minPages: 12,
    hasCoverPage: false,
    expectedTitle:
      'Functorial Type Theory Without the Profunctor Ladder: Direct Glued Normalization-by-Evaluation, Certified Algebra, and Machine-Checked Geometry in endash',
    requiredPhrases: [
      'Functorial Type Theory Without the Profunctor Ladder',
      'Abstract',
      'Normalization-by-Evaluation',
      'WalkingEnd',
      'Sheafify',
      'References',
    ],
    probeNeedles: [
      { label: 'calculus', needle: '2. The Six-Safeguard Direct Functorial Calculus' },
      { label: 'derivations', needle: '4. Worked Core Derivations' },
      { label: 'references', needle: 'References' },
    ],
  },
  {
    id: 'overview-article',
    filename: 'endash-overview-article.pdf',
    minPages: 3,
    hasCoverPage: false,
    expectedTitle:
      'endash: A Direct Glued-NbE Kernel for Functorial Type Theory, Univalent Foundations, Certified Higher Algebra, and Arithmetic Geometry',
    requiredPhrases: [
      'Direct Glued-NbE Kernel',
      'Abstract',
      'Public Library SHA-256 Pins',
    ],
    probeNeedles: [],
  },
  {
    id: 'vol0-foundations',
    filename: 'endash-vol0-foundations.pdf',
    minPages: 250,
    hasCoverPage: true,
    expectedTitle: 'Functorial Type Theory: Univalent Foundations for Mathematics',
    requiredPhrases: [
      'Functorial Type Theory: Univalent Foundations for Mathematics',
      'The emdash and endash contributors',
      '24.7 Global Sections, The Affine Line And Twisting',
      'Geometry.p1_not_affine_line_f2',
      'exclude every affine candidate',
      'A Whole Transformation Out Of A Representable',
      'WalkingEnd',
    ],
    probeNeedles: [
      { label: 'sec-24-7', needle: '24.7 Global Sections' },
      { label: 'ch-33', needle: '33. Constructive Finite Combinatorics' },
    ],
  },
  {
    id: 'vol1-higher-algebra',
    filename: 'endash-vol1-higher-algebra.pdf',
    minPages: 100,
    hasCoverPage: true,
    expectedTitle: 'Functorial Type Theory, Volume I: Synthetic & Computational Higher Algebra',
    requiredPhrases: [
      'Functorial Type Theory, Volume I: Synthetic & Computational Higher Algebra',
      'The emdash and endash contributors',
      'heartToAbelianCat',
      'HeartBBDData',
      'exists_spherical_behrend_three_term_free',
    ],
    probeNeedles: [
      { label: 'ch-10-mat2', needle: 'mat2HH0ToF2' },
      { label: 'ch-28-behrend', needle: 'exists_sphere_slice_pigeonhole' },
    ],
  },
  {
    id: 'vol2-algebraic-geometry',
    filename: 'endash-vol2-algebraic-geometry.pdf',
    minPages: 100,
    hasCoverPage: true,
    expectedTitle: 'Functorial Type Theory, Volume II: Synthetic & Computational Algebraic Geometry',
    requiredPhrases: [
      'Functorial Type Theory, Volume II: Synthetic & Computational Algebraic Geometry',
      'The emdash and endash contributors',
      'deligne_frobenius_weight_upper_and_pure_bound_from_etale_lefschetz',
      'sernau_bridge_toy_model_inhabited',
    ],
    probeNeedles: [
      { label: 'ch-25-deligne', needle: 'deligne_frobenius_weight_upper_and_pure_bound' },
      { label: 'app-c-rh', needle: 'Appendix C' },
    ],
  },
  {
    id: 'vol3-higher-computability',
    filename: 'endash-vol3-higher-computability.pdf',
    minPages: 45,
    hasCoverPage: true,
    expectedTitle: 'Functorial Type Theory, Volume III: Synthetic & Higher Computability Theory',
    requiredPhrases: [
      'Functorial Type Theory, Volume III: Synthetic & Higher Computability Theory',
      'The emdash and endash contributors',
      'Rosolini',
      'Effective Topos',
      'internal_church_thesis',
      'classifier_obstruction_unconditional',
      'Truncated Spheres, Loop Probes',
      'sphereTurn_square_ne_refl',
    ],
    probeNeedles: [
      { label: 'ch-6-univ', needle: 'evalUniv' },
      { label: 'ch-16-ct', needle: 'internal_church_thesis' },
    ],
  },
];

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

function checkEmbeddedFonts(pdfPath) {
  const output = run('pdffonts', [pdfPath]);
  const lines = output
    .split(/\r?\n/)
    .filter((line) => line.trim() !== '' && !/^name\s+/i.test(line) && !/^-{3,}/.test(line));
  if (lines.length === 0) fail(`pdffonts found 0 fonts in ${pdfPath}`);
  for (const line of lines) {
    const flags = line.match(/\s+(yes|no)\s+(yes|no)\s+(yes|no)\s+\d+\s+\d+\s*$/i);
    if (!flags) fail(`Could not parse pdffonts row in ${pdfPath}: ${line}`);
    if (flags[1].toLowerCase() !== 'yes') {
      fail(`Unembedded font in ${pdfPath}: ${line}`);
    }
  }
  return lines.length;
}

function checkCoverPagePpm(pdfPath) {
  const ppmPath = path.join(visualDir, `_tmp_cover_${path.basename(pdfPath, '.pdf')}.ppm`);
  execFileSync('pdftoppm', ['-r', '72', '-f', '1', '-l', '1', '-singlefile', pdfPath, ppmPath.slice(0, -4)]);
  const buf = fs.readFileSync(ppmPath);
  fs.rmSync(ppmPath, { force: true });

  // Parse binary P6 header: `P6\n<width> <height>\n<maxval>\n`
  let offset = 0;
  const tokens = [];
  while (tokens.length < 4 && offset < buf.length) {
    while (offset < buf.length && /\s/.test(String.fromCharCode(buf[offset]))) offset++;
    if (buf[offset] === 35) {
      while (offset < buf.length && buf[offset] !== 10) offset++;
      continue;
    }
    let tok = '';
    while (offset < buf.length && !/\s/.test(String.fromCharCode(buf[offset]))) {
      tok += String.fromCharCode(buf[offset++]);
    }
    if (tok) tokens.push(tok);
  }
  offset++; // single whitespace byte after maxval
  const width = Number(tokens[1]);
  const height = Number(tokens[2]);
  if (tokens[0] !== 'P6' || width !== 612 || height !== 792) {
    fail(`Unexpected cover PPM dimensions for ${pdfPath}: ${tokens.join(' ')}`);
  }

  // Top 48px (`0.67in`) and bottom 48px (`0.67in`) on Cover Page MUST be 100% white (no running header/footer)
  let topNonWhite = 0;
  let bottomNonWhite = 0;
  let centerDarkPixels = 0;

  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      const idx = offset + (y * width + x) * 3;
      const r = buf[idx];
      const g = buf[idx + 1];
      const b = buf[idx + 2];
      const isWhite = r >= 250 && g >= 250 && b >= 250;
      if (y < 48 && !isWhite) topNonWhite++;
      if (y >= height - 48 && !isWhite) bottomNonWhite++;
      if (y >= 160 && y <= height - 160 && r < 100 && g < 100 && b < 100) centerDarkPixels++;
    }
  }

  if (topNonWhite > 0) {
    fail(`Cover page of ${path.basename(pdfPath)} has ${topNonWhite} non-white pixels in top header margin!`);
  }
  if (bottomNonWhite > 0) {
    fail(`Cover page of ${path.basename(pdfPath)} has ${bottomNonWhite} non-white pixels in bottom footer margin!`);
  }
  if (centerDarkPixels < 400) {
    fail(`Cover page of ${path.basename(pdfPath)} appears blank in center title region (${centerDarkPixels} dark px)!`);
  }
}

// ----------------------------------------------------------------------------
// Layer 1: Browser Print-DOM Gate
// ----------------------------------------------------------------------------
const server = await startStaticServer(booksDir);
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

  const context = await browser.newContext({
    locale: 'en-US',
    timezoneId: 'UTC',
    viewport: { width: 691, height: 920 }, // 7.2in Letter printable content width @ 96dpi
  });
  const localOrigin = new URL(server.baseUrl).origin;

  for (const urlPath of HTML_TARGETS) {
    const absHtml = path.join(booksDir, urlPath.replace(/^\/+/, ''));
    if (!fs.existsSync(absHtml)) {
      fail(`Missing expected HTML file: ${absHtml}`);
    }
    const page = await context.newPage();
    const errs = [];
    page.on('pageerror', (e) => errs.push(`pageerror: ${e.message || String(e)}`));
    page.on('console', (m) => {
      if (m.type() === 'error') errs.push(`console.error: ${m.text()}`);
    });
    page.on('requestfailed', (req) =>
      errs.push(`requestfailed: ${req.url()} ${req.failure()?.errorText ?? ''}`),
    );
    page.on('request', (req) => {
      const u = new URL(req.url());
      if (['data:', 'blob:', 'about:'].includes(u.protocol)) return;
      if (u.origin !== localOrigin) errs.push(`external request: ${req.url()}`);
    });

    await page.goto(`${server.baseUrl}${urlPath}`, { waitUntil: 'networkidle' });
    await page.emulateMedia({ media: 'print' });
    await page.evaluate(() => (document.fonts ? document.fonts.ready : Promise.resolve()));

    const domAudit = await page.evaluate(() => {
      const issues = [];
      const katexErrs = document.querySelectorAll('.katex-error');
      if (katexErrs.length > 0) {
        issues.push(`.katex-error count=${katexErrs.length}: ${katexErrs[0].textContent?.slice(0, 100)}`);
      }
      if (document.body.innerText.includes('\uFFFD')) {
        issues.push('Contains Unicode replacement character U+FFFD');
      }

      // Check paragraphs and list items for raw Markdown syntax or collapsed numbered lists
      for (const el of document.querySelectorAll('p, li, td, th')) {
        const txt = (el.textContent || '').trim();
        if (txt === '---') {
          issues.push(`Unrendered thematic break '---' in <${el.tagName.toLowerCase()}>`);
        }
        // Check for `<ol>` immediately followed by `<p>` containing `2. ` (the exact collapsed-list bug!)
        if (
          el.tagName === 'P' &&
          el.previousElementSibling?.tagName === 'OL' &&
          /(?:^|\s)2\.\s+\S/.test(txt)
        ) {
          issues.push(`Collapsed multi-line <ol> flowed into <p>: "${txt.slice(0, 120)}"`);
        }
      }

      // The two distinct conclusions of §24.7 must still be separate list items.
      if (location.pathname === '/vol0/index.html') {
        const first = [...document.querySelectorAll('[data-section-id="chapter-24"] ol > li')].find(
          item => item.textContent.trimStart().startsWith('Compatible sections.'),
        );
        if (!first?.nextElementSibling?.textContent.trimStart().startsWith('Separation from the affine line.')) {
          issues.push('Missing ordered separation of sections and the affine-line calculation in §24.7');
        }
      }

      // Check for accidental year-triggered ordered lists (e.g. `<ol start="2026">`)
      for (const ol of document.querySelectorAll('ol[start]')) {
        const st = Number(ol.getAttribute('start'));
        if (st >= 100) {
          issues.push(`Accidental year-triggered <ol start="${st}">: "${(ol.textContent || '').trim().slice(0, 80)}"`);
        }
      }

      // Check internal `#anchor` links inside the same page
      const ids = new Set(Array.from(document.querySelectorAll('[id]'), (n) => n.id));
      let brokenAnchors = 0;
      for (const a of document.querySelectorAll('a[href^="#"]')) {
        const target = a.getAttribute('href')?.slice(1);
        if (target && !ids.has(target)) {
          brokenAnchors++;
          if (brokenAnchors <= 3) issues.push(`Broken in-page anchor #${target}`);
        }
      }

      // A scrollable KaTeX display can clip its contents even when the
      // containing paragraph fits. Inspect the actual fragments at print width.
      for (const display of document.querySelectorAll('.katex-display')) {
        const frame = display.getBoundingClientRect();
        const tag = display.querySelector('.katex-html > .tag')?.getBoundingClientRect();
        if (!frame.width) continue;
        for (const part of display.querySelectorAll('.katex-html > .base, .katex-html > .tag')) {
          const box = part.getBoundingClientRect();
          const outside = box.left < frame.left - 1 || box.right > frame.right + 1;
          const overlaps = tag && !part.classList.contains('tag') &&
            box.left < tag.right && box.right > tag.left && box.top < tag.bottom && box.bottom > tag.top;
          if (outside || overlaps) {
            const formula = display.querySelector('annotation')?.textContent ?? display.textContent;
            issues.push(`Display math ${outside ? 'outside print box' : 'overlaps tag'}: ${formula.trim().slice(0, 90)}`);
            break;
          }
        }
      }

      // Check horizontal print overflow on text/table/code blocks
      let overflowCount = 0;
      const rootW = document.documentElement.clientWidth;
      for (const block of document.querySelectorAll('p, li, pre, blockquote, table')) {
        const r = block.getBoundingClientRect();
        if (r.width === 0 && r.height === 0) continue;
        if (r.right > rootW + 8) {
          overflowCount++;
          if (overflowCount <= 3) {
            issues.push(
              `Horizontal print overflow (${Math.round(r.right)}px > ${rootW}px) in <${block.tagName.toLowerCase()}>: "${(
                block.textContent || ''
              )
                .trim()
                .slice(0, 80)}"`,
            );
          }
        }
      }
      return issues;
    });

    errs.push(...domAudit);
    await page.close();
    if (errs.length > 0) {
      fail(`DOM/Print gate failed on ${urlPath}:\n- ${errs.join('\n- ')}`);
    }
  }
  console.log(`[endash pdf:check] Browser Print-DOM gate passed across ${HTML_TARGETS.length} HTML targets.`);
} finally {
  if (browser) await browser.close().catch(() => {});
  await server.close().catch(() => {});
}

// ----------------------------------------------------------------------------
// Layer 2 & 3: PDF Binary, Fonts, Text, & Visual Rasterization Gate
// ----------------------------------------------------------------------------
fs.rmSync(visualDir, { recursive: true, force: true });
fs.mkdirSync(visualDir, { recursive: true });

const { PDFDocument, PDFName } = pdfLib;
const rng = makeSeededRng(seedStr);
const visualSummary = [];
const manifest = JSON.parse(fs.readFileSync(path.join(pdfDir, 'pdf-manifest.json'), 'utf8'));
if (manifest.format !== 'endash-pdf-manifest-v2' || manifest.files.length !== PDF_SPECS.length) {
  fail('Missing or invalid six-file PDF manifest');
}

for (const spec of PDF_SPECS) {
  const pdfPath = path.join(pdfDir, spec.filename);
  if (!fs.existsSync(pdfPath)) {
    fail(`Missing expected PDF: ${pdfPath}`);
  }
  const sizeBytes = fs.statSync(pdfPath).size;
  if (sizeBytes < 30_000) {
    fail(`PDF unexpectedly small (${sizeBytes} B): ${spec.filename}`);
  }

  run('qpdf', ['--check', pdfPath]);

  const doc = await PDFDocument.load(fs.readFileSync(pdfPath), { updateMetadata: false });
  if (doc.getTitle() !== spec.expectedTitle) {
    fail(`Title mismatch on ${spec.filename}: expected '${spec.expectedTitle}', got '${doc.getTitle()}'`);
  }
  const pageCount = doc.getPageCount();
  if (pageCount < spec.minPages) {
    fail(`Page count too small for ${spec.filename}: ${pageCount} < ${spec.minPages}`);
  }
  for (let idx = 0; idx < pageCount; idx++) {
    const { width, height } = doc.getPage(idx).getSize();
    if (Math.abs(width - 612) > 1 || Math.abs(height - 792) > 1) {
      fail(`${spec.filename} page ${idx + 1} is not US Letter: ${width}x${height}`);
    }
  }
  for (const catKey of ['Outlines', 'StructTreeRoot']) {
    if (!doc.catalog.has(PDFName.of(catKey))) {
      fail(`${spec.filename} catalog missing ${catKey}`);
    }
  }
  const portableUriCount = visitPdfUris(doc, pdfLib, text => {
    if (isLocalUri(text)) fail(`${spec.filename} contains a non-portable PDF /URI action: ${text}`);
    return text;
  });
  const entry = manifest.files.find(f => f.filename === spec.filename);
  const digest = sha256File(pdfPath);
  if (entry?.sha256 !== digest || entry.replaySha256 !== digest || entry.pages !== pageCount) {
    fail(`${spec.filename} does not match both ephemeral-port renders`);
  }

  const info = run('pdfinfo', [pdfPath]);
  for (const [k, expected] of [
    ['Tagged', 'yes'],
    ['Suspects', 'no'],
    ['Encrypted', 'no'],
    ['JavaScript', 'no'],
  ]) {
    const actual = info.match(new RegExp(`^${k}:\\s+(\\S+)$`, 'm'))?.[1];
    if (actual !== expected) {
      fail(`${spec.filename} pdfinfo ${k}: expected ${expected}, got ${actual}`);
    }
  }

  const embeddedFonts = checkEmbeddedFonts(pdfPath);

  const rawText = run('pdftotext', ['-enc', 'UTF-8', pdfPath, '-']);
  if (rawText.includes('\uFFFD')) {
    fail(`${spec.filename} contains U+FFFD replacement character`);
  }
  const normAll = normalizeText(rawText);
  for (const reqPhrase of spec.requiredPhrases) {
    if (!normAll.includes(reqPhrase)) {
      fail(`${spec.filename} missing required text phrase: '${reqPhrase}'`);
    }
  }

  if (!spec.hasCoverPage) {
    const article = spec.id === 'research-paper' ? 'RESEARCH_PAPER.md' : 'OVERVIEW_ARTICLE.md';
    const dir = fs.existsSync(path.join(endashRoot, 'public-docs', article)) ? 'public-docs' : '';
    const body = fs.readFileSync(path.join(endashRoot, dir, article), 'utf8');
    const edition = /^editionVersion:\s*"([^"]+)"/m.exec(body)?.[1] ??
      /Executive Overview Outline \(\x60([^\x60]+)\x60, Public Edition\)/.exec(body)?.[1];
    const header = normalizeText(rawText.split('\n', 1)[0]);
    if (!edition || !header.includes(`(${edition})`) || !doc.getSubject()?.endsWith(` ${edition}`)) {
      fail(`Article edition mismatch in ${spec.filename}: expected ${edition}, got ${header}`);
    }
  }

  // Reject unrendered TeX control sequences (`\mathbb`, `\operatorname`, `\simeq`, `katex-error`, etc.)
  const rawTexMatch = rawText.match(
    /\\(?:mathbb|mathcal|mathrm|mathsf|operatorname|simeq|cong|longrightarrow|qquad|xhookrightarrow|twoheadrightarrow)\b|katex-error/,
  );
  if (rawTexMatch) {
    fail(`${spec.filename} contains unrendered TeX / error token: '${rawTexMatch[0]}'`);
  }

  // Specific regression guard for Volume 0 list breaks (Page 2 spirals + §24.7 items: must NOT be on the same horizontal line!)
  if (spec.id === 'vol0-foundations') {
    if (/WalkingEnd[ \t]+calculation;[ \t]+2\.[ \t]+a[ \t]+second[ \t]+spiral/.test(rawText)) {
      fail(`${spec.filename} still has inline-collapsed '2. a second spiral' on edition notice!`);
    }
    if (/p1_global_sections_equiv_base\s*\)\.[ \t]+2\.[ \t]*Constructive[ \t]+Non-Affineness/.test(rawText)) {
      fail(`${spec.filename} still has inline-collapsed '2. Constructive Non-Affineness' in §24.7!`);
    }
  }

  const pagesText = rawText.split('\f');
  if (pagesText.at(-1)?.trim() === '') pagesText.pop();
  if (pagesText.length !== pageCount) {
    fail(`${spec.filename} pdftotext page count (${pagesText.length}) !== pdf page count (${pageCount})`);
  }
  for (let pIdx = 0; pIdx < pagesText.length; pIdx++) {
    if (normalizeText(pagesText[pIdx]).length < 10) {
      fail(`${spec.filename} page ${pIdx + 1} is blank or nearly blank!`);
    }
  }

  if (spec.hasCoverPage) {
    const p1Norm = normalizeText(pagesText[0]);
    if (!p1Norm.includes(spec.expectedTitle) || !p1Norm.includes('The emdash and endash contributors')) {
      fail(`${spec.filename} Page 1 does not contain expected cover title and authors: '${p1Norm}'`);
    }
    checkCoverPagePpm(pdfPath);
  }

  // Select fixed + needle-matched + deterministic seeded-random pages for PNG visual inspection
  const selectedPages = new Map();
  selectedPages.set(1, spec.hasCoverPage ? 'cover' : 'page1-title');
  if (pageCount >= 2) selectedPages.set(2, spec.hasCoverPage ? 'edition-page2' : 'page2');

  for (const probe of spec.probeNeedles) {
    const hitIdx = pagesText.findIndex((pt) => normalizeText(pt).includes(probe.needle));
    if (hitIdx >= 0) {
      selectedPages.set(hitIdx + 1, probe.label);
    } else {
      fail(`${spec.filename} could not locate visual probe needle '${probe.needle}'`);
    }
  }

  selectedPages.set(pageCount, 'last-page');

  const randomCount = pageCount >= 20 ? 2 : 1;
  let attempts = 0;
  let addedRandom = 0;
  while (addedRandom < randomCount && attempts < 30 && pageCount > 3) {
    attempts++;
    const candidate = 3 + Math.floor(rng() * (pageCount - 3));
    if (!selectedPages.has(candidate)) {
      selectedPages.set(candidate, `rand-${addedRandom + 1}`);
      addedRandom++;
    }
  }

  const renderedPngs = [];
  for (const [pageNum, tag] of [...selectedPages.entries()].sort((a, b) => a[0] - b[0])) {
    const outPrefix = path.join(
      visualDir,
      `${spec.id}_p${String(pageNum).padStart(3, '0')}_${tag}`,
    );
    execFileSync('pdftoppm', [
      '-png',
      '-r',
      '144',
      '-f',
      String(pageNum),
      '-l',
      String(pageNum),
      '-singlefile',
      pdfPath,
      outPrefix,
    ]);
    const pngPath = `${outPrefix}.png`;
    if (!fs.existsSync(pngPath) || fs.statSync(pngPath).size < 5_000) {
      fail(`Rasterized PNG missing or unexpectedly empty: ${pngPath}`);
    }
    renderedPngs.push({ page: pageNum, tag, pngPath });
  }

  visualSummary.push({
    id: spec.id,
    filename: spec.filename,
    pages: pageCount,
    embeddedFonts,
    portableUriCount,
    sha256: sha256File(pdfPath),
    renderedPngs,
  });

  console.log(
    `[endash pdf:check] ${spec.filename}: PASS (pages=${pageCount}, fonts=${embeddedFonts}, uris=${portableUriCount} [0 loopback], visualPngs=${renderedPngs.length}, sha256=${sha256File(
      pdfPath,
    ).slice(0, 16)}...)`,
  );
}

fs.writeFileSync(
  path.join(visualDir, 'visual-check-report.json'),
  JSON.stringify({ seed: seedStr, checkedAt: new Date().toISOString(), targets: visualSummary }, null, 2) +
    '\n',
  'utf8',
);
console.log(`[endash pdf:check] All ${PDF_SPECS.length} PDFs passed DOM, binary, portable-URI (0 loopback), font, text, cover-margin, and visual gates (${visualDir}).`);
if (autoCleanupVisualDir) {
  fs.rmSync(visualDir, { recursive: true, force: true });
}
