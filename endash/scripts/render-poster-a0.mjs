#!/usr/bin/env node
/**
 * Standalone ISO A0 Conference Poster Generator & Automated Visual/PDF/Pin Verifier
 * (`endash/scripts/render-poster-a0.mjs`).
 *
 * Generates the 1-page Portrait ISO A0 (`841 mm × 1189 mm` = `2383.94 pt × 3370.39 pt`)
 * conference poster presenting the core Formal Type Theory of `endash`,
 * rendered via offline KaTeX WOFF2 fonts + headless Playwright Chromium + `pdf-lib` + `qpdf`,
 * together with the single 300 DPI raster preview `poster-functorial-type-theory.png` (`< 10 MiB`)
 * and `poster-manifest.json`.
 *
 * Usage:
 *   node endash/scripts/render-poster-a0.mjs [outDir] [--spec-doc <path>] [--readme-doc <path>]
 */

import assert from 'node:assert/strict';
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

const measured = JSON.parse(fs.readFileSync(path.join(endashRoot,
  fs.existsSync(path.join(endashRoot, 'prebuilt/measurements.json')) ? 'prebuilt' : 'dist',
  'measurements.json'), 'utf8'));
assert.match(measured.sourceSha256, /^[a-f0-9]{64}$/);
export const POSTER_SPEC_PINS = Object.freeze({
  endashVersion: measured.version,
  specVersion: measured.kernelVersion.slice(1),
  tcbLocFormatted: measured.totalTcbLoc.toLocaleString('en-US'),
  coreAstConstructors: measured.coreAstTags,
  judgmentCount: 7,
  verifiedDeclarationsFormatted: measured.declaredTotal.toLocaleString('en-US'),
  monographVolumes: measured.monographVolumes,
  activeTestFiles: measured.activeTestFiles,
  ncRange: 'NC-1..NC-52b',
});

export function verifyPosterSpecPins({
  rootDir = endashRoot,
  specDocPath,
  readmeDocPath,
} = {}) {
  const resolvedSpec =
    specDocPath ??
    (fs.existsSync(path.join(rootDir, 'public-docs', 'FORMAL_TYPE_THEORY.md'))
      ? path.join(rootDir, 'public-docs', 'FORMAL_TYPE_THEORY.md')
      : path.join(rootDir, 'FORMAL_TYPE_THEORY.md'));

  const resolvedReadme =
    readmeDocPath ??
    (fs.existsSync(path.join(rootDir, 'public-docs', 'README.md'))
      ? path.join(rootDir, 'public-docs', 'README.md')
      : path.join(rootDir, 'README.md'));

  if (!fs.existsSync(resolvedSpec)) {
    throw new Error(`[POSTER_SPEC_PIN_DRIFT] Missing Formal Type Theory spec at ${resolvedSpec}`);
  }
  if (!fs.existsSync(resolvedReadme)) {
    throw new Error(`[POSTER_SPEC_PIN_DRIFT] Missing public README at ${resolvedReadme}`);
  }

  const specTxt = fs.readFileSync(resolvedSpec, 'utf8');
  const readmeTxt = fs.readFileSync(resolvedReadme, 'utf8');

  if (!new RegExp(`\\b${POSTER_SPEC_PINS.tcbLocFormatted}\\s+LOC\\b`).test(specTxt)) {
    throw new Error(
      `[POSTER_SPEC_PIN_DRIFT] Expected TCB '${POSTER_SPEC_PINS.tcbLocFormatted} LOC' in ${resolvedSpec}`,
    );
  }
  if (
    !new RegExp(`\`${POSTER_SPEC_PINS.coreAstConstructors}\`\\s+AST\\s+constructors`).test(specTxt)
  ) {
    throw new Error(
      `[POSTER_SPEC_PIN_DRIFT] Expected '\`${POSTER_SPEC_PINS.coreAstConstructors}\` AST constructors' in ${resolvedSpec}`,
    );
  }
  if (!new RegExp(`\`${POSTER_SPEC_PINS.judgmentCount}\`\\s+judgment\\s+forms`).test(specTxt)) {
    throw new Error(
      `[POSTER_SPEC_PIN_DRIFT] Expected '\`${POSTER_SPEC_PINS.judgmentCount}\` judgment forms' in ${resolvedSpec}`,
    );
  }
  if (!/\bw-grpd\b/.test(specTxt) || !/Trunc\(d,\s*X\)/.test(specTxt)) {
    throw new Error(
      `[POSTER_SPEC_PIN_DRIFT] Expected v2.1.0 'w-grpd' (WType) and 'Trunc(d, X)' primitives in ${resolvedSpec}`,
    );
  }
  if (!new RegExp(`\\b${POSTER_SPEC_PINS.verifiedDeclarationsFormatted}\\b`).test(readmeTxt)) {
    throw new Error(
      `[POSTER_SPEC_PIN_DRIFT] Expected '${POSTER_SPEC_PINS.verifiedDeclarationsFormatted}' verified declarations in ${resolvedReadme}`,
    );
  }

  const seriesPath = path.join(rootDir, 'books', 'series.json');
  if (fs.existsSync(seriesPath)) {
    const series = JSON.parse(fs.readFileSync(seriesPath, 'utf8'));
    const volCount = Array.isArray(series.volumes) ? series.volumes.length : 0;
    if (volCount !== POSTER_SPEC_PINS.monographVolumes) {
      throw new Error(
        `[POSTER_SPEC_PIN_DRIFT] Expected ${POSTER_SPEC_PINS.monographVolumes} monograph volumes in ${seriesPath}, got ${volCount}`,
      );
    }
  }
}

function resolveToolModule(pkgName) {
  const searchPaths = [
    endashRoot,
    parentRoot,
    path.join(parentRoot, 'node_modules', '.pnpm'),
  ].filter((p) => fs.existsSync(p));
  const resolved = requireFrom.resolve(pkgName, { paths: searchPaths });
  return { mod: requireFrom(resolved), resolvedPath: resolved };
}

export const MACROS = {
  '\\Grpd': '\\mathsf{Grpd}',
  '\\StrictCat': '\\mathsf{StrictCat}',
  '\\GrayCat': '\\mathsf{GrayCat}',
  '\\GrpdCat': '\\mathsf{Grpd\\_cat}',
  '\\CatCart': '\\mathsf{Cat\\_cart}',
  '\\CatLax': '\\mathsf{Cat\\_lax}',
  '\\Functor': '\\mathsf{Functor}',
  '\\Transf': '\\mathsf{Transf}',
  '\\Catd': '\\mathsf{Catd}',
  '\\Functord': '\\mathsf{Functord}',
  '\\Obj': '\\mathsf{Obj}',
  '\\Hom': '\\mathsf{Hom}',
  '\\Homd': '\\mathsf{Homd}',
  '\\Path': '\\mathsf{Path}',
  '\\Groupoidify': '\\mathsf{Groupoidify}',
  '\\CoreIncl': '\\mathsf{Core\\_incl}',
  '\\Dual': '\\mathsf{Dual}',
  '\\Const': '\\mathsf{Const}',
  '\\WalkingEnd': '\\mathsf{WalkingEnd}',
  '\\WalkingArrow': '\\mathsf{WalkingArrow}',
  '\\Sheafify': '\\mathsf{Sheafify}',
  '\\Pushout': '\\mathsf{Pushout}',
  '\\Trunc': '\\mathsf{Trunc}',
  '\\IsTrunc': '\\mathsf{IsTrunc}',
  '\\WType': '\\mathsf{W}',
  '\\supm': '\\mathsf{sup}',
  '\\welim': '\\mathsf{w\\_elim}',
  '\\truncInd': '\\mathsf{trunc\\_ind}',
  '\\Unit': '\\mathsf{Unit}',
  '\\Empty': '\\mathsf{Empty}',
  '\\IsSet': '\\mathsf{IsSet}',
  '\\IsIso': '\\mathsf{IsIso}',
  '\\id': '\\mathsf{id}',
  '\\refl': '\\mathsf{refl}',
  '\\sym': '\\mathsf{sym}',
  '\\ap': '\\mathsf{ap}',
  '\\apd': '\\mathsf{apd}',
  '\\coe': '\\mathsf{coe}',
  '\\ua': '\\mathsf{ua}',
  '\\OneCat': '\\mathbb{1}_{\\mathsf{cat}}',
  '\\SOne': '\\mathbb{S}^1',
  '\\Nat': '\\mathbb{N}',
  '\\Int': '\\mathbb{Z}',
  '\\DGrp': '\\mathcal{D}',
  '\\lax': '\\mathsf{lax}',
  '\\oplax': '\\mathsf{oplax}',
  '\\cart': '\\mathsf{cart}',
  '\\fun': '\\mathsf{fun}',
  '\\natm': '\\mathsf{nat}',
  '\\objm': '\\mathsf{obj}',
};

// ----------------------------------------------------------------------------
// ISO/IEC 18004 Standard-Compliant Vector QR Code Generator (Version 3-L)
// ----------------------------------------------------------------------------
export function generateQrCodeSvg(url, darkColor = '#0f172a', lightColor = '#ffffff') {
  const bytes = Buffer.from(url, 'utf8');
  const size = 29; // Version 3: 29x29 modules
  const dataCap = 55; // Version 3-L: 55 data codewords
  const ecLen = 15; // Version 3-L: 15 EC codewords (1 block, 70 total)
  assert.ok(bytes.length + 3 <= dataCap, `URL too long for QR V3-L (${bytes.length})`);

  const exp = new Uint8Array(512);
  const log = new Uint8Array(256);
  let x = 1;
  for (let i = 0; i < 255; i++) {
    exp[i] = x;
    log[x] = i;
    x <<= 1;
    if (x & 0x100) x ^= 0x11d;
  }
  for (let i = 255; i < 512; i++) exp[i] = exp[i - 255];
  const gfMul = (a, b) => (a === 0 || b === 0 ? 0 : exp[log[a] + log[b]]);

  const polyGen = (deg) => {
    let g = [1];
    for (let i = 0; i < deg; i++) {
      const next = new Array(g.length + 1).fill(0);
      for (let j = 0; j < g.length; j++) {
        next[j] ^= g[j];
        next[j + 1] ^= gfMul(g[j], exp[i]);
      }
      g = next;
    }
    return g;
  };

  assert.deepEqual(
    polyGen(7)
      .slice(1)
      .map((v) => log[v]),
    [87, 229, 146, 149, 238, 102, 21],
  );

  const bits = [];
  const pushBits = (val, len) => {
    for (let i = len - 1; i >= 0; i--) bits.push((val >>> i) & 1);
  };
  pushBits(0b0100, 4);
  pushBits(bytes.length, 8);
  for (const b of bytes) pushBits(b, 8);
  for (let i = 0; i < 4 && bits.length < dataCap * 8; i++) bits.push(0);
  while (bits.length % 8 !== 0) bits.push(0);

  const data = [];
  for (let i = 0; i < bits.length; i += 8) {
    let v = 0;
    for (let j = 0; j < 8; j++) v = (v << 1) | bits[i + j];
    data.push(v);
  }
  let padToggle = true;
  while (data.length < dataCap) {
    data.push(padToggle ? 0xec : 0x11);
    padToggle = !padToggle;
  }

  const gen = polyGen(ecLen);
  const rem = new Array(ecLen).fill(0);
  for (const b of data) {
    const factor = b ^ rem[0];
    rem.shift();
    rem.push(0);
    for (let j = 0; j < ecLen; j++) rem[j] ^= gfMul(gen[j + 1], factor);
  }
  const codewords = [...data, ...rem];
  assert.equal(codewords.length, 70);

  const grid = Array.from({ length: size }, () => new Int8Array(size).fill(-1));
  const reserved = Array.from({ length: size }, () => new Uint8Array(size));

  const setModule = (r, c, val) => {
    if (r < 0 || r >= size || c < 0 || c >= size) return;
    grid[r][c] = val ? 1 : 0;
    reserved[r][c] = 1;
  };

  const placeFinder = (topR, leftC) => {
    for (let dr = -1; dr <= 7; dr++) {
      for (let dc = -1; dc <= 7; dc++) {
        const inOuter = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
        const onBorder = dr === 0 || dr === 6 || dc === 0 || dc === 6;
        const inCenter = dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4;
        setModule(topR + dr, leftC + dc, inOuter && (onBorder || inCenter) ? 1 : 0);
      }
    }
  };

  placeFinder(0, 0);
  placeFinder(0, size - 7);
  placeFinder(size - 7, 0);

  for (let dr = -2; dr <= 2; dr++) {
    for (let dc = -2; dc <= 2; dc++) {
      const dist = Math.max(Math.abs(dr), Math.abs(dc));
      setModule(22 + dr, 22 + dc, dist === 2 || dist === 0 ? 1 : 0);
    }
  }

  for (let i = 8; i < size - 8; i++) {
    if (!reserved[6][i]) setModule(6, i, i % 2 === 0 ? 1 : 0);
    if (!reserved[i][6]) setModule(i, 6, i % 2 === 0 ? 1 : 0);
  }

  setModule(size - 8, 8, 1);

  const formatWord = 0x77c4;
  const coords1 = [
    [8, 0], [8, 1], [8, 2], [8, 3], [8, 4], [8, 5], [8, 7], [8, 8],
    [7, 8], [5, 8], [4, 8], [3, 8], [2, 8], [1, 8], [0, 8],
  ];
  const coords2 = [
    [size - 1, 8], [size - 2, 8], [size - 3, 8], [size - 4, 8], [size - 5, 8], [size - 6, 8], [size - 7, 8],
    [8, size - 8], [8, size - 7], [8, size - 6], [8, size - 5], [8, size - 4], [8, size - 3], [8, size - 2], [8, size - 1],
  ];
  for (let idx = 0; idx < 15; idx++) {
    const bit = (formatWord >>> (14 - idx)) & 1;
    setModule(coords1[idx][0], coords1[idx][1], bit);
    setModule(coords2[idx][0], coords2[idx][1], bit);
  }

  const payloadBits = [];
  for (const cw of codewords) {
    for (let b = 7; b >= 0; b--) payloadBits.push((cw >>> b) & 1);
  }
  for (let r = 0; r < 7; r++) payloadBits.push(0);

  let bitPtr = 0;
  let upward = true;
  for (let rightCol = size - 1; rightCol >= 1; rightCol -= 2) {
    if (rightCol === 6) rightCol = 5;
    for (let step = 0; step < size; step++) {
      const r = upward ? size - 1 - step : step;
      for (const c of [rightCol, rightCol - 1]) {
        if (!reserved[r][c]) {
          const rawBit = bitPtr < payloadBits.length ? payloadBits[bitPtr++] : 0;
          const masked = ((r + c) % 2 === 0 ? 1 : 0) ^ rawBit;
          grid[r][c] = masked;
        }
      }
    }
    upward = !upward;
  }

  const quiet = 2;
  const total = size + quiet * 2;
  const rects = [];
  for (let r = 0; r < size; r++) {
    for (let c = 0; c < size; c++) {
      if (grid[r][c] === 1) {
        rects.push(`<rect x="${c + quiet}" y="${r + quiet}" width="1" height="1" fill="${darkColor}"/>`);
      }
    }
  }
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${total} ${total}" shape-rendering="crispEdges" role="img" aria-label="QR code for ${url}"><rect width="${total}" height="${total}" fill="${lightColor}" rx="1.2"/>${rects.join('')}</svg>`;
}

// ----------------------------------------------------------------------------
// Inline Vector SVG Diagrams (Adjoint Triple + Coinductive 3-Cell Cylinder)
// ----------------------------------------------------------------------------
const SVG_SERIF = "'KaTeX_Main', 'Liberation Serif', 'DejaVu Serif', 'Noto Sans Math', serif";
const SVG_SANS = "'KaTeX_SansSerif', 'Noto Sans', 'DejaVu Sans', sans-serif";

export const adjointTripleSvg = `
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 940 262" class="diagram-svg" role="img" aria-label="Adjoint triple Groupoidify dashv Path dashv Obj">
  <defs>
    <marker id="arr-navy" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#1e3a8a"/>
    </marker>
    <marker id="arr-teal" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#0f766e"/>
    </marker>
    <marker id="arr-rust" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#9a3412"/>
    </marker>
  </defs>

  <!-- Left Universe Box: StrictCat <= GrayCat -->
  <rect x="12" y="18" width="272" height="186" rx="12" fill="#f0fdfa" stroke="#0f766e" stroke-width="2.5"/>
  <text x="148" y="52" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="22" fill="#0f524b">Directed ω-Categories</text>
  <text x="148" y="83" text-anchor="middle" font-family="${SVG_SERIF}" font-size="19.5" fill="#0f172a">StrictCat(u) ≤ GrayCat(u)</text>
  <line x1="32" y1="99" x2="264" y2="99" stroke="#99f6e4" stroke-width="1.6"/>
  <text x="148" y="125" text-anchor="middle" font-family="${SVG_SANS}" font-size="15" fill="#1e293b">• Strict ω-functors + lax ω-transfors</text>
  <text x="148" y="150" text-anchor="middle" font-family="${SVG_SANS}" font-size="15" fill="#1e293b">• Cat<tspan dy="3.5" font-size="11.5">cart</tspan><tspan dy="-3.5">(u) : Strict,  Cat</tspan><tspan dy="3.5" font-size="11.5">lax</tspan><tspan dy="-3.5">(u) : Gray</tspan></text>
  <text x="148" y="175" text-anchor="middle" font-family="${SVG_SANS}" font-size="15" fill="#1e293b">• Non-invertible k-cells ∀ k ≥ 1</text>

  <!-- Right Universe Box: Grpd(u) -->
  <rect x="656" y="18" width="272" height="186" rx="12" fill="#eff6ff" stroke="#1e3a8a" stroke-width="2.5"/>
  <text x="792" y="52" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="22" fill="#1e3a8a">Univalent ∞-Groupoids</text>
  <text x="792" y="83" text-anchor="middle" font-family="${SVG_SERIF}" font-size="19.5" fill="#0f172a">Grpd(u) : Grpd(u + 1)</text>
  <line x1="676" y1="99" x2="908" y2="99" stroke="#bfdbfe" stroke-width="1.6"/>
  <text x="792" y="125" text-anchor="middle" font-family="${SVG_SANS}" font-size="15" fill="#1e293b">• Π, Σ, W(A, B), associative Id<tspan dy="3.5" font-size="11.5">X</tspan><tspan dy="-3.5">(x, y)</tspan></text>
  <text x="792" y="150" text-anchor="middle" font-family="${SVG_SANS}" font-size="15" fill="#1e293b">• Univalence coe(ua e, a) ≡ e.to(a)</text>
  <text x="792" y="175" text-anchor="middle" font-family="${SVG_SANS}" font-size="15" fill="#1e293b">• HITs: 𝕊¹, Pushout, ‖X‖<tspan dy="3.5" font-size="11.5">d−1</tspan><tspan dy="-3.5"> (d ∈ ℕ)</tspan></text>

  <!-- Top Arrow: Groupoidify (C -> Grpd) -->
  <text x="470" y="21" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="18.5" fill="#9a3412">Groupoidify(C)  (freely inverts cells)</text>
  <path d="M 292 50 C 398 28, 542 28, 646 50" fill="none" stroke="#9a3412" stroke-width="2.7" marker-end="url(#arr-rust)"/>

  <!-- Turnstile 1 -->
  <text x="470" y="69" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="19" fill="#475569">⊥</text>

  <!-- Middle Arrow: Path (Grpd -> StrictCat) -->
  <path d="M 648 101 L 294 101" fill="none" stroke="#0f766e" stroke-width="3" marker-end="url(#arr-teal)"/>
  <rect x="358" y="84" width="224" height="31" rx="6.5" fill="#ffffff" stroke="#5eead4" stroke-width="1.6"/>
  <text x="470" y="105" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="19" fill="#0f766e">Path(X) : StrictCat(u)</text>

  <!-- Turnstile 2 -->
  <text x="470" y="137" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="19" fill="#475569">⊥</text>

  <!-- Bottom Arrow: Obj (C -> Grpd) -->
  <path d="M 292 148 C 398 172, 542 172, 646 148" fill="none" stroke="#1e3a8a" stroke-width="2.7" marker-end="url(#arr-navy)"/>
  <text x="470" y="191" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="18" fill="#1e3a8a">Obj(C)  (underlying object ∞-groupoid)</text>

  <!-- Full-Width Judgmental Computation + One-Way Core_incl Strip -->
  <rect x="12" y="214" width="916" height="38" rx="8" fill="#fffbeb" stroke="#f59e0b" stroke-width="1.7"/>
  <text x="470" y="239" text-anchor="middle" font-family="${SVG_SERIF}" font-size="18" fill="#78350f">Obj(Path X) ≡ X,     Hom<tspan dy="4" font-size="13.5">Path(X)</tspan><tspan dy="-4">(x, y) ≡ Path(x =</tspan><tspan dy="4" font-size="13.5">X</tspan><tspan dy="-4"> y),     Core_incl : Path(Obj C) → C  (1-way inclusion)</tspan></text>
</svg>
`;

export const cylinderDiagramSvg = `
<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 720 198" class="cylinder-svg" role="img" aria-label="Coinductive 3-cell cylinder filler for a lax 2-modification">
  <defs>
    <marker id="c-arr" viewBox="0 0 10 10" refX="8.2" refY="5" markerWidth="6.2" markerHeight="6.2" orient="auto-start-reverse">
      <path d="M 0 1.5 L 8.8 5 L 0 8.5 z" fill="#0f172a"/>
    </marker>
    <marker id="c-arr-teal" viewBox="0 0 10 10" refX="8.2" refY="5" markerWidth="6.2" markerHeight="6.2" orient="auto-start-reverse">
      <path d="M 0 1.5 L 8.8 5 L 0 8.5 z" fill="#0f766e"/>
    </marker>
    <marker id="c-arr-amber" viewBox="0 0 10 10" refX="8.2" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
      <path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="#b45309"/>
    </marker>
  </defs>

  <rect x="4" y="4" width="712" height="190" rx="10" fill="#f8fafc" stroke="#cbd5e1" stroke-width="1.8"/>

  <!-- Left Square: Composite 1 -->
  <circle cx="48" cy="40" r="4.2" fill="#0f172a"/>
  <text x="38" y="34" text-anchor="end" font-family="${SVG_SERIF}" font-size="17" fill="#0f172a">F[x]</text>
  <circle cx="204" cy="40" r="4.2" fill="#0f172a"/>
  <text x="214" y="34" font-family="${SVG_SERIF}" font-size="17" fill="#0f172a">F[y]</text>
  <circle cx="48" cy="154" r="4.2" fill="#0f172a"/>
  <text x="38" y="164" text-anchor="end" font-family="${SVG_SERIF}" font-size="17" fill="#0f172a">G[x]</text>
  <circle cx="204" cy="154" r="4.2" fill="#0f172a"/>
  <text x="214" y="164" font-family="${SVG_SERIF}" font-size="17" fill="#0f172a">G[y]</text>

  <line x1="57" y1="40" x2="193" y2="40" stroke="#0f172a" stroke-width="1.9" marker-end="url(#c-arr)"/>
  <text x="126" y="29" text-anchor="middle" font-family="${SVG_SERIF}" font-size="16" fill="#0f172a">F[f]</text>
  <line x1="57" y1="154" x2="193" y2="154" stroke="#0f172a" stroke-width="1.9" marker-end="url(#c-arr)"/>
  <text x="126" y="176" text-anchor="middle" font-family="${SVG_SERIF}" font-size="16" fill="#0f172a">G[f]</text>

  <!-- Left vertical: epsilon_x -->
  <line x1="48" y1="49" x2="48" y2="143" stroke="#0f766e" stroke-width="2" marker-end="url(#c-arr-teal)"/>
  <text x="36" y="101" text-anchor="end" font-family="${SVG_SERIF}" font-size="17" fill="#0f766e">ε<tspan dy="3.5" font-size="12.5">x</tspan></text>

  <!-- Right vertical bigon: epsilon_y => eta_y via theta_y -->
  <path d="M 197 48 Q 173 97 197 144" fill="none" stroke="#0f766e" stroke-width="1.9" marker-end="url(#c-arr-teal)"/>
  <text x="176" y="114" text-anchor="end" font-family="${SVG_SERIF}" font-size="16" fill="#0f766e">ε<tspan dy="3.5" font-size="12">y</tspan></text>
  <path d="M 211 48 Q 236 97 211 144" fill="none" stroke="#0f766e" stroke-width="1.9" marker-end="url(#c-arr-teal)"/>
  <text x="233" y="102" font-family="${SVG_SERIF}" font-size="16" fill="#0f766e">η<tspan dy="3.5" font-size="12">y</tspan></text>
  <line x1="188" y1="97" x2="219" y2="97" stroke="#b45309" stroke-width="2" marker-end="url(#c-arr-amber)"/>
  <text x="204" y="87" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="15.5" fill="#b45309">θ<tspan dy="3.5" font-size="11.5">y</tspan></text>

  <!-- Interior 2-cell: epsilon_lax(f) -->
  <line x1="82" y1="126" x2="140" y2="68" stroke="#0f766e" stroke-width="2.1" marker-end="url(#c-arr-teal)"/>
  <text x="108" y="84" text-anchor="end" font-family="${SVG_SERIF}" font-weight="700" font-size="15.5" fill="#0f766e">ε<tspan dy="3.5" font-size="11.5">lax</tspan><tspan dy="-3.5">(f)</tspan></text>

  <!-- Center 3-Cell Cylinder Box -->
  <rect x="266" y="65" width="188" height="64" rx="9" fill="#fffbeb" stroke="#f59e0b" stroke-width="2"/>
  <text x="360" y="90" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="17" fill="#92400e">θ<tspan dy="3.5" font-size="12.5">lax</tspan><tspan dy="-3.5">(x, y)</tspan><tspan dy="3.5" font-size="12.5">f</tspan><tspan dy="-3.5">  (3-cell)</tspan></text>
  <line x1="292" y1="112" x2="424" y2="112" stroke="#b45309" stroke-width="2.6" marker-end="url(#c-arr-amber)"/>

  <!-- Right Square: Composite 2 -->
  <circle cx="516" cy="40" r="4.2" fill="#0f172a"/>
  <text x="506" y="34" text-anchor="end" font-family="${SVG_SERIF}" font-size="17" fill="#0f172a">F[x]</text>
  <circle cx="672" cy="40" r="4.2" fill="#0f172a"/>
  <text x="682" y="34" font-family="${SVG_SERIF}" font-size="17" fill="#0f172a">F[y]</text>
  <circle cx="516" cy="154" r="4.2" fill="#0f172a"/>
  <text x="506" y="164" text-anchor="end" font-family="${SVG_SERIF}" font-size="17" fill="#0f172a">G[x]</text>
  <circle cx="672" cy="154" r="4.2" fill="#0f172a"/>
  <text x="682" y="164" font-family="${SVG_SERIF}" font-size="17" fill="#0f172a">G[y]</text>

  <line x1="525" y1="40" x2="661" y2="40" stroke="#0f172a" stroke-width="1.9" marker-end="url(#c-arr)"/>
  <text x="594" y="29" text-anchor="middle" font-family="${SVG_SERIF}" font-size="16" fill="#0f172a">F[f]</text>
  <line x1="525" y1="154" x2="661" y2="154" stroke="#0f172a" stroke-width="1.9" marker-end="url(#c-arr)"/>
  <text x="594" y="176" text-anchor="middle" font-family="${SVG_SERIF}" font-size="16" fill="#0f172a">G[f]</text>

  <!-- Left vertical bigon: epsilon_x => eta_x via theta_x -->
  <path d="M 509 48 Q 484 97 509 144" fill="none" stroke="#0f766e" stroke-width="1.9" marker-end="url(#c-arr-teal)"/>
  <text x="488" y="102" text-anchor="end" font-family="${SVG_SERIF}" font-size="16" fill="#0f766e">ε<tspan dy="3.5" font-size="12">x</tspan></text>
  <path d="M 523 48 Q 547 97 523 144" fill="none" stroke="#0f766e" stroke-width="1.9" marker-end="url(#c-arr-teal)"/>
  <text x="545" y="84" font-family="${SVG_SERIF}" font-size="16" fill="#0f766e">η<tspan dy="3.5" font-size="12">x</tspan></text>
  <line x1="500" y1="97" x2="531" y2="97" stroke="#b45309" stroke-width="2" marker-end="url(#c-arr-amber)"/>
  <text x="516" y="87" text-anchor="middle" font-family="${SVG_SERIF}" font-weight="700" font-size="15.5" fill="#b45309">θ<tspan dy="3.5" font-size="11.5">x</tspan></text>

  <!-- Right vertical: eta_y -->
  <line x1="672" y1="49" x2="672" y2="143" stroke="#0f766e" stroke-width="2" marker-end="url(#c-arr-teal)"/>
  <text x="684" y="101" font-family="${SVG_SERIF}" font-size="17" fill="#0f766e">η<tspan dy="3.5" font-size="12.5">y</tspan></text>

  <!-- Interior 2-cell: eta_lax(f) -->
  <line x1="572" y1="126" x2="630" y2="68" stroke="#0f766e" stroke-width="2.1" marker-end="url(#c-arr-teal)"/>
  <text x="612" y="122" font-family="${SVG_SERIF}" font-weight="700" font-size="15.5" fill="#0f766e">η<tspan dy="3.5" font-size="11.5">lax</tspan><tspan dy="-3.5">(f)</tspan></text>
</svg>
`;

export function buildPosterHtml(katex, localKatexCss) {
  let mathRenderCount = 0;
  function m(tex) {
    mathRenderCount++;
    return katex.renderToString(tex, {
      displayMode: false,
      throwOnError: true,
      strict: 'ignore',
      macros: MACROS,
    });
  }

  function ruleBox(premisesTex, conclusionTex, label) {
    const premLines = Array.isArray(premisesTex)
      ? premisesTex.map((line) => `<div>${m(line)}</div>`).join('')
      : premisesTex
        ? `<div>${m(premisesTex)}</div>`
        : '&nbsp;';
    return `<div class="gentzen-rule">
      <div class="gentzen-frac">
        <div class="gentzen-prem">${premLines}</div>
        <div class="gentzen-bar"></div>
        <div class="gentzen-conc">${m(conclusionTex)}</div>
      </div>
      <div class="gentzen-label">${label}</div>
    </div>`;
  }

  const qrSvg = generateQrCodeSvg('https://github.com/hotdocx/endash');

  const html = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Functorial Type Theory: A Proof Assistant for ω-Categories — Formal Type Theory Poster (A0)</title>
<style>
${localKatexCss}

@page {
  size: 841mm 1189mm;
  margin: 0;
}

* {
  box-sizing: border-box;
}

html, body {
  margin: 0;
  padding: 0;
  width: 841mm;
  height: 1189mm;
  overflow: hidden;
  background: #eaeff5;
  color: #0f172a;
  font-family: 'KaTeX_SansSerif', 'Noto Sans', 'DejaVu Sans', sans-serif;
  -webkit-print-color-adjust: exact;
  print-color-adjust: exact;
}

.poster-canvas {
  width: 841mm;
  height: 1189mm;
  padding: 12mm 13mm 10.5mm 13mm;
  display: grid;
  grid-template-rows: auto auto minmax(0, 1fr) auto;
  gap: 7mm;
}

/* 1. Top Hero Banner */
.hero-banner {
  background: linear-gradient(135deg, #0b172a 0%, #162a4a 58%, #1b3864 100%);
  color: #ffffff;
  border-radius: 4mm;
  padding: 8.5mm 11mm;
  border-bottom: 2.4mm solid #d97706;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10mm;
  box-shadow: 0 2mm 6mm rgba(15, 23, 42, 0.14);
}

.hero-main {
  flex: 1;
  min-width: 0;
}

.hero-eyebrow {
  display: inline-block;
  font-size: 14.5pt;
  font-weight: 700;
  letter-spacing: 0.1em;
  text-transform: uppercase;
  color: #fbbf24;
  background: rgba(251, 191, 36, 0.13);
  border: 0.35mm solid rgba(251, 191, 36, 0.45);
  border-radius: 1.8mm;
  padding: 1.4mm 4mm;
  margin-bottom: 3.2mm;
}

.hero-title {
  margin: 0;
  font-family: 'KaTeX_Main', 'Liberation Serif', 'DejaVu Serif', serif;
  font-size: 58pt;
  font-weight: 700;
  line-height: 1.06;
  letter-spacing: -0.012em;
  color: #ffffff;
}

.hero-subtitle {
  margin: 3.4mm 0 4.8mm 0;
  font-size: 23.2pt;
  line-height: 1.3;
  color: #dbeafe;
  font-weight: 400;
}

.hero-pills {
  display: flex;
  flex-wrap: wrap;
  gap: 3.6mm;
}

.hero-pill {
  font-size: 15.8pt;
  font-weight: 600;
  color: #f8fafc;
  background: rgba(255, 255, 255, 0.12);
  border: 0.35mm solid rgba(255, 255, 255, 0.28);
  border-radius: 2mm;
  padding: 1.8mm 4.4mm;
}

.hero-qr-card {
  background: #ffffff;
  color: #0f172a;
  border-radius: 3.4mm;
  padding: 5mm 6.2mm;
  display: flex;
  align-items: center;
  gap: 5.5mm;
  border: 0.45mm solid #cbd5e1;
  flex-shrink: 0;
}

.hero-qr-box {
  width: 46mm;
  height: 46mm;
  flex-shrink: 0;
}

.hero-qr-box svg {
  width: 100%;
  height: 100%;
  display: block;
}

.hero-qr-links {
  display: flex;
  flex-direction: column;
  gap: 2mm;
  font-size: 15pt;
  line-height: 1.28;
}

.hero-qr-links .qr-heading {
  font-size: 13.2pt;
  font-weight: 700;
  text-transform: uppercase;
  letter-spacing: 0.07em;
  color: #b45309;
}

.hero-qr-links code {
  font-family: 'KaTeX_Typewriter', 'DejaVu Sans Mono', monospace;
  font-size: 15.4pt;
  font-weight: 700;
  color: #0f172a;
}

.hero-qr-links .qr-sub {
  font-size: 14pt;
  color: #334155;
}

/* 2. Architectural Centerpiece Strip */
.bridge-strip {
  background: #ffffff;
  border-radius: 3.5mm;
  border: 0.45mm solid #cbd5e1;
  border-left: 2.2mm solid #d97706;
  padding: 5.5mm 7.5mm;
  display: grid;
  grid-template-columns: 48.5% 1fr;
  gap: 7.5mm;
  align-items: center;
  box-shadow: 0 1mm 3mm rgba(15, 23, 42, 0.05);
}

.diagram-svg {
  width: 100%;
  height: auto;
  max-height: 82mm;
  display: block;
}

.safeguards-box {
  display: flex;
  flex-direction: column;
  gap: 3mm;
}

.safeguards-title {
  font-family: 'KaTeX_Main', 'Liberation Serif', serif;
  font-size: 24pt;
  font-weight: 700;
  color: #0f172a;
  margin: 0 0 0.8mm 0;
  border-bottom: 0.45mm solid #cbd5e1;
  padding-bottom: 1.6mm;
}

.safeguards-grid {
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 3.6mm 4.6mm;
}

.sg-item {
  background: #f8fafc;
  border: 0.38mm solid #cbd5e1;
  border-radius: 2.2mm;
  padding: 3.2mm 4mm;
  font-size: 16.5pt;
  line-height: 1.36;
}

.sg-item strong {
  color: #0f172a;
  font-weight: 700;
}

/* 3. Main 3-Column Poster Grid */
.columns-grid {
  display: grid;
  grid-template-columns: repeat(3, minmax(0, 1fr));
  gap: 7mm;
  min-height: 0;
}

.poster-col {
  display: flex;
  flex-direction: column;
  gap: 6.5mm;
  min-height: 0;
}

.card {
  background: #ffffff;
  border-radius: 3.4mm;
  border: 0.45mm solid #cbd5e1;
  display: flex;
  flex-direction: column;
  overflow: hidden;
  box-shadow: 0 1mm 3mm rgba(15, 23, 42, 0.05);
  min-height: 0;
}

.card-header {
  padding: 3.8mm 5.8mm;
  display: flex;
  align-items: center;
  gap: 3.5mm;
  color: #ffffff;
}

.card-header .katex {
  color: #ffffff;
  font-size: 0.96em;
}

.theme-navy .card-header {
  background: linear-gradient(90deg, #1e3a8a 0%, #254edb 100%);
}
.theme-teal .card-header {
  background: linear-gradient(90deg, #0f524b 0%, #0f766e 100%);
}
.theme-rust .card-header {
  background: linear-gradient(90deg, #7c2d12 0%, #9a3412 100%);
}

.card-num {
  background: rgba(255, 255, 255, 0.22);
  border: 0.35mm solid rgba(255, 255, 255, 0.5);
  border-radius: 1.6mm;
  padding: 0.6mm 2.8mm;
  font-family: 'KaTeX_Main', serif;
  font-size: 19pt;
  font-weight: 700;
}

.card-title {
  margin: 0;
  font-family: 'KaTeX_Main', 'Liberation Serif', serif;
  font-size: 23.8pt;
  font-weight: 700;
  letter-spacing: -0.005em;
  line-height: 1.15;
}

.card-body {
  padding: 5.2mm 5.8mm 5.2mm 5.8mm;
  font-size: 20.4pt;
  line-height: 1.38;
  display: flex;
  flex-direction: column;
  justify-content: flex-start;
  gap: 4.2mm;
  flex: 1;
  min-height: 0;
}

.card-body p {
  margin: 0;
}

.subhead {
  font-family: 'KaTeX_Main', 'Liberation Serif', serif;
  font-size: 21.6pt;
  font-weight: 700;
  color: #1e293b;
  border-left: 1.6mm solid #64748b;
  padding-left: 3mm;
  margin-top: 0.4mm;
}

.theme-navy .subhead { border-left-color: #1e3a8a; color: #1e3a8a; }
.theme-teal .subhead { border-left-color: #0f766e; color: #0f524b; }
.theme-rust .subhead { border-left-color: #9a3412; color: #7c2d12; }

/* Tables */
table.spec-table {
  width: 100%;
  border-collapse: collapse;
  font-size: 18.4pt;
  line-height: 1.32;
}

table.spec-table th {
  background: #f1f5f9;
  color: #0f172a;
  font-weight: 700;
  text-align: left;
  padding: 2.3mm 3mm;
  border-bottom: 0.55mm solid #94a3b8;
  border-top: 0.42mm solid #cbd5e1;
}

table.spec-table td {
  padding: 2.2mm 3mm;
  border-bottom: 0.32mm solid #e2e8f0;
  vertical-align: middle;
}

table.spec-table tr:nth-child(even) td {
  background: #f8fafc;
}

.rules-grid-2x2 {
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 3mm 3.2mm;
  align-items: stretch;
}

.rules-grid-2x2 .gentzen-rule {
  font-size: 15.2pt;
  padding: 2.4mm 2.4mm;
  gap: 2mm;
}

.rules-grid-2x2 .gentzen-label {
  font-size: 11.8pt;
}
.rules-grid {
  display: flex;
  flex-wrap: wrap;
  gap: 3.2mm 3.6mm;
  align-items: stretch;
}

.gentzen-rule {
  background: #f8fafc;
  border: 0.4mm solid #cbd5e1;
  border-radius: 2.2mm;
  padding: 2.8mm 3.5mm;
  display: flex;
  align-items: center;
  justify-content: center;
  gap: 2.8mm;
  flex: 1 1 auto;
  font-size: 17.2pt;
}

.gentzen-frac {
  display: inline-flex;
  flex-direction: column;
  align-items: center;
}

.gentzen-prem {
  padding: 0 1.6mm 1.2mm 1.6mm;
  display: flex;
  flex-direction: column;
  align-items: center;
  gap: 0.9mm;
  white-space: nowrap;
}

.gentzen-bar {
  width: 100%;
  height: 0.48mm;
  background: #0f172a;
}

.gentzen-conc {
  padding: 1.2mm 1.6mm 0 1.6mm;
  white-space: nowrap;
}

.gentzen-label {
  font-family: 'KaTeX_SansSerif', sans-serif;
  font-size: 13.6pt;
  font-weight: 700;
  color: #475569;
  white-space: nowrap;
}

/* Equation Callouts & Lists */
.eq-box {
  background: #f8fafc;
  border: 0.42mm solid #cbd5e1;
  border-left: 1.6mm solid #0f766e;
  border-radius: 2.2mm;
  padding: 2.9mm 3.8mm;
  font-size: 18.4pt;
  line-height: 1.38;
}

.eq-box.navy { border-left-color: #1e3a8a; }
.eq-box.amber { background: #fffbeb; border-color: #fcd34d; border-left-color: #d97706; }
.eq-box.rust { border-left-color: #9a3412; }

ul.tight-list, ol.tight-list {
  margin: 0;
  padding-left: 6.8mm;
  display: flex;
  flex-direction: column;
  gap: 2.6mm;
}

ul.tight-list li, ol.tight-list li {
  margin: 0;
}

.deriv-split {
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 3.8mm;
}

.deriv-card {
  background: #f8fafc;
  border: 0.42mm solid #cbd5e1;
  border-radius: 2.4mm;
  padding: 3.5mm 4mm;
  font-size: 18pt;
  line-height: 1.36;
  display: flex;
  flex-direction: column;
  gap: 2.4mm;
}

.deriv-card-title {
  font-family: 'KaTeX_Main', 'Liberation Serif', serif;
  font-weight: 700;
  font-size: 19.6pt;
  color: #7c2d12;
  border-bottom: 0.4mm solid #cbd5e1;
  padding-bottom: 1.3mm;
}

.cylinder-svg {
  width: 100%;
  height: auto;
  max-height: 70mm;
  display: block;
}

code.inline-code {
  font-family: 'KaTeX_Typewriter', 'DejaVu Sans Mono', monospace;
  font-size: 0.9em;
  background: #f1f5f9;
  padding: 0.2mm 1.4mm;
  border-radius: 1mm;
  color: #0f172a;
}

.status-pill-ok {
  display: inline-block;
  background: #dcfce7;
  color: #166534;
  font-weight: 700;
  font-size: 15.6pt;
  padding: 0.8mm 2.8mm;
  border-radius: 1.6mm;
  white-space: nowrap;
}

.status-pill-open {
  display: inline-block;
  background: #fef3c7;
  color: #92400e;
  font-weight: 700;
  font-size: 15.6pt;
  padding: 0.8mm 2.8mm;
  border-radius: 1.6mm;
  white-space: nowrap;
}

.katex {
  font-size: 1.01em;
}

/* 4. Footer Strip */
.footer-bar {
  background: #0f172a;
  color: #e2e8f0;
  border-radius: 2.8mm;
  padding: 3.8mm 7mm;
  display: flex;
  align-items: center;
  justify-content: space-between;
  font-size: 15.8pt;
}

.footer-bar strong {
  color: #fbbf24;
}
</style>
</head>
<body>
<div class="poster-canvas">

  <!-- ==================== ROW 1: TOP HERO BANNER ==================== -->
  <header class="hero-banner">
    <div class="hero-main">
      <div class="hero-eyebrow">Formal Type Theory Specification &nbsp;·&nbsp; endash · v${POSTER_SPEC_PINS.endashVersion} &nbsp;·&nbsp; Spec v${POSTER_SPEC_PINS.specVersion}</div>
      <h1 class="hero-title">Functorial Type Theory: A Proof Assistant for ω-Categories</h1>
      <p class="hero-subtitle">Univalent ∞-Groupoids, Directed Strict &amp; Gray ω-Categories, Coinductive ω-Transfors, and Machine-Checked Mathematics in <strong>endash</strong></p>
      <div class="hero-pills">
        <span class="hero-pill">${POSTER_SPEC_PINS.tcbLocFormatted} LOC Zero-Dependency Glued-NbE Kernel</span>
        <span class="hero-pill">${POSTER_SPEC_PINS.judgmentCount} Judgments &amp; ${POSTER_SPEC_PINS.coreAstConstructors} Explicit Core Constructors</span>
        <span class="hero-pill">${POSTER_SPEC_PINS.verifiedDeclarationsFormatted} Machine-Checked Declarations (0 Axioms)</span>
        <span class="hero-pill">${POSTER_SPEC_PINS.monographVolumes} Monograph Volumes (Vol. 0–III)</span>
      </div>
    </div>
    <div class="hero-qr-card">
      <div class="hero-qr-box">${qrSvg}</div>
      <div class="hero-qr-links">
        <span class="qr-heading">Open Specification &amp; Prover</span>
        <code>github.com/hotdocx/endash</code>
        <span class="qr-sub">Spec: <code class="inline-code">FORMAL_TYPE_THEORY.md</code></span>
        <span class="qr-sub">Live Web Prover: <code class="inline-code">hotdocx.github.io/endash</code></span>
        <span class="qr-sub">npm: <code class="inline-code">@hotdocx/endash-{kernel,stdlib}</code></span>
      </div>
    </div>
  </header>

  <!-- ==================== ROW 2: ARCHITECTURAL BRIDGE STRIP ==================== -->
  <section class="bridge-strip">
    <div>${adjointTripleSvg}</div>
    <div class="safeguards-box">
      <h2 class="safeguards-title">Why Strict ω-Functors + Coinductive Lax ω-Transfors + StrictCat ≤ GrayCat?</h2>
      <div class="safeguards-grid">
        <div class="sg-item"><strong>1. No Eckmann–Hilton Collapse:</strong> ${m('\\CatLax(u) : \\GrayCat(u+1)')} retains unilateral whiskering without Cartesian middle-four interchange, while ${m('\\Path(X)')} hosts full univalent homotopy (${m('\\pi_1(\\SOne) \\simeq \\Int')}).</div>
        <div class="sg-item"><strong>2. Decidable ω-Functoriality:</strong> Strict ω-functors avoid undecidable weak-ω coherence word problems, while positive cells of ${m('\\Functor_m(A,B)')} form an untruncated coinductive lax ω-transfor tower (${m('k \\ge 1')}).</div>
        <div class="sg-item"><strong>3. Q-Free Dependent Fibrations:</strong> Directed families are ${m('\\Catd_u(K) := \\Functor(K, \\CatCart(u))')} with ${m('\\Pi_K \\Const_K(C) \\cong \\Functor_{\\lax}(K, C)')} and 2-periodic totals ${m('\\Sigma^+(K,E), \\Sigma^-(B,H)')}—zero profunctor hierarchy ${m('Q')}.</div>
        <div class="sg-item"><strong>4. Small Trusted Core + LCF CAS:</strong> Lean-4-style <code class="inline-code">.en</code> modules, implicit unification, tactics, and <code class="inline-code">BigInt</code> SNF/Gröbner/spectral solvers elaborate to explicit Core derivations verified with <code class="inline-code">printAxioms = []</code>.</div>
      </div>
    </div>
  </section>

  <!-- ==================== ROW 3: MAIN 3-COLUMN GRID ==================== -->
  <main class="columns-grid">

    <!-- ==================== COLUMN 1 ==================== -->
    <div class="poster-col">

      <!-- CARD 1 -->
      <section class="card theme-navy" style="flex: 1.11;">
        <div class="card-header">
          <span class="card-num">1</span>
          <h2 class="card-title">Universe Stratification &amp; Classifier ω-Categories</h2>
        </div>
        <div class="card-body">
          <p>At each level the native category profiles share strict units and composition. They differ on interchange.</p>
          <ul class="tight-list">
            <li>${m('\\Grpd(u)')}: intensional Martin-Löf ∞-groupoids; embeds faithfully into ${m('\\StrictCat(u)')} via ${m('\\Path(X)')}.</li>
            <li>${m('\\StrictCat(u)')}: strict ω-categories admitting simultaneous product composition ${m('\\Hom_C(x,y) \\times \\Hom_C(y,z) \\to \\Hom_C(x,z)')} (Godement interchange holds judgmentally).</li>
            <li>${m('\\GrayCat(u)')}: sesqui-/Gray-ω-categories with unilateral composition functors ${m('(g \\circ -)')} and ${m('(- \\circ f)')}, without simultaneous ${m('\\times')}-interchange.</li>
            <li><strong>CatNatural</strong> retains paths of naturality. <strong>CatLax 0</strong> is Gray. The library supplies directed unit constraints, associators and chosen inverse witnesses.</li>
          </ul>
          <table class="spec-table">
            <thead>
              <tr><th>Classifier</th><th>Sort</th><th>Objects ${m('\\Obj(-)')}</th><th>Directed Hom ${m('\\Hom(A, B)')}</th></tr>
            </thead>
            <tbody>
              <tr><td>${m('\\GrpdCat(u)')}</td><td style="white-space:nowrap;">${m('\\StrictCat(u{+}1)')}</td><td>${m('\\Grpd(u)')}</td><td>${m('\\Path(A \\to B)')}</td></tr>
              <tr><td>${m('\\CatCart(u)')}</td><td style="white-space:nowrap;">${m('\\StrictCat(u{+}1)')}</td><td>${m('\\StrictCat(u)')}</td><td>${m('\\Functor_{\\cart}(A, B)')} (strict natural)</td></tr>
              <tr><td>${m('\\CatLax(u)')}</td><td style="white-space:nowrap;"><strong>${m('\\GrayCat(u{+}1)')}</strong></td><td>${m('\\StrictCat(u)')}</td><td>${m('\\Functor_{\\lax}(A, B)')} (lax ω-transfors)</td></tr>
            </tbody>
          </table>
          <div class="rules-grid">
            ${ruleBox('\\Gamma \\vdash C \\; \\mathsf{cat}_{\\mathsf{strict}} @ u', '\\Gamma \\vdash C \\; \\mathsf{cat}_{\\mathsf{gray}} @ u', 'CAT-SUB')}
            ${ruleBox(['\\Gamma^\\circ \\vdash A \\; \\mathsf{cat}_{s_A} @ u \\qquad \\Gamma^\\circ \\vdash B \\; \\mathsf{cat}_{s_B} @ v', 'm = \\cart \\Rightarrow s_B = \\mathsf{strict}'], '\\Gamma \\vdash \\Functor_m(A, B) \\; \\mathsf{cat}_{s_B} @ \\max(u,v)', 'C-FUNCTOR')}
          </div>
          <p><strong>Codomain Strictness Law:</strong> ${m('\\Functor_{\\lax}(A,B)')} inherits ${m('s_B')} because vertical pasting acts in ${m('\\Hom^k_B')}, whereas ${m('\\CatLax(u)')} is ${m('\\GrayCat(u+1)')} because horizontal lax composition fails Cartesian interchange.</p>
        </div>
      </section>

      <!-- CARD 2 -->
      <section class="card theme-navy" style="flex: 1.11;">
        <div class="card-header">
          <span class="card-num">2</span>
          <h2 class="card-title">Bitstream Duality Group ${m('\\DGrp')} &amp; Bunched Contexts</h2>
        </div>
        <div class="card-body">
          <p>Dimension-1 opposite ${m('T = (-)^{\\mathsf{op}}')} and all-cell opposite ${m('O = (-)^\\circ')} generate the abelian exponent-2 group of eventually-constant bitstreams ${m('\\DGrp := \\{\\sigma : \\Nat_{\\ge 1} \\to \\{0,1\\}\\} \\cong \\Int_2^* \\times \\Int_2')}, represented in ${m('O(1)')} by ${m('(\\mathsf{diff}, \\mathsf{tail}) \\in \\Nat \\times \\{0,1\\}')} with ${m('\\sigma(d) = \\mathsf{tail} \\oplus \\mathsf{bit}_{d-1}(\\mathsf{diff})')}:</p>
          <table class="spec-table">
            <thead>
              <tr><th>Gen.</th><th>${m('(\\mathsf{diff},\\mathsf{tail})')}</th><th>Bits ${m('\\sigma(1,2,3,\\dots)')}</th><th>Shift Operators &amp; Involutive Laws</th></tr>
            </thead>
            <tbody>
              <tr><td>${m('\\id, \\; T')}</td><td>${m('(0,0), \\; (1,0)')}</td><td>${m('000\\dots, \\; 100\\dots')}</td><td><strong>Hom left-shift:</strong> ${m('s_H(\\sigma)(d) := \\sigma(d+1)')}</td></tr>
              <tr><td>${m('O, \\; R')}</td><td>${m('(0,1), \\; (1,1)')}</td><td>${m('111\\dots, \\; 011\\dots')}</td><td><strong>Fibre right-shift:</strong> ${m('s_F(\\sigma)(1):=0, \\; s_F(\\sigma)(d+1):=\\sigma(d)')}</td></tr>
              <tr><td>${m('C_2, \\; C_k')}</td><td>${m('(2,0), \\; (2^{k-1},0)')}</td><td>${m('010\\dots, \\; 1 \\text{ at } k')}</td><td><strong>Section &amp; Action:</strong> ${m('s_H(s_F(\\sigma)) \\equiv \\sigma')}, &nbsp;${m('\\Dual(\\tau,\\Dual(\\sigma,C)) \\equiv \\Dual(\\tau\\circ\\sigma,C)')}</td></tr>
            </tbody>
          </table>
          <div class="subhead">Bunched Context Telescope ${m('\\Gamma = \\Sigma_0 \\;;\\; \\Sigma_1 \\;;\\; \\dots \\;;\\; \\Sigma_{s-1}')}</div>
          <div class="eq-box navy">
            ${m('\\Gamma \\;::=\\; \\cdot \\;\\mid\\; \\Gamma , x :^{\\objm} A \\;\\mid\\; \\Gamma , x :^{(\\fun,\\sigma)} C \\;\\mid\\; \\Gamma ; x :^{(\\fun,\\sigma)} C \\;\\mid\\; \\Gamma ; a :^{(\\natm,\\sigma)} C')}
          </div>
          <ul class="tight-list">
            <li><strong>Comma <code class="inline-code">,</code> vs. Semicolon <code class="inline-code">;</code>:</strong> Within ${m('\\Sigma_j')}, <code class="inline-code">,</code> models Cartesian ${m('A \\times B')} (exchange + ${m('\\StrictCat')}-gated diagonals). Across <code class="inline-code">;</code>, exchange and lax diagonals are statically forbidden.</li>
            <li><strong>Object Projection ${m('\\Gamma^\\circ')}:</strong> Resets ${m('(\\fun, \\sigma) \\mapsto (\\fun, \\id)')} since ${m('\\Obj(\\Dual(\\sigma, C)) \\equiv \\Obj(C)')}, while keeping ${m(':^{\\natm}')} locked.</li>
            <li><strong>Stage-Shifted Lock ${m('\\mathsf{lock}_\\tau(\\Gamma)')}:</strong> At stage ${m('j')} of ${m('s')}, updates ${m('(\\nu,\\sigma) \\mapsto (\\nu, \\; s_F^{(s-1)-j}(\\tau) \\circ \\sigma)')} for ${m('\\nu \\in \\{\\fun,\\natm\\}')}.</li>
          </ul>
        </div>
      </section>

      <!-- CARD 3 -->
      <section class="card theme-navy" style="flex: 1.12;">
        <div class="card-header">
          <span class="card-num">3</span>
          <h2 class="card-title">The Seven Judgments &amp; Univalent ${m('\\Grpd(u)')} Layer</h2>
        </div>
        <div class="card-body">
          <table class="spec-table">
            <thead>
              <tr><th>Core Judgment Form</th><th>Bidirectional Kernel Meaning</th></tr>
            </thead>
            <tbody>
              <tr><td>${m('\\Gamma \\vdash C \\; \\mathsf{cat}_s @ u')} &nbsp;/&nbsp; ${m('\\Gamma \\vdash A \\; \\mathsf{grpd} @ u')}</td><td>ω-category (${m('s \\in \\{\\mathsf{strict},\\mathsf{gray}\\}')}) / ∞-groupoid at ${m('u')}</td></tr>
              <tr><td>${m('\\Gamma \\vdash t \\Rightarrow A')} &nbsp;/&nbsp; ${m('\\Gamma \\vdash t \\Leftarrow A')}</td><td>Term synthesis &amp; checking modulo ${m('\\Gamma \\vdash A \\equiv B \\; \\mathsf{grpd}')}</td></tr>
              <tr><td>${m('\\Gamma \\vdash_{\\fun} e : C')}</td><td>Well-moded functorial object expression in ω-category ${m('C')}</td></tr>
              <tr><td>${m('\\Gamma ; a :^{\\natm} A \\vdash_{\\mathsf{cell}}^m c : F[a] \\to_B G[a]')}</td><td>Polarized ${m('m')}-natural 1-cell (${m('m \\in \\{\\cart,\\lax,\\oplax\\}')})</td></tr>
              <tr><td style="white-space:nowrap;">${m('\\Gamma ; a{:}^{\\natm} K ; u{:}^{\\fun} E[a] \\vdash_{\\mathsf{disp}} b : D[a]')}</td><td>Displayed fibre-functor body over ${m('\\CatCart(u)')}</td></tr>
            </tbody>
          </table>
          <div class="subhead">Inductive ${m('\\WType')}-Trees, Univalence, &amp; ${m('\\Nat')}-Indexed Truncation</div>
          <p>${m('\\Grpd(u)')} has ${m('\\Pi, \\Sigma')} (${m('\\beta,\\eta')}), ${m('\\Unit')} (${m('\\eta')}), ${m('\\Empty, \\mathsf{Bool}, \\Nat, +, \\mathsf{List}')}, polynomial well-founded trees ${m('\\WType_{a:A} B(a)')} (including ∞-groupoid branching ${m('B(a)')}), and involutive spines ${m('x =_A y')} (${m('p^{-1} \\bullet p \\equiv \\refl_x')}, no UIP):</p>
          <div class="eq-box navy" style="font-size:17.4pt;">
            ${m('J(A,x,P,d,x,\\refl_x) \\equiv d, \\qquad \\coe(\\ua(f,g,\\eta,\\varepsilon), a) \\equiv f(a), \\qquad \\coe(\\sym(\\ua\\,e), b) \\equiv g(b)')}<br/>
            ${m('\\welim(P,\\mathsf{step},\\supm(a,f)) \\;\\equiv\\; \\mathsf{step}(a,\\,f,\\,\\lambda b.\\,\\welim(P,\\mathsf{step},f(b)))')}
          </div>
          <ul class="tight-list">
            <li><strong>Uniform Truncation (${m('\\Trunc(d, X) = \\|X\\|_{d-1}, \\; d \\in \\Nat')}):</strong> ${m('\\IsTrunc_{d-1}(P)')}-gated ${m('\\truncInd')} (${m('d{=}0')}: ${m('\\|X\\|_{-1}')} prop-truncation blocking Kraus's Paradox; ${m('d{=}1')}: ${m('\\|X\\|_0')} set quotients; ${m('d{=}3')}: ${m('K(\\Int,2)')}), with judgmental ${m('\\truncInd(\\dots, \\lvert x\\rvert) \\equiv i(x)')}.</li>
            <li><strong>Higher Groupoids (${m('\\SOne, \\Pushout(f,g), \\mathsf{ua\\_id\\_loop}')}):</strong> Point constructors compute judgmentally (${m('\\mathsf{ind}(\\mathsf{base}) \\equiv b')}) with propositional path-β (${m('\\apd(\\mathsf{ind}, \\mathsf{loop}) = \\ell')}).</li>
          </ul>
        </div>
      </section>

    </div>

    <!-- ==================== COLUMN 2 ==================== -->
    <div class="poster-col">

      <!-- CARD 4 -->
      <section class="card theme-teal" style="flex: 1.15;">
        <div class="card-header">
          <span class="card-num">4</span>
          <h2 class="card-title">Obj / Hom Unfolding &amp; Functorial Calculus ${m('\\Gamma \\vdash_{\\fun} e : C')}</h2>
        </div>
        <div class="card-body">
          <table class="spec-table">
            <thead>
              <tr><th>ω-Category ${m('C')}</th><th>${m('\\Obj(C)')}</th><th>Directed Hom ω-Category ${m('\\Hom_C(x, y)')}</th></tr>
            </thead>
            <tbody>
              <tr><td>${m('\\OneCat')} &nbsp;/&nbsp; ${m('A \\times B')}</td><td style="white-space:nowrap;">${m('\\Unit')} / ${m('\\Obj A{\\times}\\Obj B')}</td><td>${m('\\OneCat')} &nbsp;/&nbsp; ${m('\\Hom_A(x_1,y_1) \\times \\Hom_B(x_2,y_2)')}</td></tr>
              <tr><td>${m('A \\star B')} (join)</td><td>${m('\\Obj A + \\Obj B')}</td><td>${m('\\Hom_A')}, ${m('\\Hom_B')}, ${m('\\Hom(\\mathsf{inl}\\,a, \\mathsf{inr}\\,b) \\equiv \\OneCat')}, rev ${m('\\equiv \\Path(\\Empty)')}</td></tr>
              <tr><td>${m('\\Dual(\\sigma, C)')}</td><td>${m('\\Obj(C)')}</td><td>${m('\\Dual(s_H(\\sigma), \\; \\sigma(1){=}1 \\;?\\; \\Hom_C(y,x) : \\Hom_C(x,y))')}</td></tr>
              <tr><td>${m('\\Path(X)')}</td><td>${m('X')}</td><td>${m('\\Path(x =_X y)')} &nbsp;(with ${m('\\Dual(\\sigma, \\Path X) \\equiv \\Path X')})</td></tr>
              <tr><td>${m('\\Functor_m(A, B)')}</td><td style="white-space:nowrap;">Strict ω-functors</td><td>${m('\\Transf^1_m(A, B; F, G)')}</td></tr>
              <tr><td>${m('\\Transf^k_m(\\dots; \\mu, \\nu)')}</td><td style="white-space:nowrap;">${m('k')}-transfors (${m('k{\\ge}1')})</td><td><strong>${m('\\Transf^{k+1}_m(\\dots; \\mu, \\nu)')}</strong> &nbsp;(untruncated ∀ ${m('k \\ge 1')})</td></tr>
              <tr><td>${m('\\Pi_K E')}</td><td>Lax sections</td><td>${m('\\Transf^2_{\\lax}(K, \\CatCart(u); \\Const_K(\\OneCat), E; s_1, s_2)')}</td></tr>
            </tbody>
          </table>
          <div class="subhead">Key Gentzen Rules for Well-Moded Functorial Expressions</div>
          <div class="rules-grid-2x2">
            ${ruleBox(['(x :^{(\\fun,\\sigma)} A) \\in \\Gamma', '\\Gamma^\\circ \\vdash \\Dual(\\sigma, A) \\equiv C'], '\\Gamma \\vdash_{\\fun} x : C', 'FUN-VAR')}
            ${ruleBox(['\\Gamma^\\circ \\vdash C \\; \\mathsf{cat}_{\\mathsf{strict}}', '\\Gamma \\vdash_{\\fun} F : \\Functor_{\\cart}(D,C) \\;\\; \\Gamma \\vdash_{\\fun} e : D'], '\\Gamma \\vdash_{\\fun} F[e] : C', 'FUN-DIAG')}
            ${ruleBox(['\\Gamma^\\circ \\vdash C \\; \\mathsf{cat}_{\\mathsf{strict}} @ v \\le u', '\\mathsf{lock}_T(\\Gamma) \\vdash_{\\fun} s : C \\quad \\Gamma \\vdash_{\\fun} t : C'], '\\Gamma \\vdash_{\\fun} \\ulcorner \\Hom_C(s, t) \\urcorner : \\CatCart(u)', 'FUN-HOM')}
            ${ruleBox(['\\sigma \\in \\DGrp', '\\mathsf{lock}_{s_F(\\sigma)}(\\Gamma) \\vdash_{\\fun} \\ulcorner E \\urcorner : \\CatCart(u)'], '\\Gamma \\vdash_{\\fun} \\ulcorner \\Dual(\\sigma, E) \\urcorner : \\CatCart(u)', 'FUN-DUAL')}
          </div>
          <p><strong>Contravariant Guard:</strong> <code class="inline-code">FUN-HOM</code> statically rejects diagonal ${m('\\lambda^f(x:C).\\,\\Hom_C(x,x)')} because in ${m('\\mathsf{lock}_T(\\Gamma; x:^{\\fun} C)')}, ${m('s=x')} has type ${m('C^{\\mathsf{op}} \\not\\equiv C')}!</p>
        </div>
      </section>

      <!-- CARD 5 -->
      <section class="card theme-teal" style="flex: 0.96;">
        <div class="card-header">
          <span class="card-num">5</span>
          <h2 class="card-title">Functor Abstraction ${m('\\lambda^f')} &amp; Derivation-Indexed Lifting ${m('\\mathsf{lift}_x(e)')}</h2>
        </div>
        <div class="card-body">
          <div class="rules-grid">
            ${ruleBox(['\\Gamma^\\circ \\vdash A \\; \\mathsf{cat}_{s_A} @ u \\qquad \\Gamma^\\circ \\vdash C \\; \\mathsf{cat}_{s_C} @ v', '\\Gamma ; x :^{(\\fun,\\id)} A \\vdash_{\\fun} e : C'], '\\Gamma \\vdash (\\lambda^f (x : A).\\, e) \\Rightarrow \\Obj(\\Functor_{\\cart}(A, C))', 'FUN-INTRO')}
            ${ruleBox('\\Gamma \\vdash F \\Leftarrow \\Obj(\\Functor_{\\cart}(A,C))', '\\Gamma \\vdash (\\lambda^f (x:A).\\, F[x]) \\equiv F', 'FUN-ETA')}
          </div>
          <div class="eq-box">
            <strong>Judgmental ${m('\\beta')} Laws:</strong> &nbsp; ${m('(\\lambda^f x.\\,e)[a] \\equiv e[a/x]')}, &nbsp;&nbsp; ${m('\\mathsf{fapp}_1(\\lambda^f x.\\,e, x_0, x_1) \\equiv \\mathsf{lift}_x(e)_{x_0,x_1} : \\Hom_A(x_0,x_1) \\to \\Hom_C(e[x_0], e[x_1])')}
          </div>
          <table class="spec-table">
            <thead>
              <tr><th>Well-Moded Body ${m('e')}</th><th>Synthesized Hom ω-Functor ${m('\\mathsf{lift}_x(e)_{x_0, x_1}')} (Recursively to ω)</th></tr>
            </thead>
            <tbody>
              <tr><td>${m('c')} (${m('x \\notin \\mathsf{FV}(c)')}) &nbsp;/&nbsp; ${m('x')} (lock ${m('\\sigma')})</td><td>${m('\\Const(\\id_C(c))')} &nbsp;/&nbsp; ${m('\\mathsf{dual\\_fun}(s_H(\\sigma), \\id_{\\Hom_A})')}</td></tr>
              <tr><td>${m('(e_1, e_2)')} &nbsp;/&nbsp; ${m('F[e]')} (${m('F')} fixed)</td><td>${m('\\langle \\mathsf{lift}_x(e_1), \\mathsf{lift}_x(e_2) \\rangle')} &nbsp;/&nbsp; ${m('\\mathsf{fapp}_1(F, e_0, e_1) \\circ \\mathsf{lift}_x(e)')}</td></tr>
              <tr><td>${m('F[d]')} (${m('d')} fixed) &nbsp;/&nbsp; ${m('F[e]')} (diag, ${m('C')} strict)</td><td>${m('\\mathsf{ev}_d \\circ \\mathsf{lift}_x(F)')} &nbsp;/&nbsp; ${m('\\mathsf{eval}_{\\cart}(D,C) \\circ \\langle \\mathsf{lift}_x(F), \\mathsf{lift}_x(e) \\rangle')} (${m('(\\varepsilon,h)\\mapsto \\varepsilon_{e_1}\\circ F_0[h]')})</td></tr>
              <tr><td>${m('g \\circ_C f')} (unilateral / bilateral strict)</td><td>${m('\\mathsf{post}(g)\\circ \\mathsf{lift}_x(f)')} (or ${m('\\mathsf{pre}(f)\\circ \\mathsf{lift}_x(g)')}) &nbsp;/&nbsp; ${m('\\mathsf{comp\\_prod}(C) \\circ \\langle \\mathsf{lift}_x(f), \\mathsf{lift}_x(g)\\rangle')}</td></tr>
              <tr><td>${m('\\ulcorner \\Hom_C(s, t) \\urcorner')} into ${m('\\CatCart(u)')}</td><td>Maps ${m('p : x_0 \\to_A x_1')} to ${m('h \\mapsto \\mathsf{lift}_x(t)[p] \\circ_C h \\circ_C \\mathsf{lift}_x(s)[p]')}</td></tr>
            </tbody>
          </table>
        </div>
      </section>

      <!-- CARD 6 -->
      <section class="card theme-teal" style="flex: 1.24;">
        <div class="card-header">
          <span class="card-num">6</span>
          <h2 class="card-title">Coinductive ω-Transfors (${m('k \\ge 1')}) &amp; Q-Free Dependent ${m('\\Sigma^\\pm / \\Pi')}</h2>
        </div>
        <div class="card-body">
          <ul class="tight-list">
            <li><strong>1-Transfors (${m('\\varepsilon : F \\Rightarrow_m G')}):</strong> Point ${m('\\varepsilon_x : F[x] \\to_B G[x]')}, Došen off-diagonal ${m('\\varepsilon[f] := \\varepsilon_y \\circ F[f]')} (${m('\\cart/\\lax')}), and coinductive laxity ${m('\\varepsilon_{\\lax}(f) : G[f] \\circ \\varepsilon_x \\Rightarrow_B \\varepsilon_y \\circ F[f]')} obeying ${m('\\varepsilon_{\\lax}(g \\circ f) \\equiv (\\varepsilon_{\\lax}(g) \\triangleleft F[f]) \\circ_2 (G[g] \\triangleright \\varepsilon_{\\lax}(f))')}.</li>
            <li><strong>Higher ${m('k')}-Transfors (${m('k \\ge 2')}, ${m('\\theta : \\mu \\Rrightarrow_m \\nu')}):</strong> Point ${m('k')}-cell ${m('\\theta_x \\in \\Hom^k_B')} plus (for ${m('m \\in \\{\\lax,\\oplax\\}')}) a coinductive ${m('(k+1)')}-cylinder filler ${m('\\theta_{\\lax}(x,y) \\in \\Transf^k_{\\lax}(\\Hom_A(x,y), \\Hom_B(F[x],G[y]))')}:</li>
          </ul>
          ${cylinderDiagramSvg}
          <div class="eq-box amber">
            <strong>Constant-Section Theorem (All ω-Dimensions):</strong> For ${m('C : \\StrictCat(u)')}, ${m('\\Pi_K(\\Const_K(C)) \\cong \\Functor_{\\lax}(K, C)')} holds at every cell dimension ${m('k = 0, 1, 2, \\dots, \\omega')} with ${m('\\mathsf{const\\_sec\\_to\\_fun}(\\mathsf{fun\\_to\\_const\\_sec}(F)) \\equiv F')} by ${m('\\refl')}.
          </div>
          <div class="subhead">Q-Free 2-Periodic Grothendieck Totals ${m('\\Sigma^+(K, E)')} &amp; ${m('\\Sigma^-(B, H)')}</div>
          <div class="eq-box" style="font-size:17.2pt;">
            ${m('\\Hom_{\\Sigma^+(K,E)}((x,u),(y,v)) \\equiv \\Sigma^-\\!(\\Hom_K(x,y),\\, \\Homd^+_E(u,v)), \\quad \\Homd^+_E(u,v)[f] := \\Hom_{E[y]}(E[f](u), v)')}<br/>
            ${m('\\Hom_{\\Sigma^-(B,H)}((x,u),(y,v)) \\equiv \\Dual(T,\\, \\Sigma^+(\\Dual(C_2, \\Hom_B(y,x)),\\, \\Homd^-_H(u,v))), \\;\\; \\Homd^-_H(u,v)[g] := \\Hom_{H[y]}(u, H[g](v))')}
          </div>
        </div>
      </section>

    </div>

    <!-- ==================== COLUMN 3 ==================== -->
    <div class="poster-col">

      <!-- CARD 7 -->
      <section class="card theme-rust" style="flex: 1.11;">
        <div class="card-header">
          <span class="card-num">7</span>
          <h2 class="card-title">Directed &amp; Topos Higher Inductive Types</h2>
        </div>
        <div class="card-body">
          <div class="rules-grid">
            ${ruleBox(['E, D : \\Catd_u(\\WalkingEnd) \\qquad F_0 : E[\\star] \\to_{\\cart} D[\\star]', '\\alpha : D[\\mathsf{loop}] \\circ F_0 \\Rightarrow_{\\lax} F_0 \\circ E[\\mathsf{loop}]'], '\\mathsf{walking\\_ind\\_funcd}(u, E, D, F_0, \\alpha) \\;:\\; \\Functord_{\\WalkingEnd}(E, D)', 'WE-IND')}
            ${ruleBox('C : \\StrictCat(u) \\quad X : \\Grpd(v) \\quad F : C \\to \\Path(X)', '\\mathsf{groupoidify\\_rec}(F) \\;:\\; \\Groupoidify(C) \\to X', 'GRP-REC')}
          </div>
          <ul class="tight-list">
            <li><strong><code class="inline-code">WalkingEnd</code> (${m('\\star, \\; \\mathsf{loop} : \\star \\to \\star')}):</strong> <code class="inline-code">WE-IND</code> computes ${m('\\mathcal{I}_\\star \\equiv F_0')}, ${m('\\mathcal{I}_{\\lax}(\\mathsf{loop}) \\equiv \\alpha')}, and unfolds composite spines ${m('\\mathsf{loop}^n')} judgmentally via iterated Leibniz pasting.</li>
            <li><strong><code class="inline-code">WalkingArrow</code> (${m('0 \\xrightarrow{\\mathsf{seg}} 1')}) &amp; Join ${m('A \\star B')}:</strong> ${m('\\Hom(1,0) \\equiv \\Path(\\Empty)')}; ${m('J := \\mathsf{join\\_elim}(F_L, F_R, \\gamma) : A \\star B \\to C')} satisfies judgmental 3-component ${m('\\beta')} and ${m('\\eta')}:</li>
          </ul>
          <div class="eq-box rust">
            ${m('J[\\mathsf{inl}\\,a] \\equiv F_L[a], \\quad J[\\mathsf{inr}\\,b] \\equiv F_R[b], \\quad J[\\mathsf{seg}_{a,b}] \\equiv \\gamma(a,b), \\quad \\mathsf{join\\_elim}(H\\circ\\mathsf{inl},\\, H\\circ\\mathsf{inr},\\, \\mathsf{observe}\\,H) \\equiv H')}
          </div>
          <ul class="tight-list">
            <li><strong><code class="inline-code">Groupoidify(C)</code> (${m('\\Groupoidify \\dashv \\Path')}):</strong> Universal ${m('\\eta_C : C \\to \\Path(\\Groupoidify(C))')} is <strong>judgmentally spine-homomorphic</strong> (${m('\\eta_C[g \\circ f] \\equiv \\eta_C[g] \\bullet \\eta_C[f]')}, ${m('\\eta_C[\\id_x] \\equiv \\refl')}), with judgmental ${m('\\mathsf{rec}(F, \\mathsf{pt}\\,x) \\equiv F[x]')} and propositional ${m('\\ap_{\\mathsf{rec}(F)}(\\eta_C[f]) = F[f]')}.</li>
            <li><strong><code class="inline-code">Sheafify(K, cov, P)</code> (${m('a_J \\dashv \\iota : \\mathsf{Sh}(K,J) \\hookrightarrow \\mathsf{Psh}(K)')}):</strong> Yoneda-reindexed amalgamation ${m('\\mathsf{glue}(U, V, \\alpha : V \\to_K U, S, h_{\\mathsf{cov}}, \\mathsf{match})')} closes under site restriction judgmentally (${m('(a_J P)[\\beta](\\mathsf{glue}(\\alpha,\\dots)) \\equiv \\mathsf{glue}(\\alpha\\circ\\beta,\\dots)')}).</li>
          </ul>
        </div>
      </section>

      <!-- CARD 8 -->
      <section class="card theme-rust" style="flex: 0.99;">
        <div class="card-header">
          <span class="card-num">8</span>
          <h2 class="card-title">Judgmental Equality (${m('\\equiv')}) via Glued NbE &amp; Došen Spines</h2>
        </div>
        <div class="card-body">
          <ol class="tight-list">
            <li><strong>Functorial Neutral Variables (${m('\\mathbf{x} :^{\\fun} A')} vs. ${m('x_0 :^{\\objm} \\Obj(A)')}):</strong> ${m('F \\equiv G : \\Functor(A,B)')} tests ${m('F[\\mathbf{x}] \\equiv G[\\mathbf{x}]')} and ${m('\\mathsf{fapp}_1(F,x_0,x_1) \\equiv \\mathsf{fapp}_1(G,x_0,x_1)')}. Crucially, ${m('\\mathbf{x} :^{\\fun} A')} triggers ${m('\\Unit')}-${m('\\eta')} <strong>iff ${m('A \\equiv \\OneCat')}</strong>—preserving ${m('\\id_{\\WalkingEnd} \\not\\equiv \\Const(\\star)')} even though ${m('\\Obj(\\WalkingEnd) \\equiv \\Unit')}.</li>
            <li><strong>Substitution-Stable Došen Cell Spines ${m('[f_n, \\dots, f_1]')}:</strong> Drops identities type-directedly, fuses ${m('F[g]\\circ F[f] \\mapsto F[g\\circ f]')} (${m('A \\not\\equiv \\OneCat')}), unfolds neutral ${m('\\varepsilon[p] \\mapsto \\varepsilon_y \\circ F[p]')} one-sidedly (+ propositional ${m('\\mathsf{strict\\_nat}(\\varepsilon,p) \\equiv \\refl')} on concrete strict transformations, avoiding critical-pair collapse at ${m('A = \\OneCat')}), and normalizes sesquicategory whiskering:</li>
          </ol>
          <div class="eq-box rust" style="text-align:center;">
            ${m('(g_2 \\circ g_1) \\triangleright \\alpha \\;\\mapsto\\; g_2 \\triangleright (g_1 \\triangleright \\alpha), \\qquad \\alpha \\triangleleft (f_2 \\circ f_1) \\;\\mapsto\\; (\\alpha \\triangleleft f_2) \\triangleleft f_1')}<br/>
            ${m('(g \\triangleright \\alpha) \\triangleleft f \\;\\mapsto\\; g \\triangleright (\\alpha \\triangleleft f) \\qquad \\text{(associative lax pasting by } \\refl \\text{)}')}
          </div>
          <ol class="tight-list" start="3">
            <li><strong>Finite Coinductive Conversion:</strong> ${m('\\theta_1 \\equiv \\theta_2')} in ${m('\\Transf^k_m')} checks ${m('(\\theta_1)_{x_0} \\equiv (\\theta_2)_{x_0}')} in ${m('\\Hom^k_B')} and tests ${m('\\theta_{\\lax}(x_0,x_1)[\\mathbf{p}]')} at a <em>single</em> generic functorial arrow ${m('\\mathbf{p} :^{\\fun} \\Hom_A(x_0,x_1)')} per outer ${m('\\Functor_{\\lax}')} codomain layer.</li>
            <li><strong>Height-Directed Glued NbE:</strong> Global <code class="inline-code">def</code>s carry topological height ${m('h(d) := 1 + \\max_{c \\in \\mathsf{deps}(d)} h(c)')} for speculative argument congruence (unfolding the taller head first on mismatch); <code class="inline-code">theorem</code>s are sealed opaque.</li>
            <li><strong>Substitution in v2.8.</strong> A naturality path can remain a nontrivial loop when its endpoints coincide. Conversion compares the supplied witness. Slice lifts preserve the base and fibre components.</li>
          </ol>
        </div>
      </section>

      <!-- CARD 9 -->
      <section class="card theme-rust" style="flex: 1.25;">
        <div class="card-header">
          <span class="card-num">9</span>
          <h2 class="card-title">Worked Micro-Derivations &amp; Metatheoretic Boundary</h2>
        </div>
        <div class="card-body">
          <div class="deriv-split">
            <div class="deriv-card">
              <div class="deriv-card-title">A. ${m('\\Hom_{\\WalkingEnd}(\\star, \\star) \\simeq \\Nat')} &amp; ${m('\\neg\\IsIso(\\mathsf{loop})')}</div>
              <div>1. Instantiate <code class="inline-code">WE-IND</code> into ${m('\\Const(\\GrpdCat(0))')} at ${m('(\\Nat, \\mathsf{succ})')} to obtain ${m('\\mathsf{act} : \\WalkingEnd \\to \\GrpdCat(0)')} with ${m('\\mathsf{act}[\\star] \\equiv \\Nat')} and ${m('\\mathsf{act}[\\mathsf{loop}] \\equiv \\mathsf{succ}')}.</div>
              <div>2. Set ${m('\\mathsf{encode}(w) := \\mathsf{act}[w](0)')}. By spine homomorphism:<br/>${m('\\mathsf{encode}(\\mathsf{loop}^3) \\equiv \\mathsf{succ}^3(0) \\equiv 3')} <strong>by ${m('\\refl_3')}</strong>!</div>
              <div>3. <code class="inline-code">WE-IND</code> proves ${m('\\mathsf{decode}(\\mathsf{encode}(w)) = w')}. If ${m('\\mathsf{loop}\\circ g = \\id_\\star')}, applying ${m('\\ap_{\\mathsf{encode}}')} yields ${m('\\mathsf{succ}(\\mathsf{encode}\\,g) = 0 \\to \\Empty')}.</div>
            </div>
            <div class="deriv-card">
              <div class="deriv-card-title">B. ${m('\\Groupoidify(\\WalkingEnd) \\simeq \\SOne')}</div>
              <div>1. <code class="inline-code">WE-IND</code> builds ${m('L : \\WalkingEnd \\to \\Path(\\SOne)')} (${m('\\star \\mapsto \\mathsf{base}')}, ${m('\\mathsf{loop} \\mapsto \\mathsf{loop}_{\\SOne}')}), inducing ${m('\\Phi := \\mathsf{groupoidify\\_rec}(L) : \\Groupoidify(\\WalkingEnd) \\to \\SOne')} with ${m('\\Phi(\\mathsf{pt}\\,\\star) \\equiv \\mathsf{base}')}.</div>
              <div>2. ${m('\\Psi := \\mathsf{circle\\_ind}(\\mathsf{pt}\\,\\star, \\eta[\\mathsf{loop}])')} satisfies ${m('\\Psi(\\mathsf{base}) \\equiv \\mathsf{pt}\\,\\star')} by ${m('\\refl')}.</div>
              <div>3. Loop β-witnesses + <code class="inline-code">groupoidify_homotopy</code> + ${m('\\ua')} yield ${m('\\Groupoidify(\\WalkingEnd) =_{\\Grpd(0)} \\SOne')}.</div>
            </div>
          </div>
          <table class="spec-table">
            <thead>
              <tr><th>Metatheoretic / Verification Property</th><th>Status</th></tr>
            </thead>
            <tbody>
              <tr><td>Explicit Core checking &amp; <code class="inline-code">0</code>-axiom library (${POSTER_SPEC_PINS.verifiedDeclarationsFormatted} declarations across 4 volumes including Yoneda, Fibrations, Topoi, HA Heart, GRR, Hasse/Deligne Weil, Eff)</td><td><span class="status-pill-ok">Checked (0 Axioms)</span></td></tr>
              <tr><td>LCF certificate solvers (<code class="inline-code">BigInt</code> Smith Normal Form, Gröbner bases, spectral sequences, trace/PCA reifiers) elaborated into Core terms</td><td><span class="status-pill-ok">Checked (LCF Core)</span></td></tr>
              <tr><td>Consistency models (${m('(\\Nat,+,0)')} for <code class="inline-code">WalkingEnd</code>; ${m('\\neg\\IsSet(\\SOne)')}; ${m('\\neg\\IsIso(\\mathsf{loop})')}; Kraus &amp; ${m('\\WType')} guards) &amp; <code class="inline-code">${POSTER_SPEC_PINS.ncRange}</code></td><td><span class="status-pill-ok">${POSTER_SPEC_PINS.activeTestFiles} active test files</span></td></tr>
              <tr><td>General user-declared higher-dimensional directed HIT schema (positivity &amp; coherence checker)</td><td><span class="status-pill-open">Open Research</span></td></tr>
              <tr><td>Global strong normalization, canonicity, decidability of ${m('\\equiv')}, &amp; complete weak ${m('(\\infty,\\omega)')}-category semantics</td><td><span class="status-pill-open">Open Metatheory</span></td></tr>
            </tbody>
          </table>
        </div>
      </section>

    </div>

  </main>

  <!-- ==================== ROW 4: FOOTER BAR ==================== -->
  <footer class="footer-bar">
    <span><strong>Functorial Type Theory in endash</strong> &nbsp;·&nbsp; Spec: <code style="color:#fde68a;">github.com/hotdocx/endash/blob/main/FORMAL_TYPE_THEORY.md</code> &nbsp;·&nbsp; Slideshow: <code style="color:#fde68a;">hotdocx.github.io/slideshows/endash-ftt-poster-2026/</code></span>
    <span>Four-Volume Monographs &amp; Browser Prover: <code style="color:#fde68a;">hotdocx.github.io/endash</code> &nbsp;·&nbsp; License: ISC / CC-BY-SA-3.0</span>
  </footer>

</div>
</body>
</html>
`;
  return { html, mathRenderCount };
}

export async function renderPosterA0({
  outDir: explicitOutDir,
  specDocPath,
  readmeDocPath,
} = {}) {
  verifyPosterSpecPins({ rootDir: endashRoot, specDocPath, readmeDocPath });

  const defaultOutDir = fs.existsSync(path.join(endashRoot, 'dist'))
    ? path.join(endashRoot, 'dist', 'books', 'poster')
    : path.join(endashRoot, 'books', 'poster');
  const outDir = path.resolve(explicitOutDir ?? defaultOutDir);
  fs.mkdirSync(outDir, { recursive: true });

  const { mod: katex, resolvedPath: katexEntry } = resolveToolModule('katex');
  const { mod: playwrightMod } = resolveToolModule('playwright');
  const { mod: pdfLib } = resolveToolModule('pdf-lib');

  const stageDir = fs.mkdtempSync(path.join(os.tmpdir(), 'endash-poster-a0-stage-'));
  try {
    const katexDistDir = path.dirname(katexEntry);
    const katexFontsSrc = path.join(katexDistDir, 'fonts');
    const stageFontsDir = path.join(stageDir, 'fonts');
    fs.mkdirSync(stageFontsDir, { recursive: true });
    for (const f of fs.readdirSync(katexFontsSrc)) {
      if (f.endsWith('.woff2')) {
        fs.copyFileSync(path.join(katexFontsSrc, f), path.join(stageFontsDir, f));
      }
    }

    const rawKatexCss = fs.readFileSync(path.join(katexDistDir, 'katex.min.css'), 'utf8');
    const localKatexCss = rawKatexCss.replace(
      /url\(fonts\/([^)]+\.woff2)\)\s*format\(["']woff2["']\)(?:\s*,\s*url\(fonts\/[^)]+\)\s*format\([^)]+\))*/g,
      'url(./fonts/$1) format("woff2")',
    );

    const { html, mathRenderCount } = buildPosterHtml(katex, localKatexCss);
    const stageHtmlPath = path.join(stageDir, 'poster.html');
    const rawPdfPath = path.join(stageDir, 'poster.raw.pdf');
    const normPdfPath = path.join(stageDir, 'poster.norm.pdf');
    fs.writeFileSync(stageHtmlPath, html, 'utf8');

    const MIME_TYPES = {
      '.html': 'text/html; charset=utf-8',
      '.woff2': 'font/woff2',
      '.css': 'text/css; charset=utf-8',
      '.svg': 'image/svg+xml',
    };

    const server = http.createServer((req, res) => {
      const reqUrl = new URL(req.url ?? '/', 'http://127.0.0.1');
      const rel = decodeURIComponent(reqUrl.pathname).replace(/^\/+/, '') || 'poster.html';
      const filePath = path.resolve(stageDir, rel);
      if (!filePath.startsWith(stageDir) || !fs.existsSync(filePath) || !fs.statSync(filePath).isFile()) {
        res.writeHead(404);
        res.end('Not found');
        return;
      }
      const ext = path.extname(filePath);
      res.writeHead(200, { 'Content-Type': MIME_TYPES[ext] ?? 'application/octet-stream' });
      res.end(fs.readFileSync(filePath));
    });

    await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
    const port = server.address().port;
    const baseUrl = `http://127.0.0.1:${port}`;

    let browser = null;
    try {
      try {
        browser = await playwrightMod.chromium.launch({ headless: true });
      } catch {
        browser = await playwrightMod.chromium.launch({
          headless: true,
          executablePath: '/usr/bin/google-chrome',
        });
      }

      const context = await browser.newContext({
        viewport: { width: 3179, height: 4494 }, // 841mm x 1189mm at 96 CSS px/in
        deviceScaleFactor: 1,
        locale: 'en-US',
        timezoneId: 'UTC',
      });
      const page = await context.newPage();

      const errors = [];
      page.on('pageerror', (e) => errors.push(`pageerror: ${e.message}`));
      page.on('console', (msg) => {
        if (msg.type() === 'error') errors.push(`console.error: ${msg.text()}`);
      });
      page.on('requestfailed', (req) => errors.push(`requestfailed: ${req.url()}`));
      page.on('request', (req) => {
        const u = new URL(req.url());
        if (['data:', 'blob:', 'about:'].includes(u.protocol)) return;
        if (u.origin !== baseUrl) errors.push(`external request forbidden: ${req.url()}`);
      });

      await page.goto(`${baseUrl}/poster.html`, { waitUntil: 'networkidle' });
      await page.evaluate(() => (document.fonts ? document.fonts.ready : Promise.resolve()));

      const domAudit = await page.evaluate(() => {
        const katexErrors = document.querySelectorAll('.katex-error').length;
        const hasReplacementChar = document.body.innerText.includes('\uFFFD');
        const checks = [];
        const selectors = [
          '.poster-canvas',
          '.hero-banner',
          '.bridge-strip',
          '.columns-grid',
          '.poster-col',
          '.card',
          '.card-body',
          '.gentzen-rule',
          '.deriv-card',
          '.footer-bar',
        ];
        for (const sel of selectors) {
          document.querySelectorAll(sel).forEach((el, idx) => {
            const rect = el.getBoundingClientRect();
            const overH = el.scrollHeight - el.clientHeight;
            const overW = el.scrollWidth - el.clientWidth;
            const titleEl = el.querySelector('.card-title');
            let naturalFillPct = null;
            if (sel === '.card') {
              const body = el.querySelector('.card-body');
              if (body) {
                const origJustify = body.style.justifyContent;
                const origFlex = body.style.flex;
                body.style.justifyContent = 'flex-start';
                body.style.flex = '0 0 auto';
                const naturalH = body.getBoundingClientRect().height;
                body.style.justifyContent = origJustify;
                body.style.flex = origFlex;
                const availH = body.getBoundingClientRect().height;
                naturalFillPct = Math.round((naturalH / availH) * 100);
              }
            }
            checks.push({
              label: titleEl
                ? `${sel}[${titleEl.textContent.replace(/\s+/g, ' ').trim()}]`
                : `${sel}#${idx}`,
              clientW: Math.round(rect.width),
              clientH: Math.round(rect.height),
              scrollW: el.scrollWidth,
              scrollH: el.scrollHeight,
              overW,
              overH,
              naturalFillPct,
            });
          });
        }
        return { katexErrors, hasReplacementChar, checks };
      });

      assert.equal(errors.length, 0, `Browser errors:\n${errors.join('\n')}`);
      assert.equal(domAudit.katexErrors, 0, `Found ${domAudit.katexErrors} .katex-error elements`);
      assert.equal(domAudit.hasReplacementChar, false, 'Found U+FFFD replacement glyph');

      const overflows = domAudit.checks.filter((c) => c.overH > 2 || c.overW > 2);
      console.log(`[poster audit] Rendered ${mathRenderCount} KaTeX math expressions.`);
      for (const c of domAudit.checks.filter(
        (x) => x.label.startsWith('.card[') || x.label.startsWith('.poster-canvas'),
      )) {
        const fillInfo = c.naturalFillPct !== null ? `, naturalFill=${c.naturalFillPct}%` : '';
        console.log(
          `  ${c.label}: box=${c.clientW}x${c.clientH}px, content=${c.scrollW}x${c.scrollH}px (overW=${c.overW}, overH=${c.overH}${fillInfo})`,
        );
      }
      if (overflows.length > 0) {
        throw new Error(`POSTER OVERFLOW DETECTED:\n${JSON.stringify(overflows, null, 2)}`);
      }

      await page.pdf({
        path: rawPdfPath,
        width: '841mm',
        height: '1189mm',
        margin: { top: '0mm', right: '0mm', bottom: '0mm', left: '0mm' },
        printBackground: true,
        preferCSSPageSize: true,
      });

      await page.close();
    } finally {
      if (browser) await browser.close().catch(() => {});
      await new Promise((resolve) => server.close(resolve));
    }

    const finalPdfPath = path.join(outDir, 'endash-formal-type-theory-poster-a0.pdf');
    const finalPngStem = path.join(outDir, 'poster-functorial-type-theory');
    const finalPngPath = `${finalPngStem}.png`;
    const legacyPreviewPath = path.join(outDir, 'poster-preview-full.png');
    fs.rmSync(legacyPreviewPath, { force: true });

    const rawBytes = fs.readFileSync(rawPdfPath);
    const pdfDoc = await pdfLib.PDFDocument.load(rawBytes);
    pdfDoc.setTitle('Functorial Type Theory: A Proof Assistant for ω-Categories (Formal Type Theory Poster)');
    pdfDoc.setSubject(
      `Single-page ISO A0 conference poster of the Formal Type Theory of endash (v${POSTER_SPEC_PINS.endashVersion} / Spec v${POSTER_SPEC_PINS.specVersion})`,
    );
    pdfDoc.setKeywords([
      'Functorial Type Theory',
      'omega-categories',
      'Gray categories',
      'coinductive transfors',
      'W-types',
      'HoTT truncation',
      'univalent foundations',
      'Normalization by Evaluation',
      'endash',
    ]);
    pdfDoc.setCreator('endash A0 Poster Pipeline (KaTeX + Chromium + pdf-lib + qpdf)');
    pdfDoc.setProducer('pdf-lib + qpdf deterministic');
    const fixedDate = new Date('2026-12-06T00:00:00.000Z');
    pdfDoc.setCreationDate(fixedDate);
    pdfDoc.setModificationDate(fixedDate);

    fs.writeFileSync(normPdfPath, await pdfDoc.save({ useObjectStreams: false }));
    execFileSync('qpdf', [
      '--deterministic-id',
      '--object-streams=generate',
      '--recompress-flate',
      '--compression-level=9',
      normPdfPath,
      finalPdfPath,
    ]);

    // Verify PDF binary, exact A0 page dimensions, page count === 1, and 100% embedded fonts
    execFileSync('qpdf', ['--check', finalPdfPath], { stdio: 'pipe' });
    const pdfInfo = execFileSync('pdfinfo', [finalPdfPath], { encoding: 'utf8' });
    const pdfFonts = execFileSync('pdffonts', [finalPdfPath], { encoding: 'utf8' });

    const pagesMatch = /^Pages:\s+(\d+)/m.exec(pdfInfo);
    assert.equal(Number(pagesMatch?.[1]), 1, `Expected exactly 1 page, got:\n${pdfInfo}`);
    const sizeMatch = /^Page size:\s+([\d.]+)\s+x\s+([\d.]+)\s+pts/m.exec(pdfInfo);
    assert.ok(sizeMatch, `Could not parse Page size from pdfinfo:\n${pdfInfo}`);
    const wPts = Number(sizeMatch[1]);
    const hPts = Number(sizeMatch[2]);
    assert.ok(Math.abs(wPts - 2383.94) < 1.5, `Expected width ~2383.94 pts (841mm), got ${wPts}`);
    assert.ok(Math.abs(hPts - 3370.39) < 1.5, `Expected height ~3370.39 pts (1189mm), got ${hPts}`);

    const fontLines = pdfFonts.trim().split(/\r?\n/).slice(2);
    assert.ok(fontLines.length > 0, 'Expected embedded fonts in PDF');
    for (const line of fontLines) {
      assert.match(line, /\byes\s+(?:yes|no)\s+(?:yes|no)\b/, `Unembedded font detected: ${line}`);
    }

    // Generate single canonical 300 DPI PNG (`poster-functorial-type-theory.png`, < 10 MiB)
    execFileSync('pdftoppm', ['-png', '-r', '300', '-f', '1', '-l', '1', '-singlefile', finalPdfPath, finalPngStem]);
    const pngBytes = fs.readFileSync(finalPngPath);
    assert.ok(
      pngBytes.subarray(0, 8).equals(Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])),
      'Invalid PNG magic header',
    );
    const pngWidth = pngBytes.readUInt32BE(16);
    const pngHeight = pngBytes.readUInt32BE(20);
    assert.ok(pngWidth >= 9000 && pngHeight >= 13000, `Unexpected 300 DPI PNG dimensions: ${pngWidth}x${pngHeight}`);
    assert.ok(
      pngBytes.length > 500_000 && pngBytes.length < 10 * 1024 * 1024,
      `Expected PNG size in (0.5 MiB, 10 MiB), got ${(pngBytes.length / 1024 / 1024).toFixed(2)} MiB`,
    );

    const pdfBuf = fs.readFileSync(finalPdfPath);
    const pdfSha256 = crypto.createHash('sha256').update(pdfBuf).digest('hex');
    const pngSha256 = crypto.createHash('sha256').update(pngBytes).digest('hex');

    const manifest = {
      format: 'endash-poster-a0-v1',
      sourceSha256: measured.sourceSha256,
      version: POSTER_SPEC_PINS.endashVersion,
      specVersion: POSTER_SPEC_PINS.specVersion,
      pdfFilename: 'endash-formal-type-theory-poster-a0.pdf',
      pdfBytes: pdfBuf.length,
      pdfSha256,
      pageWidthPts: wPts,
      pageHeightPts: hPts,
      pngFilename: 'poster-functorial-type-theory.png',
      pngDpi: 300,
      pngWidth,
      pngHeight,
      pngBytes: pngBytes.length,
      pngSha256,
      embeddedFontSubsets: fontLines.length,
      mathExpressionsRendered: mathRenderCount,
    };
    fs.writeFileSync(
      path.join(outDir, 'poster-manifest.json'),
      `${JSON.stringify(manifest, null, 2)}\n`,
      'utf8',
    );

    console.log(
      `[poster ok] PDF=${(pdfBuf.length / 1024).toFixed(1)} KiB (sha256=${pdfSha256.slice(0, 16)}…) | PNG=${pngWidth}x${pngHeight}px ${(pngBytes.length / 1024 / 1024).toFixed(2)} MiB (sha256=${pngSha256.slice(0, 16)}…)`,
    );
    return manifest;
  } finally {
    fs.rmSync(stageDir, { recursive: true, force: true });
  }
}

if (path.resolve(process.argv[1] ?? '') === __filename) {
  const argv = process.argv.slice(2);
  let outDirArg;
  let specDocPath;
  let readmeDocPath;
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === '--spec-doc') {
      specDocPath = path.resolve(argv[++i]);
    } else if (argv[i] === '--readme-doc') {
      readmeDocPath = path.resolve(argv[++i]);
    } else if (!argv[i].startsWith('--') && !outDirArg) {
      outDirArg = argv[i];
    }
  }
  await renderPosterA0({ outDir: outDirArg, specDocPath, readmeDocPath });
}
