#!/usr/bin/env node
/**
 * Fail-Closed ISO A0 Poster & Single-PNG Artifact Verifier (`endash/scripts/check-poster-a0.mjs`).
 *
 * Verifies:
 *   1. Spec-pin synchronization against `FORMAL_TYPE_THEORY.md`, `README.md`, and `books/series.json`;
 *   2. Exact 1-page ISO A0 PDF geometry (`2383.94 × 3370.39 pts`), `qpdf --check`, 100% embedded fonts,
 *      and `pdftotext` presence of the build measurements, `W`, `Trunc`, with `0` U+FFFD;
 *   3. Single 300 DPI PNG (`poster-functorial-type-theory.png`, `9933 × 14042 px`, `< 10 MiB`),
 *      SHA-256 manifest match, and complete absence of legacy `poster-preview-full.png`.
 *
 * Usage:
 *   node endash/scripts/check-poster-a0.mjs [posterDir] [--spec-doc <path>] [--readme-doc <path>]
 */

import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { POSTER_SPEC_PINS, verifyPosterSpecPins } from './render-poster-a0.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const endashRoot = path.resolve(__dirname, '..');

export function checkPosterA0({
  posterDir: explicitDir,
  specDocPath,
  readmeDocPath,
} = {}) {
  verifyPosterSpecPins({ rootDir: endashRoot, specDocPath, readmeDocPath });

  const defaultDir = fs.existsSync(path.join(endashRoot, 'dist', 'books', 'poster', 'poster-manifest.json'))
    ? path.join(endashRoot, 'dist', 'books', 'poster')
    : path.join(endashRoot, 'books', 'poster');
  const posterDir = path.resolve(explicitDir ?? defaultDir);

  const manifestPath = path.join(posterDir, 'poster-manifest.json');
  const pdfPath = path.join(posterDir, 'endash-formal-type-theory-poster-a0.pdf');
  const pngPath = path.join(posterDir, 'poster-functorial-type-theory.png');
  const legacyPngPath = path.join(posterDir, 'poster-preview-full.png');

  assert.equal(fs.existsSync(manifestPath), true, `Missing poster-manifest.json at ${manifestPath}`);
  assert.equal(fs.existsSync(pdfPath), true, `Missing A0 poster PDF at ${pdfPath}`);
  assert.equal(fs.existsSync(pngPath), true, `Missing 300 DPI poster PNG at ${pngPath}`);
  assert.equal(
    fs.existsSync(legacyPngPath),
    false,
    `Forbidden duplicate/low-DPI poster-preview-full.png present in ${posterDir}`,
  );

  const manifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8'));
  assert.equal(manifest.format, 'endash-poster-a0-v1');
  assert.equal(manifest.version, POSTER_SPEC_PINS.endashVersion);
  assert.equal(manifest.specVersion, POSTER_SPEC_PINS.specVersion);

  const pdfBuf = fs.readFileSync(pdfPath);
  const pdfSha256 = crypto.createHash('sha256').update(pdfBuf).digest('hex');
  assert.equal(pdfSha256, manifest.pdfSha256, 'Poster PDF SHA-256 mismatch against poster-manifest.json');

  execFileSync('qpdf', ['--check', pdfPath], { stdio: 'pipe' });
  const pdfInfo = execFileSync('pdfinfo', [pdfPath], { encoding: 'utf8' });
  const pagesMatch = /^Pages:\s+(\d+)/m.exec(pdfInfo);
  assert.equal(Number(pagesMatch?.[1]), 1, `Expected 1-page poster PDF, got:\n${pdfInfo}`);
  const sizeMatch = /^Page size:\s+([\d.]+)\s+x\s+([\d.]+)\s+pts/m.exec(pdfInfo);
  assert.ok(sizeMatch, `Unable to parse PDF page size:\n${pdfInfo}`);
  assert.ok(Math.abs(Number(sizeMatch[1]) - 2383.94) < 1.5, `Expected ~2383.94pt width, got ${sizeMatch[1]}`);
  assert.ok(Math.abs(Number(sizeMatch[2]) - 3370.39) < 1.5, `Expected ~3370.39pt height, got ${sizeMatch[2]}`);

  const pdfFonts = execFileSync('pdffonts', [pdfPath], { encoding: 'utf8' });
  const fontLines = pdfFonts.trim().split(/\r?\n/).slice(2);
  assert.ok(fontLines.length >= 5, 'Expected embedded font subsets in poster PDF');
  for (const line of fontLines) {
    assert.match(line, /\byes\s+(?:yes|no)\s+(?:yes|no)\b/, `Unembedded font in poster PDF: ${line}`);
  }

  const extractedText = execFileSync('pdftotext', [pdfPath, '-'], { encoding: 'utf8' });
  assert.equal(extractedText.includes('\uFFFD'), false, 'Found U+FFFD replacement character in poster PDF text');
  const extractedCompact = extractedText.toLowerCase().replace(/\s+/g, '');
  for (const token of [
    `v${POSTER_SPEC_PINS.endashVersion}`,
    `v${POSTER_SPEC_PINS.specVersion}`,
    POSTER_SPEC_PINS.tcbLocFormatted,
    String(POSTER_SPEC_PINS.coreAstConstructors),
    POSTER_SPEC_PINS.verifiedDeclarationsFormatted,
    POSTER_SPEC_PINS.ncRange,
    `${POSTER_SPEC_PINS.activeTestFiles} active test files`,
    'CatNatural',
    'CatLax 0',
    'inverse witnesses',
    'WeakCat',
    'WCoherent',
    'Coherent Yoneda',
    'A directed return',
    'signed total',
    '4 Monograph Volumes',
    'Trunc',
    'w_elim',
  ]) {
    assert.equal(
      extractedCompact.includes(token.toLowerCase().replace(/\s+/g, '')),
      true,
      `Expected token '${token}' in rendered poster PDF text`,
    );
  }

  const pngBuf = fs.readFileSync(pngPath);
  assert.ok(
    pngBuf.subarray(0, 8).equals(Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])),
    'Invalid PNG signature',
  );
  const pngWidth = pngBuf.readUInt32BE(16);
  const pngHeight = pngBuf.readUInt32BE(20);
  assert.equal(pngWidth, 9933, `Expected 300 DPI A0 PNG width 9933, got ${pngWidth}`);
  assert.equal(pngHeight, 14042, `Expected 300 DPI A0 PNG height 14042, got ${pngHeight}`);
  assert.ok(
    pngBuf.length > 500_000 && pngBuf.length < 10 * 1024 * 1024,
    `Expected PNG size in (0.5 MiB, 10 MiB), got ${pngBuf.length} bytes`,
  );
  const pngSha256 = crypto.createHash('sha256').update(pngBuf).digest('hex');
  assert.equal(pngSha256, manifest.pngSha256, 'Poster PNG SHA-256 mismatch against poster-manifest.json');

  console.log(
    `[poster check] PASS — ${posterDir} (1 page ISO A0, ${fontLines.length} embedded fonts, ${pngWidth}x${pngHeight}px ${(pngBuf.length / 1024 / 1024).toFixed(2)} MiB PNG)`,
  );
  return manifest;
}

if (path.resolve(process.argv[1] ?? '') === __filename) {
  const argv = process.argv.slice(2);
  let dirArg;
  let specDocPath;
  let readmeDocPath;
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === '--spec-doc') {
      specDocPath = path.resolve(argv[++i]);
    } else if (argv[i] === '--readme-doc') {
      readmeDocPath = path.resolve(argv[++i]);
    } else if (!argv[i].startsWith('--') && !dirArg) {
      dirArg = argv[i];
    }
  }
  checkPosterA0({ posterDir: dirArg, specDocPath, readmeDocPath });
}
