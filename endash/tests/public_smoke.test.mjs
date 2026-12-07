import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const cli = path.join(root, "prebuilt", "endash-cli.cjs");
const mcp = path.join(root, "prebuilt", "endash-mcp.cjs");

// 1. Verify IP boundary & required public artifacts
assert.equal(fs.existsSync(path.join(root, "src")), false, "Private src/ must not exist in public distribution");
assert.equal(fs.existsSync(path.join(root, "docs")), false, "Private docs/ must not exist in public distribution");
assert.equal(fs.existsSync(path.join(root, "FORMAL_TYPE_THEORY.md")), true, "Missing FORMAL_TYPE_THEORY.md");
assert.equal(fs.existsSync(path.join(root, "RESEARCH_PAPER.md")), true, "Missing RESEARCH_PAPER.md");
for (const pdf of ["endash-research-paper.pdf", "endash-overview-article.pdf", "endash-vol0-foundations.pdf", "endash-vol1-higher-algebra.pdf", "endash-vol2-algebraic-geometry.pdf", "endash-vol3-higher-computability.pdf"]) {
  const p = path.join(root, "books", "pdf", pdf);
  assert.ok(fs.existsSync(p) && fs.statSync(p).size > 10_000, `Missing or empty PDF: ${pdf}`);
}
const posterPdf = path.join(root, "books", "poster", "endash-formal-type-theory-poster-a0.pdf");
const posterPng = path.join(root, "books", "poster", "poster-functorial-type-theory.png");
assert.ok(fs.existsSync(posterPdf) && fs.statSync(posterPdf).size > 100_000, "Missing ISO A0 poster PDF");
assert.ok(fs.existsSync(posterPng) && fs.statSync(posterPng).size > 500_000 && fs.statSync(posterPng).size < 10 * 1024 * 1024, "Missing or out-of-bounds 300 DPI poster PNG");
assert.equal(fs.existsSync(path.join(root, "books", "poster", "poster-preview-full.png")), false, "Duplicate low-DPI poster PNG forbidden");

// 2. CLI verification on plain-source .en showcases & Deligne Weil module
const checkOut = JSON.parse(execFileSync(process.execPath, [cli, "check", "stdlib/en/HigherAlgebraShowcase.en", "--strict-axioms", "--json"], { cwd: root, encoding: "utf8" }));
assert.equal(checkOut.ok, true);
const checkCompOut = JSON.parse(execFileSync(process.execPath, [cli, "check", "stdlib/en/ComputabilityShowcase.en", "--strict-axioms", "--json"], { cwd: root, encoding: "utf8" }));
assert.equal(checkCompOut.ok, true);

const queryOut = JSON.parse(execFileSync(process.execPath, [cli, "book", "query", "Deligne", "--json"], { cwd: root, encoding: "utf8" }));
assert.equal(queryOut.ok, true);
assert.ok(queryOut.count >= 1);

// 3. MCP JSON-RPC 2.0 STDIO smoke check
const mcpRaw = execFileSync(process.execPath, [mcp, "--workspace", root], {
  cwd: root,
  input: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "tools/list", params: {} }) + "\n",
  encoding: "utf8",
});
const mcpResp = JSON.parse(mcpRaw.trim().split(/\r?\n/)[0]);
assert.ok(Array.isArray(mcpResp.result?.tools) && mcpResp.result.tools.length >= 8);

// 4. Hermetic Browser Engine + Compressed Pack execution
const sandbox = { TextEncoder, TextDecoder, DecompressionStream, Response, Blob, Uint8Array, ArrayBuffer, performance: { now: () => Date.now() }, console: { log: () => {}, warn: () => {}, error: () => {} } };
vm.createContext(sandbox);
vm.runInContext(fs.readFileSync(path.join(root, "prebuilt", "endash-stdlib-pack.js"), "utf8"), sandbox, { timeout: 120_000 });
vm.runInContext(fs.readFileSync(path.join(root, "prebuilt", "endash-browser.js"), "utf8"), sandbox, { timeout: 240_000 });
const browserRes = JSON.parse(vm.runInContext("JSON.stringify(Endash.checkShowcaseOrSource('import CategoryTheory.YonedaFundamental\\ndef ok : Nat := 1\\n', 'smoke.en'))", sandbox, { timeout: 240_000 }));
assert.equal(browserRes.ok, true);
assert.equal(browserRes.axiomFree, true);

console.log("[endash public smoke] PASS — CLI, MCP, Browser Sandbox, 6 PDFs, & IP Boundary verified.");
