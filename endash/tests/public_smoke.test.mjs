import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const cli = path.join(root, "prebuilt", "endash-cli.cjs");
const mcp = path.join(root, "prebuilt", "endash-mcp.cjs");
const requireCjs = createRequire(import.meta.url);

// 1. Check the copies before executing any code from this export.
const manifest = JSON.parse(fs.readFileSync(path.join(root, "prebuilt/release-manifest.json"), "utf8"));
const verifyHash = (p, expected) => assert.equal(createHash("sha256").update(fs.readFileSync(p)).digest("hex"), expected, "Artifact SHA-256 mismatch: " + p);
verifyHash(cli, manifest.artifacts.cliSha256);
verifyHash(mcp, manifest.artifacts.mcpSha256);
verifyHash(path.join(root, "prebuilt/measurements.json"), manifest.artifacts.measurementsSha256);
verifyHash(path.join(root, "prebuilt/endash-browser.js"), manifest.artifacts.browserSha256);
verifyHash(path.join(root, "prebuilt/endash-stdlib-pack.js"), manifest.artifacts.stdlibPackSha256);
verifyHash(path.join(root, "prebuilt/stdlib-core-snapshot.json"), manifest.artifacts.coreSnapshotSha256);
verifyHash(path.join(root, "prebuilt/stdlib-en-ensnaps.json.gz"), manifest.artifacts.enEnsnapsGzSha256);
for (const [name, digest] of Object.entries(manifest.sources)) verifyHash(path.join(root, "stdlib", name), digest);
assert.deepEqual(fs.readdirSync(path.join(root, "stdlib")).sort(), ["en", "ts", "tsconfig.json"]);
for (const group of ["en", "ts"]) {
  const dir = path.join(root, "stdlib", group);
  const files = fs.readdirSync(dir, { recursive: true }).filter(f => !fs.lstatSync(path.join(dir, f)).isDirectory());
  const expected = Object.keys(manifest.sources).filter(f => f.startsWith(group + "/"));
  if (group === "ts") expected.push("ts/ambient.d.ts");
  assert.deepEqual(files.map(f => group + "/" + f.split(path.sep).join("/")).sort(), expected.sort());
}
const counts = manifest.unified;
assert.equal(counts.modules, counts.replayed);
assert.equal(counts.nativeModules, counts.nativeReplayed);
assert.equal(counts.showcases, counts.showcaseReplayed);
assert.equal(Object.keys(manifest.sources).filter(p => p.startsWith("en/")).length, counts.allSources + counts.allShowcases);
assert.equal(counts.qualifiedFullLibrary, false);
assert.ok(counts.selectedSources.includes("Native.Universe") && counts.selectedSources.includes("Yoneda.CoherentYoneda"));
assert.equal(manifest.buildMode, "selected-foundations");
const pdfManifest = JSON.parse(fs.readFileSync(path.join(root, "books/pdf/pdf-manifest.json"), "utf8"));
assert.equal(pdfManifest.files.length, 6);
for (const entry of pdfManifest.files) {
  assert.equal(entry.sha256, entry.replaySha256);
  verifyHash(path.join(root, "books/pdf", entry.filename), entry.sha256);
}
// Verify IP boundary & required public artifacts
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
verifyHash(posterPdf, manifest.artifacts.posterPdfSha256);
verifyHash(posterPng, manifest.artifacts.posterPngSha256);
assert.ok(fs.existsSync(posterPdf) && fs.statSync(posterPdf).size > 100_000, "Missing ISO A0 poster PDF");
assert.ok(fs.existsSync(posterPng) && fs.statSync(posterPng).size > 500_000 && fs.statSync(posterPng).size < 10 * 1024 * 1024, "Missing or out-of-bounds 300 DPI poster PNG");
assert.equal(fs.existsSync(path.join(root, "books", "poster", "poster-preview-full.png")), false, "Duplicate low-DPI poster PNG forbidden");

// 2. CLI verification on the selected examples and the two foundational calculations
const subprocOut = JSON.parse(execFileSync(process.execPath, [cli, "check", "stdlib/en/ListShowcase.en", "--strict-axioms", "--json"], { cwd: root, encoding: "utf8" }));
assert.equal(subprocOut.ok, true);
const { runEndashCli } = requireCjs(cli);
function runCliJson(args) {
  const chunks = [];
  const code = runEndashCli(args, { cwd: root, stdout: (s) => chunks.push(s), stderr: () => {} });
  assert.equal(code, 0, `CLI failed for ${args.join(" ")}`);
  return JSON.parse(chunks.join(""));
}
const checkOut = runCliJson(["check", "stdlib/en/CircleShowcase.en", "--strict-axioms", "--json"]);
assert.equal(checkOut.ok, true);
const checkCompOut = runCliJson(["check", "stdlib/en/Computability/Clock.en", "--strict-axioms", "--json"]);
assert.equal(checkCompOut.ok, true);
const checkNsOut = runCliJson(["check", "stdlib/en/HigherCategory/DependentHom.en", "--strict-axioms", "--json"]);
assert.equal(checkNsOut.ok, true);

const degree = runCliJson(["check", "stdlib/en/Native/Degree.en", "--json"]);
assert.ok(degree.axiomFree && degree.declaredNames.includes("Measure.computed"));
const universe = runCliJson(["axioms", "Native.Universe", "Native.univalence", "--json"]);
assert.deepEqual(universe.declarations, [{ name: "Native.univalence", axioms: [] }]);
for (const [id, term, expected] of [
  ["Native.Literal", "Literal.direct", "false"], ["Native.Literal", "Literal.constant", "8"],
  ["Native.Degree", "Measure.answer", "inl 4"], ["Native.Degree", "Measure.again", "inl 8"],
  ["Native.Observed", "Distinguish.n Distinguish.inverseTurn", "inr 0"],
]) assert.equal(runCliJson(["eval", id, term, "--json"]).value, expected);
const common = runCliJson(["check", "stdlib/en/Foundations/CircleFamily.en", "--json"]);
assert.ok(common.ok && common.axiomFree && common.declaredNames.includes("SpaceLabels.negative"));
assert.equal(runCliJson(["eval", "Foundations.CircleFamily", "Circle.encodeBase SpaceLabels.control", "--json"]).value, "inl 2");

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
vm.runInContext(fs.readFileSync(path.join(root, "prebuilt", "endash-stdlib-pack.js"), "utf8"), sandbox, { timeout: 240_000 });
vm.runInContext(fs.readFileSync(path.join(root, "prebuilt", "endash-browser.js"), "utf8"), sandbox, { timeout: 360_000 });
const browserRes = JSON.parse(vm.runInContext("JSON.stringify(Endash.checkShowcaseOrSource('import Cat.WalkingArrow\\ndef ok : Nat := 1\\n', 'smoke.en'))", sandbox, { timeout: 600_000 }));
assert.equal(browserRes.ok, true);
assert.equal(browserRes.axiomFree, true);
const loader = new sandbox.Endash.ModuleLoader();
const { env } = loader.prepareSource("Smoke", "import Native.Literal\nimport Foundations.Family\ntheorem mixed : SpaceFamily.move Type (fun X => X) Bool Bool Literal.p true = false := rfl").check();
assert.equal(env.globals.signature, "unified");
for (const name of ["mixed", "Literal.returns", "Native.univalence"]) env.assertAxiomFree(name);
assert.throws(() => loader.prepareSource("Strict", "def bad (X : Type) : StrictCat 0 := Path X").check(), /path-cat is outside/);
sandbox.Endash.getSharedBrowserLoader().loadModuleReadOnly("Native.Universe").env.assertAxiomFree("Native.univalence");

console.log("[endash public smoke] PASS — CLI, MCP, Browser Sandbox, 6 PDFs, & IP Boundary verified.");
