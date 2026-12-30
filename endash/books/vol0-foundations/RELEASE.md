# Volume 0 Book Verification & Release Checklist

The volume manifest `book.json` records edition `1.3.0-endash`,
the prologue, 33 chapters, appendices A–G and supporting material.
The original date belongs to that edition. A local working revision
is recorded separately in the front matter.

For a local integration check, follow the active package guidance.
Check the source profile before the full build when the checker
changes. The build already verifies the series and constructs its
static reader. The kernel and artifact profiles cover additional
regressions and local render checks. Their success leaves publication
as a separate decision.

An authorized publication also requires the following review.

- update `edition`, `editionVersion`, `publicationDate`, and `status` in
  `book.json` together;
- verify every third-party adaptation is present in
  `references/third-party-sources.json` and compatible with `CC-BY-SA-3.0`;
- confirm every `checked` and `formal-consequence` claim in `evidence.json`
  resolves to an active `0`-axiom `GlobalEnv` declaration (`printAxioms === []`)
  and an existing `endash/tests/*.test.ts` reviewer;
- confirm `books/series.json` forms an acyclic volume DAG (`vol0 -> vol1`
  forbidden) and every literate ```` ```en ```` block elaborates cleanly;
- confirm generated `dist/books/**/*.html` files contain zero external HTTP/CDN
  script, stylesheet, or font URLs and include `@page` print CSS;
- run the complete `endash` check suite and verify zero SHA-256 drift in pinned
  overview artifacts.

If any gate fails, fix the authoritative chapter, manifest, compiler, or
evidence source and rebuild. Never patch generated files under `dist/books/`
directly.
