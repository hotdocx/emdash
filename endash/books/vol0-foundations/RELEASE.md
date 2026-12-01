# Volume 0 Book Verification & Release Checklist

The source manifest in `books/vol0-foundations/book.json` owns the Volume 0
edition version (`1.0.0-endash`) and chapter manifest (`00`..`32` + Appendices
`A`–`G`). Generated HTML reader pages and SVG blueprint graphs under
`dist/books/` are build outputs, never authoring authorities.

From the repository root:

```bash
node endash/scripts/build.mjs
node endash/dist/endash-cli.cjs book check
node endash/dist/endash-cli.cjs book build
./scripts/pnpmw --dir endash run check
```

Before tagging or releasing a new multi-volume edition:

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
