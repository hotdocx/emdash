# Volume 0 — *Functorial Type Theory* (`endash` Direct-Kernel Edition)

This directory is the canonical authoring source for **Volume 0** of the
multi-volume `endash` monograph series: *Functorial Type Theory: Univalent
Foundations for Mathematics* (`1.3.0-endash`, with a working foundations revision dated 29 December 2026).

It was forked once from the frozen archival v3.2 manuscript (`emdash2/book/`,
`0.11.0-dev`) and upgraded end-to-end to serve as the living foundations
volume over `endash`'s direct `Q`-free normalization-by-evaluation (NbE)
kernel, `.en` surface language, and LCF-certified `BigInt` computer-algebra
bridge. **Volume I** (`../vol1-higher-algebra/`) builds directly upon Volume 0
to formalize and informalize Jacob Lurie's *Higher Algebra*.

Historical book record: [10.5281/zenodo.21544186](https://doi.org/10.5281/zenodo.21544186).
Code and source: [hotdocx/emdash](https://github.com/hotdocx/emdash).

## Source Map

- `book.json` owns Volume 0 metadata, chapter/appendix order (prologue and chapters 1 through 33), and
  renderer output target.
- `STYLE.md` owns prose, formal-status, and HoTT attribution conventions.
- `evidence.json` maps every `<!-- evidence:... -->` marker in Volume 0 to
  `0`-axiom `endash` `GlobalEnv` declarations and independent
  `endash/tests/*.test.ts` reviewers.
- `CREDITS.md` and `LICENSE.md` (`CC-BY-SA-3.0`) preserve upstream attribution
  for HoTT-adapted passages recorded in `references/third-party-sources.json`.
- `RELEASE.md` records the multi-volume verification and static reader/blueprint
  build checklist.

## Commands

From the repository root, check changes to the manuscript after
building the CLI. If the full build has just checked the same sources,
use its existing book audit.

```bash
node endash/dist/endash-cli.cjs book check
```

Generated reader and blueprint HTML artifacts are emitted into
`endash/dist/books/` with zero external HTTP/CDN dependencies and must never
be hand-edited as authoring sources.

## Authority

The active `endash` direct-kernel sources (`src/` and `stdlib/en/`) and test
suites (`tests/`) outrank book prose whenever they disagree. Any prose update
to a checked claim must be synchronized with `evidence.json` and verified by
`endash book check`.
