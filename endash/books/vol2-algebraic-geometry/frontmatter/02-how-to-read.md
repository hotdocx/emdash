<a id="how-to-read"></a>

# How To Read Volume II: Nine-Source Blueprint & Three-Volume DAG

Every chapter in **Volume II** synchronizes three machine-audited artefacts
checked together by `endash book check`:

| Artefact | Location | Role in Volume II |
| --- | --- | --- |
| **1. Algebraic Geometry Blueprint Catalog** | `books/catalogs/stacks-ega-map.json` | Maps *Stacks Project* (`@stacks[...]`), *EGA* (`@ega[...]`), *SGA* (`@sga[...]`), and *Weil* (`@weil[...]`) items (`40 / 40` `proved-0-axioms`) to Volume 0/I prerequisites, Volume II chapters, and `0`-axiom `endash` owners |
| **2. Executable Formalization & LCF CAS** | `stdlib/en/AlgebraicGeometry/*.en`, `src/stdlib/{hilbert_ag,derham,lefschetz}_bridge.ts`, `src/cas/{hilbert_proj_ag,derham_hkr,lefschetz_weil}.ts` | Kernel-checked `.en` and stdlib definitions, theorems, `by cas_hilbert` / `by cas_derham` / `by cas_lefschetz` certificates, and negative soundness controls (`NC-18a`–`NC-20c`) |
| **3. Living Monograph & Reader** | `books/vol2-algebraic-geometry/` -> `dist/books/vol2/index.html` | Prose informalization, **Nine-Source Alignment Boxes**, verified `<!-- evidence:... -->` pills, and live literate ```` ```en ```` blocks |

## Conventions Across Volume II

1. **Acyclic Three-Volume Citations (`vol0 -> vol1 -> vol2`).** Volume II cites
   downward into Volume 0 (`@vol0[chapter-20]`, `@vol0[chapter-23]`,
   `@vol0[chapter-33]`) and Volume I (`@vol1[chapter-8]`, `@vol1[chapter-10]`,
   `@vol1[chapter-11]`, `@vol1[chapter-18]`). Any upward citation from Volume 0
   or Volume I into Volume II is deterministically rejected (`UPWARD_VOLUME_CITATION`,
   `NC-18a` / `NC-20c`).
2. **Nine-Source Literature Pills.** Prose and `.en` declarations cross-reference
   `AxiomMath/Weil` & Freitag–Kiehl (`@weil[...]`), *SGA 1–7* (`@sga[...]`),
   *EGA I–IV* (`@ega[...]`), *The Stacks Project* (`@stacks[...]`), Lurie's
   *Higher Algebra* (`@ha[...]`) and *Kerodon* (`@kerodon[...]`), Cisinski
   (`@cisinski[...]`), Lean 4 *Mathlib* (`@mathlib[...]`), and *Symmetry*
   (`@symmetry[...]`).
3. **Live ```` ```en ```` and ```` ```en invalid ```` Blocks.** Every positive
   ```` ```en ```` block is elaborated and verified with `printAxioms === []`,
   and every ```` ```en invalid ```` block must deterministically fail closed
   during `endash book check`.

## Local Commands

```bash
node endash/dist/endash-cli.cjs book check
node endash/dist/endash-cli.cjs book build
node endash/dist/endash-cli.cjs book query pic_glued_p1_iso_int
node endash/dist/endash-cli.cjs tags --namespace ega
```
