<a id="how-to-read"></a>

# How To Read Volume II

The series contains four volumes. The dependency diagram below
shows the three that enter this volume. Volume III is a second
application of the common foundations.

Every chapter in **Volume II** synchronizes three machine-audited artefacts
checked together by `endash book check`:

| Artefact | Location | Role in Volume II |
| --- | --- | --- |
| **1. Algebraic Geometry Blueprint Catalog** | `books/catalogs/stacks-ega-map.json` | Maps *Stacks Project* (`@stacks[...]`), *EGA* (`@ega[...]`), *SGA* (`@sga[...]`), and *Weil* (`@weil[...]`) items (`40 / 40` `proved-0-axioms`) to Volume 0/I prerequisites, Volume II chapters, and `0`-axiom `endash` owners |
| **2. Executable Formalization & LCF CAS** | `stdlib/en/AlgebraicGeometry/*.en`, `src/stdlib/{hilbert_ag,derham,lefschetz}_bridge.ts`, `src/cas/{hilbert_proj_ag,derham_hkr,lefschetz_weil}.ts` | Kernel-checked `.en` and stdlib definitions, theorems, `by cas_hilbert` / `by cas_derham` / `by cas_lefschetz` certificates, and negative soundness controls (`NC-18a`–`NC-20c`) |
| **3. Living Monograph & Reader** | `books/vol2-algebraic-geometry/` -> `dist/books/vol2/index.html` | Prose informalization, **Nine-Source Alignment Boxes**, verified `<!-- evidence:... -->` pills, and live literate ```` ```en ```` blocks |

## Conventions Across Volume II

1. **Earlier volumes (`vol0 -> vol1 -> vol2`).** Volume II cites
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
3. **Live ```` ```en ```` and ```` ```en invalid ```` Blocks.** Each valid literate example is elaborated and verified with `printAxioms === []`,
   and every ```` ```en invalid ```` block must deterministically fail closed
   during `endash book check`.

## Local Commands

```bash
node endash/dist/endash-cli.cjs book check
node endash/dist/endash-cli.cjs book build
node endash/dist/endash-cli.cjs book query pic_glued_p1_iso_int
node endash/dist/endash-cli.cjs tags --namespace ega
```

## Reading A Theorem With Parameters

The formal scope printed next to a catalog item identifies the
data of the corresponding Endash construction. For example, the
test on a principal sieve requires a ring system, restriction maps
and their composition law. The comparison of points asks for the
universal property at the chosen test ring. The two results address
different parts of the interpretation of a principal open.

| Chapters | Input to keep in view |
| --- | --- |
| 1–3 | Chosen test rings, the specified base change and the two-chart model of sections. A free-power description of a carrier and a nondegenerate pairing are separate conclusions. |
| 4–7 | A polynomial presentation and grading for the computed example, a specified coefficient field for a count, or the tensor and faithful flatness data in a descent argument. |
| 8–10 | The displayed matrix algebra and its modules, the relations on the glued projective line, and the coefficient characteristic in the de Rham calculation. |
| 11–15 | Excision and adjunction data, the indicated truncation of the exterior operations, and the specific jet or trace model used for each computation. |
| 16–22 | Distinct roots and multiplicity data, Gram and valuation bounds, and any window or slope hypotheses. A calculation over a finite field provides an instance. |
| 23–26 | The hypotheses of the reduction, including any classical inputs and the remaining comparison with the intended arithmetic and analytic objects. |

Appendix B works from prime or filter data. Appendix C records
the status of each input to the conditional arguments. In particular,
a model of an abstract interface can test consistency of its
equations on that model while leaving the intended instance open.
