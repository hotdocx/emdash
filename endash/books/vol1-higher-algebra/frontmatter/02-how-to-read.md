<a id="how-to-read"></a>

# How To Read Volume I: The Three-Artefact Triangle

Every chapter in **Volume I** connects three synchronized artefacts verified
together by `endash book check`:

| Artefact | Location | Role in Volume I |
| --- | --- | --- |
| **1. Source Literature Catalog** | `books/catalogs/lurie-ha-map.json` | Maps Lurie *Higher Algebra* (`@ha[...]`) and *Kerodon* (`@kerodon[...]`) tags to Volume 0 prerequisites, Volume I chapters, and `0`-axiom `endash` owners |
| **2. Executable Formalization** | `stdlib/en/HigherAlgebra/*.en`, `src/stdlib/*`, `src/cas/*` | Kernel-checked `.en` and stdlib definitions, theorems, LCF CAS tactics, and negative soundness controls (`NC-13a`–`NC-14c`) |
| **3. Living Monograph & Blueprint** | `books/vol1-higher-algebra/` -> `dist/books/vol1/index.html` | Prose informalization, **HA $\leftrightarrow$ Synthetic Alignment Boxes**, verified `<!-- evidence:... -->` pills, and live literate ```` ```en ```` blocks |

## Conventions In Each Chapter

1. **Downward `@vol0[...]` Citations.** Volume I depends acyclically on Volume 0
   (@vol0[chapter-1], @vol0[chapter-26], @vol0[chapter-30], @vol0[chapter-31],
   @vol0[chapter-32]). Every `@vol0[anchor]` pill resolves to an existing
   Volume 0 anchor; upward citations from Volume 0 into Volume I are rejected by
   the compiler (`UPWARD_VOLUME_CITATION`, `NC-14c`).
2. **HA / Kerodon Alignment Boxes.** Whenever a classical simplicial definition
   in *Higher Algebra* is reformulated synthetically in `endash`, an explicit
   **Alignment Box** contrasts the classical inner-horn / model-categorical
   mechanism with the `0`-axiom `endash` construction and states the negative
   control that prevents vacuous or degenerate models.
3. **Live Literate ```` ```en ```` and ```` ```en invalid ```` Blocks.**
   - Standard ```` ```en ```` blocks within a chapter share a cumulative module
     session: every block is parsed, elaborated, typechecked in the trusted NbE
     kernel, and audited for `printAxioms === []` during `endash book check`.
     In the rendered HTML (`dist/books/vol1/index.html`), each block includes an
     **Open in Playground** button launching `playground/index.html` offline.
   - Blocks marked ```` ```en invalid ```` are executable **negative soundness
     examples**: they *must* be rejected by the typechecker, tactic engine, or
     `0`-axiom gate (if an `invalid` block ever passes, `endash book check`
     fails with `LITERATE_EXPECTED_FAILURE_PASSED`!).

## Verifying And Querying Locally

```bash
node endash/dist/endash-cli.cjs book check
node endash/dist/endash-cli.cjs book build
node endash/dist/endash-cli.cjs book query heartToAbelianCat
```

## Following The Hypotheses

To read a comparison with *Higher Algebra*, start with its input
and then locate the map whose laws are checked. An axiom report
can be empty even when a theorem takes substantial data. The
following distinctions recur throughout the volume.

| Chapters | What to look for |
| --- | --- |
| 1–3 | Pointed maps retain their basepoint paths. The stable mapping data and rotations are supplied. Adjacent zero composites need a further argument for exactness. The abelian heart uses the extra hypotheses of Section 3.3. |
| 4–6 | Start with a given exact couple or resolution. Certificates apply to the displayed pages and products. Roof composition uses Ore data. The normalization calculation in Chapter 6 is in degrees zero and one. |
| 7–9 | Compare the action of tensor on a changing input with a pairing specified on prespectra. The monadicity argument uses split forks. Check the coefficient ring and degree before applying a homology calculation. |
| 10–12 | The trace consumes duality data. The derivation calculation assumes a universal differential module at the representation step. The étale and singular examples use the displayed truncated polynomial rings. |
| 13–15 | Keep the acting group, stabilizer and module structures fixed when reading an equivalence. A certificate for the indicated presentation needs a comparison before being used for another one. |
| 16–18 | An additive invariant takes relations from a specified exact structure. A point of the free loop space carries an actual loop. The adjunction and excision data in a six-functor calculation are inputs. |
| 19–22 | Slope comparisons use the chosen filtration and rank assumptions. The valuation result requires a Smith factorization. The Fourier calculations have specified coefficient and independence hypotheses. |
| 23–28 | The analytic arguments use rational and regular Cauchy data. Retain the divisibility, height and dispersion assumptions in the statements. An estimate for the indicated data leaves the construction of those data as a separate question. |

For example, the element type in an action may be the same in
two presentations while the action on an arrow differs. See the
Boolean example in Section 8.3 and compare @vol0[chapter-29].
