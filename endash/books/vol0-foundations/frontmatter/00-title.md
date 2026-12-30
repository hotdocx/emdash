<a id="edition-notice"></a>

## Volume 0 — `endash` Direct-Kernel Foundations Edition (`1.3.0-endash`)

**Foundations revision · 29 December 2026.** This working text builds
on the December 1 edition. Its bibliographic record and original date
are retained below and in the volume manifest.

A directed loop can be traversed repeatedly. Why should its powers
be natural numbers, while the paths around a circle give integers?
[Chapter 8](#chapter-8) constructs a cell from a based arrow to its
normal form before extracting an equality. [Chapter 26](#chapter-26)
uses an invertible operation, successor on the integers. The
difference between those two inputs drives much of this volume.

A second question connects the two calculations to category theory.
How much can one recover by evaluating a transformation at a single
identity? [Chapter 13](#chapter-13) proves the ordinary lemma. In
[Section 29.11](#higher-yoneda) the answer depends on what becomes
of the naturality square. A directed comparison and an equivalence
of categories lead to different conclusions. A statement about
paths in a type of transformations needs its own identity principle.

The common language is a functorial dependent type theory.
Strict functors have computational laws. For weak or lax maps the
structural comparisons are themselves cells, with specified reversals
at weak strength. A category of transformations can admit directed
squares or require coherent reversibility on mixed inputs. The operator
which changes a diagram must act on more than its values at objects.

The four volumes apply these ideas to foundations, higher algebra,
algebraic geometry and higher computability. Use the
[reading guide](#how-to-read) for routes through this volume and
[Appendix F](#appendix-status) for the hypotheses and limits of its
checked results. The record of a checked statement lives in the
evidence register. Its proof is a declaration checked in Endash.

Book record: [10.5281/zenodo.21544186](https://doi.org/10.5281/zenodo.21544186).
Code and source: [github.com/hotdocx/emdash](https://github.com/hotdocx/emdash).
The [bibliographic self-reference](#ref-emdash-book) identifies this volume.

Copyright © 2026 the emdash and endash contributors. Except where separately
identified, the book text is licensed under CC BY-SA 3.0. See
[Credits and Third-Party Attribution](#book-credits) and the source files
`CREDITS.md` and `LICENSE.md`.

> **Formal status — scope boundary.** Every `checked` claim in `evidence.json`
> resolves to an axiom-free (`0`-axiom) `endash` declaration and an executable
> test suite. Global metatheorems (confluence, strong normalization, and
> semantic soundness of arbitrary future extensions) remain explicitly labeled
> `research-boundary` in Appendix G.7.
