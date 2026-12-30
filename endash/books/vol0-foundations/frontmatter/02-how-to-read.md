<a id="how-to-read"></a>

# How To Read This Book

This is **Volume 0** of a four-volume series. The next volumes cover
higher algebra, algebraic geometry and higher computability. Each
later volume may use earlier ones. All the foundations needed for
the main example are developed here.

| Question | Start here | Then read |
| --- | --- | --- |
| How does a directed loop compute? | [Prologue](#prologue), [Chapter 8](#chapter-8) | 5–7 for induction and height, 26–27 for free inversion |
| What moves in a context? | [Chapter 2](#chapter-2) | 9, 11 and 28–29 for off-diagonal action, interchange and simplices |
| When can an equivalence give a path? | [Chapter 4](#chapter-4) | 10, 12, 15 and 25 for the different categories involved |
| What does evaluation at an identity recover? | [Chapter 13](#chapter-13) | 16–17 for weighted constructions and [Section 29.11](#higher-yoneda) for the higher results |
| How does a cover act on a probe? | [Chapter 18](#chapter-18) | 19–24 for sheaves and the projective line |
| Which tools lead into higher algebra? | [Chapter 12](#chapter-12) | 26, 27, 30–33 for spectra, homology and symmetry |
| How can a calculation be checked? | [Appendix B](#appendix-evidence) | Appendices E–G for evaluation, proof status and the formal rules |

## Executable Review And Browser Prover

The reader links each checked claim to its declaration and each
live example to its source. The local build verifies dependencies,
checks the examples and constructs the four-volume site. In the
source checkout, after building the CLI, one may also check a revised
manuscript without rendering it.

```bash
node endash/dist/endash-cli.cjs book check
```

Open `endash/dist/books/index.html` to explore the reading routes,
evidence tables and links to the browser prover. An exported tree
uses the CLI under `prebuilt/` and the paths in its own guide.

## Notation Conventions

Write $g\circ f$ for first $f$, then $g$. The strict fragment
uses `Functor` with profiled transformation Homs. `WeakMap` and
`LaxMap` form other mapping categories, with reversible or directed
structural comparisons. `WCoherent` has weak maps as its objects
and a different Hom from the ordinary lax one. Brackets $[A,B]$
refer to the mapping category specified in the surrounding section.

Earlier presentations of this theory use names such as
`Functor_cat`, `tapp1_func` and `ProfComparison`. In mathematical
derivations they denote a construction or a proposed interface.
Executable blocks use Endash syntax. The status notes and the
register distinguish the exact checked result from any stronger
mathematical context in which it appears.

## Evidence Status

When following an argument, distinguish these four statuses.

- **Checked.** An active `0`-axiom `endash` declaration (`printAxioms === []`)
  and an executable test suite establish the stated interface.
- **Formal consequence.** The assertion follows directly from named checked
  `0`-axiom interfaces.
- **Mathematical development.** Exposition in ordinary mathematics with stated
  formalization prerequisites.
- **Research boundary.** A metatheoretic or higher-coherence question
  deliberately outside the current checked library, carrying zero purported
  owners.

Adapted HoTT passages and licenses are recorded in
`references/third-party-sources.json` under CC BY-SA 3.0.
