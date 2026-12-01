<a id="how-to-read"></a>

# How To Read This Book

This book is **Volume 0** (*Foundations*) of a two-volume formal monograph
series. Readers aiming directly for pointed homotopy theory, spectra, stable
$\infty$-categories, triangulated homotopy categories $h\mathcal{C}$,
t-structure Abelian hearts $\mathcal{C}^\heartsuit$, spectral sequences, and
multiplicative `Ext` algebras can consult Chapters 1–2, 26, 30, 31, and 32
here before opening **Volume I** (*Synthetic & Computational Higher Algebra*).

Within Volume 0:

- The **shortest route** is the [prologue](#prologue) followed by
  [Chapter 8](#chapter-8) (`WalkingEnd(base, base) ≃ Nat`).
- The **foundational route** reads Chapters [1](#chapter-1)–[7](#chapter-7)
  first and returns to [Chapter 8](#chapter-8) with every kernel interface in
  hand.
- The **category and univalence spiral** runs through Chapters
  [9](#chapter-9)–[17](#chapter-17), culminating in `SIP`, Rezk completion,
  weighted limits/colimits, computational `JoinCat`, and the Cone–Coslice
  adjunction.
- The **local-to-global geometry spiral** runs through Chapters
  [18](#chapter-18)–[24](#chapter-24), culminating in `0`-axiom `Sheafify`,
  global sections $\Gamma(\mathbb{P}^1_R, \mathcal{O}) \simeq R$,
  non-affineness over $\mathbb{F}_2$, and certified $\mathcal{O}(n)$ Čech
  cohomology.
- The **groupoidal, higher-dimensional, and homological spirals** span Chapters
  [25](#chapter-25)–[32](#chapter-32), culminating in `Circle`, `Groupoidify ⊣ Path`,
  `GrayCat`, simplicial/cubical nerves and Kan fillers, LCCC Frobenius &
  `Pushout`/`Trunc0`, `AbelianCat` Snake/LES + LCF CAS, Lean `List`
  subsumption, and exploratory directed cone spectra.

Five reading paths make the dependencies explicit:

| Reader | Main path | Consult when needed |
| --- | --- | --- |
| type theorist | Prologue; Chapters 1, 3–8, 10, 12, 15, 25–27, 29, 30, and 32 | Chapters 2, 9, and 28 for directed action and laxity; Appendix G for the `Q`-free NbE kernel |
| category theorist | Prologue; Chapters 2, 5, and 8–32 | Chapters 1, 3, 4, and 7 for equality, propositions, univalence, and height |
| algebraic geometer | Chapters 13, 16, 18–24, 30, and 31 | Chapters 2, 3, 5, 6, and 12 for directed families, HITs, and adjunctions |
| higher-algebra reader (preparing for Vol. I) | Chapters 1, 2, 12, 17, 26, 27, and 30–32 | Volume I, Chapters 1–5 for $\mathsf{Sp}$, stable categories, $\mathcal{C}^\heartsuit$, AHSS/UCSS, and `Ext` algebras |
| implementer / external reviewer | Chapters 1, 2, 8, 14, 15, 20, 24, 27, 31, and 32; Appendices A, B, E, F, and G | `endash/playground/index.html` and `dist/books/` Blueprint |

## Executable Review And Browser Prover

To verify every `<!-- evidence:... -->` claim, cross-volume reference, and
literate ```` ```en ```` block offline:

```bash
node endash/dist/endash-cli.cjs book check
node endash/dist/endash-cli.cjs book build
```

Opening `endash/dist/books/index.html` launches the zero-CDN static
**Two-Volume Reader & Interactive Blueprint**, with direct *"Open in
Playground"* links into `endash/playground/index.html` (`< 190 KiB` gzipped
browser prover engine + pre-verified `0`-axiom stdlib snapshot pack).

## Notation Conventions

Composition is written in diagrammatic categorical order:

$$
g\circ f : x\longrightarrow z
$$

means “first $f$, then $g$.” Public functors in `StrictCat(u)` preserve
identities and composition strictly; default transformations in `Transf(±)` are
conventional lax. Admitted directed families $E : K \to \mathsf{Cat}_{\mathrm{cart}}$
use the Cartesian coefficient category, 2-periodic `Sigma(±)`, and direct
`Q`-free dependent `Hom_d` (`homd` / `homdc`). Bitstream dualities
`{ diff, tail }` distinguish dimension-one `op` ($T$), dimension-two `co`
($C_2$), above-one `coAbove2` ($R$), and all-positive `totalOp` ($O$).

## Evidence Status

Every theorem-like assertion carries one of four statuses in `evidence.json`:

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
