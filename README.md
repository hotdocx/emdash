# `emdash` & `endash` — Functorial Type Theory

**Read the Books & Research Papers:**
- **emdash Monograph (`v3.2`)** — [*Functorial Type Theory: Univalent Foundations for Mathematics*](./docs/emdash-book.pdf) ([Markdown](./docs/emdash-book.md) · [Overview Paper PDF](./docs/emdash3_2.pdf) · [Zenodo DOI `10.5281/zenodo.21544186`](https://doi.org/10.5281/zenodo.21544186) · [Live Integrated Reviewer](https://hotdocx.github.io/emdash/))
- **endash Research Paper, ISO A0 Poster, & Formal Type Theory (`v0.4.0`)** — [*Functorial Type Theory Without the Profunctor Ladder: Direct Glued Normalization-by-Evaluation, Certified Algebra, and Machine-Checked Geometry in `endash`*](./endash/books/pdf/endash-research-paper.pdf) ([Markdown](./endash/RESEARCH_PAPER.md) · [Formal Type Theory Rules](./endash/FORMAL_TYPE_THEORY.md) · [ISO A0 Specification Poster PDF](./endash/books/poster/endash-formal-type-theory-poster-a0.pdf) · [Earlier Narrated Poster Presentation](https://hotdocx.github.io/slideshows/endash-ftt-poster-2026/) · [Executive Overview PDF](./endash/books/pdf/endash-overview-article.pdf))
- **endash Four-Volume Series · 431 checked claims and 166 executable blocks**
  - [**Volume 0** — *Functorial Type Theory: Univalent Foundations for Mathematics* (`1.3.0-endash`)](./endash/books/pdf/endash-vol0-foundations.pdf)
  - [**Volume I** — *Functorial Type Theory, Volume I: Synthetic & Computational Higher Algebra* (`1.1.0-endash`)](./endash/books/pdf/endash-vol1-higher-algebra.pdf)
  - [**Volume II** — *Functorial Type Theory, Volume II: Synthetic & Computational Algebraic Geometry* (`0.8.0-endash`)](./endash/books/pdf/endash-vol2-algebraic-geometry.pdf)
  - [**Volume III** — *Functorial Type Theory, Volume III: Synthetic & Higher Computability Theory* (`1.0.0-endash`)](./endash/books/pdf/endash-vol3-higher-computability.pdf)

---

## Overview

`emdash` is a research programme, formal mathematical library, and AI-native scientific computing workbench for **Functorial Type Theory**: a dependent type theory in which categorical variance, functoriality, naturality, and higher cells are native computational operations rather than external proof obligations bolted onto set-based encodings.

[![The Functorial Type Theory book on an ivory study desk, with a QR code linking to the emdash repository.](./.github/assets/emdash-book-ivory-study-desk-qr.png)](./docs/emdash-book.pdf)

The repository unites two complementary realizations of the same foundational mathematics:

1. **`emdash` (`v3.2`, [`emdash2/`](./emdash2/) + [`src/v3_2/`](./src/v3_2/) + [`packages/emdash/`](./packages/emdash/))**:
   The authoritative Lambdapi logical-framework specification (`emdash2/emdash3_2.lp` and one-way extension modules), paired with a backend-neutral explicit Core checker in TypeScript, a client-side browser reviewer, native polynomial/homological algebra engines, and AI-native workspace/plugin workflows ([`plugins/emdash/`](./plugins/emdash/README.md) & [`plugins/emdash-cloud/`](./plugins/emdash-cloud/README.md)).
2. **`endash` (`v0.4.0`, [`endash/`](./endash/README.md) & [`github.com/hotdocx/endash`](https://github.com/hotdocx/endash))**:
   A standalone prover for weak ω-categories, weak or lax ω-functors and iterated transformations, with a computational strict fragment. The default profile remains directed. For direct path induction, use the [ordinary path profile](./endash/LANGUAGE_AND_TOOLING_GUIDE.md#ordinary-path-induction). The kernel has no runtime dependencies. The distribution includes the `.en` standard library, certified algebra, CLI, MCP server, offline browser prover and four volumes of checked mathematics.

> **Endash proof-checking correction.** Upgrade both Endash packages to
> v0.4.0 and recheck earlier proof sources. Version 0.3.0 corrected
> a comparison involving identity transformations in v0.2.0.
> The v0.1.6 checker could
> accept a closed term of `Empty` by losing a higher comparison in a
> comma construction. The path-induction fix in that version addressed
> a separate issue. Regenerate snapshots with the matching library.
> [Read the release notes](./endash/README.md) before relying on old receipts.

---

## Repository Architecture

| Directory / Package | Role | Key Entrypoints |
| --- | --- | --- |
| [`emdash2/`](./emdash2/) | Active Lambdapi `v3.2` mathematical authority (strict $\omega$-categories, strict functors, lax transformations, `Cat_cart` families, `Homd` ladder, simplicial/cubical nerves, sites, & homological algebra) | [`emdash2/emdash3_2.lp`](./emdash2/emdash3_2.lp), [`EMDASH_FOUNDATIONS.md`](./emdash2/reports/EMDASH_FOUNDATIONS.md) |
| [`src/v3_2/`](./src/v3_2/) & [`packages/emdash/`](./packages/emdash/) | TypeScript surface elaborator, backend-neutral explicit Core checker, native algebra/proof–CAS lowering, and AI-native proof-plan/goal-graph SDK (`@hotdocx/emdash`) | [`TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md`](./docs/TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md) |
| [`emdash-template/`](./emdash-template/) | Standalone client-side browser workbench & [live integrated reviewer](https://hotdocx.github.io/emdash/) | `./scripts/pnpmw run reviewer:dev` |
| [`emdash2/print/`](./emdash2/print/) & [`emdash2/book/`](./emdash2/book/) | Deterministic monograph & overview typesetting and PDF verification pipeline for the `emdash` book | `./scripts/pnpmw run book:check` |
| [`plugins/`](./plugins/emdash/README.md) | Local & cloud Codex/MCP algebra goal-assistant plugins (`emdash` & `emdash-cloud`) | [`EMDASH_SCIENTIFIC_COMPUTING_STRATEGY.md`](./docs/EMDASH_SCIENTIFIC_COMPUTING_STRATEGY.md) |
| [`endash/`](./endash/README.md) | Standalone direct Glued-NbE prover (`v0.4.0`), `566` directed and `24` additional ordinary `.en` files, `44` native `.ts` files (`22,217` directed names), CLI/MCP/Playground, ISO A0 Poster, and 4-volume monograph PDFs | [`endash/README.md`](./endash/README.md), [`endash/FORMAL_TYPE_THEORY.md`](./endash/FORMAL_TYPE_THEORY.md), [`endash/RESEARCH_PAPER.md`](./endash/RESEARCH_PAPER.md) |

---

## Quickstart

### 1. Browser Workbenches (Zero Install)
- **`emdash` Live Reviewer**: Open the [live integrated reviewer](https://hotdocx.github.io/emdash/) to elaborate bounded categorical syntax, inspect explicit Core and reductions, replay paper proof states, and read the `emdash` monograph. The browser workbench is published from `main` by GitHub Pages; it is wholly client-side and does not require a Lambdapi process or other production backend.
- **`endash` Browser Prover & 4-Volume Blueprint**: Open [`endash/playground/index.html`](./endash/playground/index.html) or [`endash/prebuilt/books/index.html`](./endash/prebuilt/books/index.html) directly in any modern browser (or visit <https://hotdocx.github.io/endash/>).

### 2. Local Contributor & CLI Setup (Node `>= 22.13`)

```bash
# Bootstrap workspace dependencies (uses pinned pnpm via Corepack)
./scripts/bootstrap-worktree.sh

# Inspect environment prerequisites & gate matrix
./scripts/emdash dev doctor
./scripts/emdash dev check --explain

# Launch local emdash browser reviewer or terminal walkthrough
./scripts/pnpmw run reviewer:dev
./scripts/pnpmw run demo:external-review

# Focused validation gates
./scripts/pnpmw run check:ts        # Root TypeScript workbench & reviewer contracts
./scripts/pnpmw run kernel:check    # Lambdapi v3.2 formal kernel (requires lambdapi on PATH)
./scripts/pnpmw run book:check      # Authored emdash book & PDF contracts

# Run standalone endash CLI, MCP server, & 4-volume monograph audit
npm --prefix endash run check:module -- stdlib/en/HigherAlgebraShowcase.en --strict-axioms
npm --prefix endash run book:check
npm --prefix endash run check:module -- --ordinary-paths stdlib/ordinary/Native/Degree.en
npm --prefix endash test
```

For contributor workflow, SOPs, and multi-agent handoffs, see [`AGENTS.md`](./AGENTS.md), [`emdash2/AGENTS.md`](./emdash2/AGENTS.md), [`docs/DEVOPS.md`](./docs/DEVOPS.md), and [`docs/AGENT_COLLABORATION.md`](./docs/AGENT_COLLABORATION.md).

---

## Qualification & Mathematical Boundaries

- **`emdash` `v3.2` Workbench Scope**: The current `v3.2` edition is a checked development draft and a working, bounded product—not a finished foundation, complete proof assistant, or claim of global metatheory.
  - The textual surface adapter accepts reviewed mathematical constructions and fails closed outside them.
  - Displayed contexts support arbitrary finite depth in the canonical ordered sibling/Sigma normal form (including displayed-functorial and displayed-natural witnesses), together with qualified depth-generic finite Hom-category recursion. Arbitrary dependency or variance DAGs, general mixed introduction/curry, exchange across dependency, and unrestricted displayed coherence remain open; see [`EMDASH_FOUNDATIONS_MAIN_HANDOFF.md`](./docs/EMDASH_FOUNDATIONS_MAIN_HANDOFF.md) and [`EMDASH_FOUNDATIONS.md`](./emdash2/reports/EMDASH_FOUNDATIONS.md).
  - Historical TypeScript feasibility-prototype mechanisms retained in repository history are documented in [`TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md`](./docs/TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md) and are not an authority over `v3.2`.
- **Endash 0.4.0** checks 22,217 directed names across built-ins, library modules and showcases. The ordinary classifier uses two trusted telescope paths and transport laws of univalence strength. The [release notes](https://github.com/hotdocx/endash/releases/tag/v0.4.0) describe the paired-coercion limitation, the incremental build, the prior book audit and the omitted kernel regression. Volume 0 distinguishes a directed comparison from a categorical equivalence and an equivalence of types in its Yoneda proofs. Volume III corrects the interpretation of truncated spheres using the winding number of a doubled loop. The [formal presentation](./endash/FORMAL_TYPE_THEORY.md) and [research paper](./endash/RESEARCH_PAPER.md) distinguish checked proofs from open metatheory and the analytic assumptions of Volume II.

---

## Related Projects

- [`hotdocx/endash`](https://github.com/hotdocx/endash) — Standalone public distribution of the `endash` prover, plain-source `.en`/`.ts` standard libraries, and 4-volume monograph (`@hotdocx/endash-kernel` & `@hotdocx/endash-stdlib`).
- [Arrowgram](https://github.com/hotdocx/arrowgram/) — Commutative diagrams and structured mathematical documents.
- [Hotdocx / One Big Math](https://hotdocx.github.io/) — Browser mathematical publishing, live `.en` challenge verification, and research workspaces.
- [LastRevision.pro](https://LastRevision.pro/) — Hosted AI scientific workspaces and automation.
