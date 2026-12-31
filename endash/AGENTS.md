# `endash` — AI Agent Authoring & Verification Guide (`AGENTS.md`)

This repository provides everything an AI/LLM agent needs to author, inspect, refactor, and machine-verify `.en` formalizations and monograph chapters over `endash` without requiring internal kernel `.ts` source files.

## 1. Repository Layout

- `prebuilt/endash-cli.cjs` — Standalone Node.js CLI (`check`, `goals`, `axioms`, `eval`, `cas`, `tags`, `pkg build`, `book check|build|query`, `compare-challenge`, `stdlib`).
- `prebuilt/endash-mcp.cjs` — Zero-dependency JSON-RPC 2.0 STDIO Model Context Protocol (MCP) server exposing 8 agentic tools (`endash_check_module`, `endash_goals_at`, `endash_run_tactic_probe`, `endash_cas_certify`, `endash_list_stdlib`, `endash_query_tags`, `endash_verify_challenge`, `endash_query_book`).
- `prebuilt/types/` — Full TypeScript `.d.ts` interface definitions for programmatic AST/elaborator/CAS usage and native library inspection.
- `stdlib/en/` — **566 plain-source `.en` files** (`554` library modules across `AlgebraicGeometry/`, `CategoryTheory/`, `Combinatorics/`, `Computability/`, `GroupTheory/`, `HigherAlgebra/`, `HigherCategory/`, `Paths/`, `Yoneda/`, `Realizability/` + `12` `*Showcase.en` files). Read these directly with `rg` / `read_file` for idiomatic `.en` patterns!
- `stdlib/ordinary/` holds the separate ordinary sources. `Paths.Data` here starts at `Init.Ordinary`. Use the default `stdlib/en/` tree for directed work.
- `stdlib/ts/` — **44 plain-source `.ts` files** implementing all `22` built-in standard library modules (`Init.Prelude`, `Init.Nat`, `Init.Data.List`, `HoTT.Circle`, `HoTT.Groupoidify`, `HoTT.Spectra`, `Cat.*`, `Topos.Sheaf`, `Algebra.*`).
- `books/` — Source Markdown, `evidence.json`, and literature catalogs for Volumes `0`, `I`, `II`, and `III`, plus rendered PDFs in `books/pdf/`.
- `LANGUAGE_AND_TOOLING_GUIDE.md`, `SPECIFICATION.md`, & `RESEARCH_PAPER.md` — Complete `.en` grammar, tactic catalog, attribute syntax, type-theoretic rules, and research article.

A strict check requires a completed proof, including all imports.
Inspect the `assumptions` field and the reported status. Goal state
inspection is for editing. The release manifest records the exact
version, build mode, source digest and two checker inputs. Use
`prebuilt/measurements.json` for the populations counted by that build.

Use `A ≃ B` for a map with contractible fibres. Use `A ≃ᵢ B` for
inverse data with two chosen homotopies. The ordinary higher action is
in `HigherCategory.TransforAction` and the unary interface is in
`HigherCategory.LocalAction`. For a matrix, `cas_basis_change` supplies
the five basis equations. The CLI Smith check adds the diagonal,
normalization, rank and divisibility conditions.

Use `fun^m` for the movement of a scoped expression and `onMovement`
for an existing map. `HigherCategory.ContextualMovement` gives examples
of signed binders. `HigherCategory.DependentHom` starts at `Homd.root`
and retains the maps left at each argument. `HigherCategory.HomLadder`
builds the two projections by ordinary Hom on signed contexts.
`HigherCategory.IncomingSimplices` retains the changing cells over
all earlier faces. For a moving tetrahedron see
`HigherCategory.MovementGeometry`. Check the type of a movement
with `#movement` before trying to fill a directed comparison.

Use `fun^w` to introduce a weak map when the body has directed
action. For a changing diagram, keep the input in the correct
mapping category. The example in the [guide](./LANGUAGE_AND_TOOLING_GUIDE.md#coherent-evaluation)
tests both universe orders. Choose `WCoherent` for an intrinsically
coherent transformation. To test a given lax cell, start with
`Yoneda.ActualNat`. A proof that a comparison can be reversed
does not select the reverse for a computation.

For the indexed truncation convention see `HigherCategory.TruncatedTypes`.
Index zero gives propositions and index one gives sets. In
`Realizability.ClassifierObstruction` use `TruncatedSphere`
for the truncation of the iterated suspension of Bool. At height
one a doubled loop distinguishes this type from a delooping of
the two-element group.

For ordinary path induction use
`node prebuilt/endash-cli.cjs check --ordinary-paths stdlib/ordinary/Native/Degree.en`.
The [ordinary examples](./LANGUAGE_AND_TOOLING_GUIDE.md#ordinary-path-induction)
also run by module name. Only `check`, `axioms` and `eval` accept this
option. Keep `--allow-axioms` off. Report the two trusted telescope paths
and their transport laws alongside an empty declared-axiom list.

## 2. Recommended Agent Loop for Authoring `.en` Proofs

1. **Discover existing theorems & definitions first** (never duplicate what is already proved):
   ```bash
   node prebuilt/endash-cli.cjs stdlib
   node prebuilt/endash-cli.cjs tags <keyword>
   node prebuilt/endash-cli.cjs book query "<topic>"
   ```
   Or grep `stdlib/en/` and `stdlib/ts/` directly.
2. **Draft `.en` definitions and theorems incrementally** (`--strict-axioms` rejects `sorry` and postulated `axiom`s):
   ```bash
   npm run --silent check:module -- path/to/MyModule.en --strict-axioms --json
   ```
3. **Inspect live tactic goal states at cursor `line:col`** (1-based):
   ```bash
   node prebuilt/endash-cli.cjs goals path/to/MyModule.en 42:5 --json
   ```
4. **Control unfolding on deep algebraic definitions**:
   - Mark complex definitions with `@[simpl_nomatch]` or `@[semireducible]` when `simp` should only reduce constructor applications.
   - Use `#probe <expr>`, `#probe -[f, g] <expr>`, or `#probe only [f] <expr>` (and tactics `cbn`, `dsimp`, `unfold`) to inspect normal forms without exponential expansion.
5. **Verify challenge solutions against frozen targets** (enforcing anti-vacuity, zero axioms, and statement equivalence):
   ```bash
   node prebuilt/endash-cli.cjs compare-challenge target.en solution.en --json
   ```

## 3. Core Soundness Rules to Respect in `.en` Code

- **Zero Axioms**: Final theorems must pass `endash axioms <file.en> <thm>` with `[]` (`0` axioms, `0` `sorry`).
- **Proof/Data Separation (`THEOREM_DATA_PROJECTION`)**: Put data-carrying constructions (`Pkg`, structures whose fields are projected in definitions) in `def`, and propositional/equational claims in `theorem`. Never project runtime data out of a `theorem` inside a `def`.
- **Non-Vacuity (`DISCARDED_PROOF_ARGUMENT` / `VACUOUS_HYPOTHESIS`)**: Do not quantify over uninhabited `Empty` hypotheses or local structures lacking an inhabitance witness, and do not add unused hypotheses solely to discharge goals trivially.
- **`StrictCat` vs. `GrayCat` & Variance**: Respect comma `,` (Cartesian) vs. semicolon `;` (ordered/Gray) context rules; `Core_incl(C) : Path(Obj C) -> C` is one-way unless `IsDiscreteCat(C)` is supplied.
