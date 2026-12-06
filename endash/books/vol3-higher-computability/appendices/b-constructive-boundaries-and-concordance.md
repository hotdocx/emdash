<a id="appendix-concordance"></a>

# Appendix B. Three-Level Architecture, Constructive Boundaries, and Source Concordance

Volume III maintains a strict **three-level type-theoretic discipline** across all
eighteen chapters and all nine `Computability.*` and `Realizability.*` `.en` modules:

1. **Level M — Constructive, Choice-Free Metatheory (`0` Axioms):**
   Every theorem in `endash` is verified by `check.ts` with `printAxioms === []`
   (`0` `Classical.choice`, `0` `LEM`, `0` `propext`). Unbounded partiality uses
   Kraus–Escardó bounded minimization (`Computability.CanonicalHit` $\simeq$
   `Computability.Halts`), eliminating classical $\mu$-operators while preserving
   Markov-free diagonal refutations (`Computability.computable_halting_decider_obstruction`,
   `Computability.rice_semantic_decider_obstruction`,
   `Realizability.no_extensional_index_selector`, and
   `Realizability.effective_real_zero_test_obstruction`).
2. **Level S — Synthetic Functorial & Homotopical Object Theory (`v2.1.0`):**
   Directed clocks (`WalkingEnd`), causal transducers (`Computability.Mealy`),
   temporal presheaves (`Computability.TempStage`, `Computability.Later`),
   Martin-Löf well-founded instruction trees (`Computability.CodeVal` via `WType`),
   and `Nat`-indexed HoTT truncations (`Trunc d`, `PropTrunc`, `SetQuot`,
   `Computability.KZ2Space`, `Realizability.KC2Space`) replace external set-theoretic
   Gödel numberings and simplicial encodings.
3. **Level I — Internal Realizability vs. Ambient Univalence (`NC` Separation):**
   Rather than asserting Church's Thesis as an inconsistent global axiom on `Grpd 0`
   (refuted for single-realizer Boolean families by
   `Realizability.native_boolean_univalence_obstruction`), `endash` proves
   `Realizability.internal_church_thesis`, `Realizability.eff_internal_lem_refuted`,
   `Realizability.synthetic_post_theorem`, and `Realizability.trackedBoolTransport_correct`
   as `0`-axiom theorems *inside* the constructed realizability categories and toposes,
   and isolates Bauer's (2015) intuitionistic consistency boundary in Chapter 17 via
   both `Realizability.classifier_obstruction_localized` and
   `Realizability.classifier_obstruction_unconditional`.
