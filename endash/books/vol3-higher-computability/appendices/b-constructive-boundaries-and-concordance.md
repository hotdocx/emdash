<a id="appendix-concordance"></a>

# Appendix B. Three-Level Architecture, Constructive Boundaries, and Source Concordance

Volume III maintains a strict **three-level type-theoretic discipline** across all
eighteen chapters and the `Computability.*` and `Realizability.*` `.en` modules:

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
   `Computability.KZ2Space`, `Realizability.TruncatedSphere`) replace external set-theoretic
   Gödel numberings and simplicial encodings.
3. **Internal realizability.** For a morphism of the natural
   numbers assembly, `Realizability.internal_church_thesis`
   gives mere existence of a program computing its underlying
   function. Compare `Realizability.eff_internal_lem_refuted`
   and `Realizability.synthetic_post_theorem` with their own
   hypotheses. `Realizability.trackedBoolTransport_correct`
   keeps the loop code. `Realizability.native_boolean_univalence_obstruction`
   uses a common name that loses the distinction. Chapter 17
   separates `Realizability.classifier_obstruction_localized`,
   which assumes an anti-injection principle, from the diagonal
   requirement refuted by `Realizability.classifier_obstruction_unconditional`.
