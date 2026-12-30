<a id="edition-notice"></a>

## Volume III — `endash` Synthetic & Higher Computability Theory (`1.0.0-endash`)

This monograph is **Volume III** of the machine-checked `endash` series, building
on **Volume 0** (*Functorial Type Theory: Univalent Foundations for Mathematics*,
@vol0[edition-notice]), **Volume I** (*Synthetic & Computational Higher Algebra*,
@vol1[edition-notice]), and **Volume II** (*Synthetic & Computational Algebraic
Geometry*, @vol2[edition-notice]).

**Foundations review, 29 December 2026.** Which data must a
computation return? A clock can retain a directed transition,
a completed run can return a witness and a truncation can
record only the existence of such a witness. This distinction
organizes the four parts of the book.

- **Constructive Partiality & State Machines (Part I)**: Rosolini semidecidable
  dominances backed by `v2.1.0` propositional truncation `PropTrunc`
  (@vol0[chapter-7], @hct[1.2], @eff[EffectiveTopos.Dominance.Rosolini]),
  directed Mealy transducers (@hct[2.1]), zipper-localized read-controlled
  bilateral tapes (@hct[3.2]), traced first-return feedback loops (@hct[4.2]),
  and space-branching `WType` dialogue trees (@vol0[chapter-5], @hct[5.3]).
- **Universal Computation, Recursion, & Higher PCAs (Part II)**: Gödel/Cantor
  pairing and step-indexed universal interpreters (@hct[6.2]), Kleene normal
  form and parametric higher $s$-$m$-$n$ currying (@hct[7.3]), intuitionistic
  diagonal undecidability of halting and Rice's theorem (@hct[8.2]), Kleene's
  second recursion theorem (@hct[9.2]), and untruncated $\infty$-groupoid
  partial combinatory algebras (@hct[10.3]).
- **Higher Assemblies, Directed Turing Categories, & Hyland's Effective Topos
  (Part III)**: Higher assemblies and modest spaces (@hct[11.2]), Cockett–Hofstra
  factorization and directed clock iteration (@hct[11.4]), the
  realizability predicates and `SetQuot` carriers of partial equivalence relations
  (@hct[12.3], @eff[EffectiveTopos.Realizability.Eff]), and Lawvere–Tierney
  modalities / Post's theorem (@hct[13.2]).
- **Univalence Obstructions, Internal Church's Thesis, & Effective Analysis
  (Part IV)**: Tracked Boolean univalence vs. untracked excluded middle
  (@hct[14.2]), internal Church's Thesis with LCF `by cas_realizer` witness
  extraction (@hct[15.2]), loop probes and two obstructions to coding families (@hct[thm:full-no-classifier]), and effective
  Cauchy reals, Specker sequences, and tracked chain homology (@hct[16.3]).

<!-- evidence:HCT-SERIES-FOUNDATION -->

> **Formal status — checked.** Evidence `HCT-SERIES-FOUNDATION` verifies the
> truncation and tree operations introduced in `v2.1.0` in `Init.Prelude` (`PropTrunc.empty_elim`,
> `WType.rec`, `SetQuot.sound`) and LCF computability tactics (`cas_pca`,
> `cas_trace`, `cas_realizer`) with `0` axioms.
