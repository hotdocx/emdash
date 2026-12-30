<a id="how-to-read"></a>

# How To Read Volume III

Each chapter pairs mathematical exposition with checked literate `.en` blocks and `<!-- evidence:... -->` anchors:

- **Cross-Reference Pills**:
  - `@hct[...]` links to the section/theorem coordinates of *Higher
    Computability Theory* ([Sheridan 2026](#ref-sheridan-hct));
  - `@eff[...]` links to corresponding Lean 4 declarations in
    `uzum4ke/EffectiveTopos` ([Sheridan EffectiveTopos](#ref-effective-topos));
  - `@vol0[...]`, `@vol1[...]`, and `@vol2[...]` link downward to earlier
    volumes of *Functorial Type Theory*.
- **LCF Computability Tactics**: Proofs using `by cas_pca`, `by cas_trace`, or
  `by cas_realizer` run untrusted combinatory, transducer, or dovetailed search
  algorithms in `src/cas/computability_realizability.ts` and synthesize explicit
  `(fuel, refl)` or `(realizer, (fuel, refl))` Core proof terms re-checked by
  the frozen kernel with `0` axioms.
- **Negative Soundness Controls**: Blocks marked ```` ```en invalid ```` are
  verified to *fail* elaboration or kernel checking, guarding against Kraus's
  paradox, forged halting witnesses, and invalid oracle assumptions.

## Which Observations Are Available?

Follow a computation through the following cases.

* In Chapters 1–5 a schedule, a natural-number clock and a return
  trace have different roles. Each completed trace has a finite
  length. Agreement on a dialogue tree concerns the answers actually
  queried. Its induction principle is well-founded even when a reply
  type carries paths.
* In Chapters 6–9 a program is data. Evaluation takes a budget.
  A semantic fixed point equates the specified observations. Equality
  of the underlying pieces of syntax would be a stronger demand.
* In Chapters 10–14 a tracked map retains the prescribed evidence of
  computation. A propositional truncation hides the choice of tracker.
  A quotient of a partial equivalence relation is a set. These two
  operations have different elimination rules.
* In Chapters 15–18 transport can depend on a loop code. Classifying
  the underlying points alone can lose precisely that variation.
  The final zero-test obstruction concerns a uniform program on the
  schedules of the universal machine. The matrix example states its
  own checked equations.
