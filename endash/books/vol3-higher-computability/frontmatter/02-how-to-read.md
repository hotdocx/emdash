<a id="how-to-read"></a>

# How To Read Volume III

Each chapter pairs mathematical exposition with machine-checked literate
```` ```en ```` blocks and `<!-- evidence:... -->` anchors:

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
