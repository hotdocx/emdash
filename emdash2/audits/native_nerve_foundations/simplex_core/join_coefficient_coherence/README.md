# Whole coefficient coherence for terminal-join branches

Date: 2026-11-13
Status: qualified non-library whole coefficient first-face laws at join-successor levels; keep/vertex/indexed obligations open
Parent: [native right-branch/deletion comparison](../join_native_deletion/README.md)
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## Exact boundary and core refinement

Let F₀ = Cart(Cat_cart,Cat_cart), G_S the existing oplax-diagram coefficient,
and Step the existing negative-total coefficient operator. The
[right-branch type](right_type.lpfragment) is an equality of actual arrows
in F₀:

```text
restriction_(join_snd) ∘ realize_S = drop_(G_S)
  : Step(G_S) → G_S.
```

The [independent component proof](right_component.lpfragment) evaluates the
two coefficient maps at C and uses the previously derived whole native
deletion equation. This retains complete functors on the native data;
it is not an object-only observation. The [baseline](right_baseline.lpfragment)
also verifies that reflexivity does not already supply the whole coefficient
equation. That negative assertion concerns the proof strategy, not the
mathematical validity of the equation.

This 160-input baseline passes in 351.413s / 1,015,504 KiB at 900s/2GiB;
`20261113T161234Z-68c032fd54c7480ca6b4a600f28be9fe`.
An earlier run lacked the whole restriction import and was stopped after
verifying the owned process. Its exit-143 receipt is authoring history,
not mathematical evidence:
`20261113T160256Z-b5890963c5d74bae8508bc2bcd01b5ae`.

The [core refinement](right_core.lpfragment) explicitly supplies the generic
right-branch coherence in F₀. The previously selected terminal-join core
formally supplied the inverse laws; this branch field was missing. It is
declared coherent universal-construction structure, not a theorem inferred
from component equality, and not a general StrictTransfor extensionality
principle. It keeps the original realizer, restriction and native deletion.
No runtime rule, unification rule or operational map changes in this slice.

## Derived first-face comparison

The [conditional proof](first_face_conditional.lpfragment) takes only that
generic core field as a proof premise. Existing Step/drop naturality gives
the comparison at every join-successor level:

```text
restriction_(tail_n) ∘ e⁺_(n+1) = e⁺_n ∘ drop_(N⁺_n).
```

Here e⁺_n encodes native dimension n+1. Thus this statement covers dimensions
2 and above; it does not silently include the walking-arrow-to-vertex case.
The actual encoders and face maps take no proof argument.

[Component evaluation](first_face_component.lpfragment) gives equality of
the corresponding whole functors at arbitrary C. The
[selected proof](first_face.lpfragment) uses the explicit core field and
also maps the coefficient equation through another Step. This is a concrete
consumer of the whole coefficient law, unavailable from an isolated
fixed-C equality. A negative control distinguishes the triangle's first
deletion from its lifted target/long edge.

The 176-input qualification passes in **369.912s / 1,309,184 KiB**, at
900s/2GiB; `20261113T162705Z-b37d50c942c749aba4e31d5a87a8dfa2`.
The first-face law is derived relative to the stated core refinement;
the refinement itself is assumed. The wrong triangle-face assertion fails
at the intended comparison between the deletion and lifted-target maps,
with both maps retaining the same whole coefficient source and target.

## Qualification and replay

The fresh scope checks every new definition and consumer, including the
conditional proof before using the new core field. It retains the original
native `λ C c y z u v p q alpha beta A Omega, Omega` readback. Subject
reduction, warnings, serial execution, the file cap, no swap and
`o=20,v=1024` remain enabled. No resource default or named profile changes.

All 199 source inputs of the parent are byte-identical. Of these, 167 also
occur in the fresh 176-input scope; nine inputs are new. The prior 199-input
coupled evidence is carried forward rather than rerunning that aggregate
for this additive proof-only extension. This is not a claim that a new
combined aggregate was executed.

The [warning review](warning_review.json) retains the parent's categories,
families, term heads and structural overlap shapes: 2,911 critical-pair
reports and 181 replaceable patterns, with no parser issue. Ten inherited
overlap instances change reporting owner under the import order, producing
a net location-count movement of eight. Their rules are unchanged; this
does not certify global confluence. The first baseline import accounts for
350.88s, and the later core-interface import takes 18.49s; the new proof and
observation commands themselves remain below the 0.5s reporting threshold.

[Verification](verification.json) pins exact source and checker snapshots.
The [replayer](replay.py) verifies every unchanged parent source after adding
the new programs and before checking the selected scope.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_coefficient_coherence/replay.py --mode component-baseline
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_coefficient_coherence/replay.py --mode first-face
```

`--assemble-only` verifies exact replay inputs without another checker run.

## Required continuation

The [keep-face type](keep_type.lpfragment) records the next exact generic
shape-coherence obligation:

```text
restriction_(id₁⋆j) ∘ realize_P
  = realize_S ∘ Step(restriction_j),  j : S → P.
```

It has no supplied inhabitant here. The zero/vertex coefficient boundary,
keep-face compatibility, all-word comparison, augmentation, indexed assembly,
required degeneracies and production/frontend/final integration remain open.
Neither this interface nor the first-face calculation is labeled a complete
simplicial nerve equivalence.
