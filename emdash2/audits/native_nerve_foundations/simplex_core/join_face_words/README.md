# Whole native/geometric simplex face-word comparison

Status: qualified non-library whole coefficient comparison for every nonempty public simplex face code, 2026-11-13; indexed and integration obligations remain.
Parent: [vertex and first-face comparison](../join_vertex_coherence/README.md).

This continuation compares the existing independent geometric face maps with
the original native coefficient maps for every nonempty indexed face word.
Neither family of maps is redefined through the comparison. The original
whole encoders, terminal source encoding and public vertex order remain.

Write e_n : N_n → G_(S_n) for the qualified encoder coefficient. The target is

```text
restriction(shape(f)) ∘ e_n = e_p ∘ native_face(f)

f : FaceCode(p+1,n+1).
```

This is a whole coefficient equality, before evaluating at a category C.
The proof follows the existing indexed word grammar:

- vertex: the all-dimensional first-vertex comparison and existing zero-word
  elimination;
- skip: paste the preceding comparison with the first-face comparison, using
  contravariant restriction composition;
- keep: use the parent generic join shape coherence and Step action, with
  explicit proof congruence for the independently chosen walking base maps.

The existing word reversal transfers the result to public codes. Equality
premises occur only in proof producers; no encoder, native datum or face map
receives a supplied comparison. No new core coherence field, primitive
operational map, rewrite rule or unification rule is proposed in this slice.
The selected generic walking/join coherence remains the parent's assumption
boundary. Augmentation, whole index-Hom/family assembly, required degeneracies
and production integration are separate remaining obligations.

## Restriction dependency

The direct identity proof passes. The first direct composition-reflexivity
attempt fails after 185.763s at the nested postcomposition action:
`20261113T193925Z-c50a7e7575d64b8eb3a3129d8cda8e38`.
Its exact [source](restriction_before.lpfragment) is preserved.

The revised proof explicitly follows the existing construction: projected
Hom precomposition, Cartesian prewhiskering, Even duality on its mapping
category, and Cartesian postwhiskering. A generic strict-functor proof
transfers each preceding composition equality through the next action.
This changes no operational owner or computation rule. The 64-input
restriction scope passes in 187.605s, at 450s/2GiB:
`20261113T194729Z-d49e8369bb7147a08bce3266165d79da`.

## Complete word qualification

The **195-input word qualification passes in 380.627s / 1,378,080 KiB**:
`20261113T195133Z-f95d2a9a983f48de8f1e3ed79aedce19`.
It imports the parent first and retains all 178 parent inputs byte-for-byte.
The original Ω higher-data readback remains, and both changed-vertex controls
fail at their intended comparisons. The selected whole encoder's component
remains the previous `native_join_simplex_encode C n`; the proof does not
replace either family of face maps.

The parent import takes 380.17s. The new restriction/pasting/word proofs and
controls finish in less than one second afterward; none of their individual
commands exceeds the 0.5s timing threshold. The 1200s/2GiB profile carries
forward the parent's measured cumulative import headroom. Normal defaults,
subject reduction, warnings, serial execution, file limits and no-swap
safeguards remain unchanged.

The [warning review](warning_review.json) matches the parent exactly:
2,911 critical-pair reports and 181 replaceable patterns, with unchanged
families, heads and locations and no parser issues. No new rewrite or
unification rule is introduced. This is execution/interaction evidence,
not a consistency or confluence certificate.

## Replay and remaining scope

The [metadata](verification.json) pins the emitted dependencies, actual
checker, resource profiles, receipts and source fragments. The
[replayer](replay.py) reconstructs the exact selected and failed sources:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_face_words/replay.py --mode word-qualification
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_face_words/replay.py --mode restriction
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_face_words/replay.py --mode before-restriction
```

`--assemble-only` checks exact snapshots without repeating the Lambdapi run.
The `before-restriction` mode deliberately reproduces the failed direct
reflexivity strategy. Proof arguments remain confined to proof constructors;
no runtime map receives an equation or comparison witness.

Next evaluate the whole coefficient comparison on the actual index Hom maps,
qualify geometric coherence and assemble the common-index families and
inverse package. Empty augmentation, required degeneracies and production /
frontend integration remain required. This audit does not claim the full
simplicial nerve equivalence, and changes no production source or registry.
