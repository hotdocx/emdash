# Empty augmentation of the native/geometric simplex comparison

Status: qualified non-library empty augmentation, 2026-11-13; whole family/inverse assembly remains.
Parent: [whole nonempty index-Hom comparison](../join_index_homs/README.md).

## Empty shape and actual maps

The empty geometric shape is the existing `Path_cat Empty_grpd` presentation.
Its canonical diagram in C is OddDual applied to the existing path-lift of
empty elimination. It does not choose an object of C or identify the encoded
odd-dual empty category with its original presentation.

For arbitrary parameter K, whole mixed exchange sends

```text
F,G : K → Functor_oplax(empty,C)
```

to functors `empty → Functor_cat(K,C)`. The existing reviewed reconstruction
contract for discrete Path sources, with the derived set evidence for Empty,
identifies those exchanged functors. The existing whole exchange inverse
reflects the resulting equality back to F=G. Thus this is whole-functor
uniqueness, not only a comparison of diagram objects. No new eta or empty
mapping-category contract is assumed.

The actual empty-level maps are

```text
encode_empty : Terminal → Functor_oplax(empty,C)
decode_empty : Functor_oplax(empty,C) → Terminal.
```

They use the canonical empty diagram and existing terminal functor. Their
whole beta/eta paths use the above uniqueness theorem and the already
qualified terminal-valued comparison. The inverse package retains those
actual maps. The two source-profile/non-inhabitation controls distinguish
this from a theorem about nonempty diagrams or a choice of object in C.

## Extension over vertex counts

Native augmented length zero is Terminal; geometric augmented length zero
is the actual oplax empty-diagram category. At `succ(n)`, both levels and the
encoder/decoder recover their original dimension-n definitions.

The independent face extensions use existing Nat and face-code elimination:

- positive source and target vertex counts recover the old native/geometric
  face functions and complete index-Hom maps;
- the empty-to-empty index identity acts by identity;
- an index map from empty to a nonempty shape gives the native terminal map
  and geometric precomposition by the canonical empty-shape functor;
- a nonempty-to-empty face code is eliminated using the existing raw-code
  impossibility theorem.

Both inverse laws, encoder/decoder compatibility, face identity/composition
and the complete Hom comparisons are extended by those cases. The empty
codomain cases use whole uniqueness; positive cases use the parent theorems.
Equation premises occur only in proof producers. No operational map carries
a path argument or an externally supplied comparison cell.

This supplies the empty boundary needed for later family assembly over the
existing full augmented index. It does not yet declare those whole families,
their whole inverse package, degeneracies or production integration.

## Qualification record

The initial empty-diagram check passed the whole beta/eta declarations and
then stopped at a missing explicit import of `iso_evidence_intro`:
`20261113T203332Z-ab534232005f4753955c358d99c9d8fe`, 247.014s.
The exact [before source](empty_diagrams_before.lpfragment) is retained.
The correction imports its existing owner, with no change to the proof or
computation. The complete **217-input extension passes in 391.847s / 1,367,432 KiB**:
`20261113T204452Z-cb192a2290374a679be6e8a408dd0914`.
It retains all 210 parent inputs byte-for-byte, the original Ω readback,
positive-length whole-Hom recovery, actual inverse projections and the new
empty-shape controls. Both native and geometric identities/composition and
both complete augmented Hom comparisons check at arbitrary vertex counts.

The parent import accounts for 391.49s. The new empty/augmentation proofs and
controls finish in less than one second afterward; no new individual command
exceeds the 0.5s timing threshold. The existing 1200s/2GiB profile retains
subject reduction, warnings, serial execution, file limits and no-swap
containment. Defaults and tooling are unchanged.

The [warning review](warning_review.json) matches the parent exactly:
2,911 critical-pair reports and 181 replaceable patterns, including unchanged
families, heads and locations and no parser issue. No literal duality collapse,
runtime/unification rule or model/eta contract was added. This does not
certify global confluence or a complete semantic model.

[Verification](verification.json) pins the exact parent, source snapshots,
checker, resource profiles and receipts. The [replayer](replay.py) preserves
the failed missing-import attempt as well as the qualified complete extension:

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/empty_augmentation/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/empty_augmentation/replay.py
python3 emdash2/audits/native_nerve_foundations/simplex_core/empty_augmentation/replay.py --mode before-empty-import
```

The `before-empty-import` mode intentionally fails at its recorded missing
symbol. Before whole family assembly, combine the public-code composition
laws with the existing public/index-composition comparison. Then qualify the
whole family owners and strict comparison/inverse package, preserving the
actual face maps and level inverses. Degeneracies and production/frontend
integration remain required. No production source or registry changes here.
