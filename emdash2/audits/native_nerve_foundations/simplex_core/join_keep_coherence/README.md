# Terminal-join shape coherence and the recursive keep case

Date: 2026-11-13
Status: qualified non-library shape coherence and recursive keep comparison; vertex/all-word/indexed obligations open
Parent: [whole coefficient first-face comparison](../join_coefficient_coherence/README.md)
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## Independent native and geometric actions

For a strict shape map j : S → P, the existing native map
`native_negative_shape_reindex(C,j)` acts on the independent negative total
of diagrams in PathOut_C(x). [Negative fibre naturality](negative_fibre.lpfragment)
derives whole base preservation and fibre naturality for any admitted
Cartesian family map from the existing Sigma-introduction naturality and
total-duality composition.

[Native restriction](native_restriction.lpfragment) specializes these laws:

```text
apex_S ∘ native_restrict_j = apex_P

native_restrict_j ∘ fibre_inclusion_(P,x)
  = fibre_inclusion_(S,x) ∘ oplax_precomposition_j.
```

The second equation is between complete functors from the whole diagram
category at x. It retains arrows and higher cells of those diagrams, rather
than checking only diagram objects. The family map is the existing Cartesian
prewhiskering of the actual shape-reindexing transformation by PathOut; the
readable alias adds no data or computation rule.

The [geometric checks](geometric_branches.lpfragment) independently read both
whole branches and the entire internally natural cross datum of the existing
`join_map_func(id₁,j)`. They retain the actual j and reject replacing it by
another functor. No join shape, native total, restriction map or realizer is
defined through the desired comparison.

The 125-input independent scope passes in 267.167s / 956,192 KiB;
`20261113T174223Z-2eb8442421514aeaa6a722b99936cbf1`.
Its first attempt reached the whole fibre comparison but failed because a
proof call omitted the explicit x argument. The corrected call preserves
the same mathematics; the failed receipt is
`20261113T173106Z-c4f394ad27d446d69dd927d294ed4685`.

## Explicit coherent core field

The [baseline](baseline.lpfragment) checks the independent actions and the
absence of a reflexivity proof for the whole coefficient square before the
new field is supplied. The [core refinement](core.lpfragment) states:

```text
restriction_(id₁⋆j) ∘ realize_P
  = realize_S ∘ Step(restriction_j).
```

This is an explicit shape-naturality field of the selected coherent
terminal-join/coslice universal construction. It is not inferred by
extensionality from the preceding projections. It applies to arbitrary
strict shape functors and is whole in the coefficient C. No action on lax
transformations between shape maps, broad binary-join theory, or
dimension-specific nerve equation is asserted.

## Derived recursive keep comparison

The [conditional algebra](keep_conditional.lpfragment) starts with whole
coefficient maps U : H → G_P, V : J → G_S and W : H → J and a proved
comparison `restriction_j ∘ U = V ∘ W`. Generic Step functoriality and the
core field derive

```text
restriction_(id₁⋆j) ∘ (realize_P ∘ Step(U))
  = (realize_S ∘ Step(V)) ∘ Step(W).
```

This is the recursive keep step needed by the all-word induction. Its
equation arguments belong only to a proof producer; none is a parameter of
an operational encoder, face map or reindexing function.

[Component evaluation](keep_component.lpfragment) reads the whole core square
as equality of the actual complete functors at C. The
[selected proofs](selected.lpfragment) use the explicit core field and retain
a control against substituting another shape map on the native side.
Their 156-input qualification passes in 717.446s / 1,302,336 KiB at
900s/2GiB; `20261113T175303Z-975ddf6a8b2b4775872a2711045da35c`.
The independent scope is checked first, followed by the conditional algebra,
the no-reflexivity baseline and the selected core field. The native Ω
readback remains. This does not claim that the independent projection checks
alone prove the whole keep square.

## Validation and interaction review

No existing source, operational map, rewrite or unification rule changes in
this slice. All 176 parent source inputs are byte-identical; 146 occur in the
fresh qualification, alongside ten new inputs. The warning inventory has
twelve more inherited critical-pair reports in that import order. This
specific interaction concern motivated the combined scope rather than an
aggregate rerun for reassurance.

The **187-input combined scope passes in 614.749s / 1,315,408 KiB**, at the
existing 1200s/2GiB profile;
`20261113T181044Z-ec24d26741ca4637947c5102494caeaa`. It loads the parent in its
established order and preserves all 176 parent inputs byte-for-byte. The
[warning inventory](warning_review.json) then matches the parent exactly,
including categories, families, heads and locations: 2,911 critical pairs,
181 replaceable patterns, no parser issue. The twelve extra reports are thus
an import-order effect, not removed or suppressed warnings. This does not
certify global confluence.

The native `λ C c y z u v p q alpha beta A Omega, Omega` readback and the
changed-shape-map control pass in the combined scope. Its parent import takes
613.46s; the new proofs and observations finish in about one second afterward.
The focused keep run's slow commands were also imports, with no new proof
command above the 0.5s reporting threshold. Time variability is recorded
without attributing it to host load or changing permanent tooling.

All runs retain subject reduction, warnings, serial execution, the file cap,
no-swap containment and explicit `o=20,v=1024`. [Verification](verification.json)
records exact dependency snapshots, resource settings and immutable receipts;
the [replayer](replay.py) reconstructs them from the pinned parent.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_keep_coherence/replay.py --mode independent
python3 emdash2/audits/native_nerve_foundations/simplex_core/join_keep_coherence/replay.py --mode keep-integration
```

`--assemble-only` verifies exact sources without repeating the check. The
ordinary qualification remains replayable with its original warning context.

## Remaining scope

The walking-arrow/vertex coefficient boundary, full all-word comparison,
augmentation, indexed assembly, required degeneracies and later
production/frontend/final integration remain open. The present construction
is non-library audit code, not production promotion or a completed nerve
equivalence.

The vertex continuation must retain the original zero encoder and the actual
encoded terminal source in `geometric_zero.lpfragment`; it must not silently
identify `OddDual_cat Terminal_cat` with `Terminal_cat`.
