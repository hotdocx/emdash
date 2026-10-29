# Whole join cone observation

Date: 2026-10-29
Status: qualified isolated canonical/evaluated whole cones and typed higher-cell readback; negative-Sigma packaging and full reverse map remain open
Owner: [native core outline](../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Predecessor: [recursive join encoder](../join_recursive/README.md)

The reverse construction starts from the actual join cross transformation,
not from JoinMapObjectData, an assumed inverse or a supplied boundary proof.

## Derived fixed-source family comparison

The [generic proof](fixed_source_proof.lpfragment) derives

```text
pullback(Prof_reindex(Unit_prof(C),F,G), b ↦ (a,b))
  ≐ Hom_C(F[a],G[−]).
```

It uses the existing whole Cartesian curry/represented-Hom comparison,
evaluates at a, then uses the ordinary composition/pullback view. The proof
passes on the unchanged production core (3 inputs, 37.105s / 168,676 KiB;
receipt `20261029T155539Z-a426462f1f15466aa97c9849e6ee6505`).
The [proof-time view](fixed_source_view.lpfragment) makes exactly that derived
agreement available in a family type. It preserves the actual right functor
and fixed left image; altered-right-map and altered-image controls pass.
There is no point-extensionality assumption or runtime family fold.

## Actual reverse-side cone

For J=Join(1,S), let a be its apex. Restrict join_cross_transf along
s↦(*,s), totalize the resulting represented section and use the actual
pullback-total map. The [canonical functor](canonical_cone.lpfragment) is

```text
j_S : S → PathOut_J(a).
```

Its object at s is the original outgoing join edge. Its arrow at p has the
original right-branch action and the original extracted join comparison cell.
Both projections compute; no independent filler is introduced.

For K=G_J(C), mixed evaluation is e:J→Functor_cat(K,C). Applying the existing
PathOut map to e gives a [whole evaluated cone](evaluated_cone.lpfragment):

```text
A : K → C
D : S → PathOut_(Functor_cat(K,C))(A).
```

The objects of D expose entire K-functors and K-transformations, rather than
observations at one H:J→C. This 104-input construction passes in 96.726s /
452,524 KiB, receipt `20261029T155142Z-c8d8dfc4c4c64092b02991dded5e6d04`.
The mapped image of the original join cell has a typed generic declaration.
The initial raw-endpoint experiment failed; the selected typed projection
ladder below now computes the comparison in the retained representation.

## Intrinsic action and higher projection ladder

The selected source already makes the extracted compositor of
fapp1_at_transf(F,x) identity for every default-strict F. The
[whole/capped intrinsic Hom projections](represented_intrinsic.lpfragment)
now compute through F's original next-Hom action. These clauses match only
that canonical head, retain the original F and cell, and introduce no
strictness/equality parameter for callers. General lax FF is unchanged.
Whole/capped order, base identity, identity F, changed-cell and
[transported-identity](represented_unit.lpfragment) controls pass.

One further [image comparison](postcomp_image_view.lpfragment) joins
F applied to represented postcomposition with the retained precomposition
form of the image arrows. Its [proof](postcomp_image_proof.lpfragment) passes
on the unchanged production core (32.739s; receipt
`20261029T163213Z-4058407cb8db4efc8e14d58f2d36a33d`). The view closes a
nontransitive elaboration chain; it changes no runtime normal form and
rejects a changed original arrow.

The [selected higher ladder](evaluated_cells.lpfragment) is

```text
native_join_pathout_image(H)          whole S→PathOut_C(H[a])
native_join_pathout_image_cell(H,p)   its typed fibre-action projection
native_join_observe_cell(S,C,p)      specialize H to the whole evaluator.
```

The last rung runtime-computes to H's actual image of the original extracted
join cell. Its body is the Sigma projection of the existing whole action,
not a new supplied cell or an alias for the proposed right-hand side.
The ordinary generic theorem and its fully typed specialized version also
pass. The source endpoint retains represented postcomposition before H's
action, consistently with the intrinsic Hom owner.

The bare nested specialized spelling still fails during classifier
re-elaboration. The [expanded-type](expanded_specialization_pending.lpfragment)
and [bare-projection](bare_projection_pending.lpfragment) experiments remain
explicit failed diagnostics, not passed runtime controls. The typed generic
projection rung resolves the required operational interface without an
extra evaluator-specific rule or an operational path cast. The earlier raw
[raw composition endpoint experiment](evaluated_runtime_pending.lpfragment)
is retained separately in the attempt ledger.

## Qualification

The combined **109-input** scope passes with subject reduction in
**86.249s / 441,604 KiB**, receipt
`20261029T164710Z-aad3e34f39ce49aa82e21b0899a8ad6d`.
Against the initial 104-input cone scope, all 2,545 critical-pair and 181
replaceable-pattern reports retain the same mapped locations, term heads
and rule families, with no parser issues. The two runtime clauses and two
proof-time views are inserted at their temporary core owners; additional
consumer modules contain definitions and observations. The owner/LHS audit reports no unreviewed
compound inferred slots. Exact recipes reproduce both selected and relevant
failed source closures. Production sources remain unchanged.

The whole scope uses the existing explicit 180s / 2GiB profile. The two
production-core proofs use 90s / 2GiB. Serial execution, file limits, no swap,
subject reduction and GC settings are unchanged. Busy receipts did not launch
a checker; verified live confluence jobs in another worktree explain the
serial waits. No SOP or tooling change compensates for that temporary contention.

Replay modes are `join-observation-core`, `join-cone-initial`,
`join-cone-before-view`, `join-fixed-source-proof`,
`join-postcomp-image-proof`, `join-observation-expanded-pending`, and
`join-observation-bare-pending`. `--assemble-only` verifies exact source
identity without invoking the checker. Failed modes retain their expected
failure status.

## Remaining reverse assembly

The required next map is

```text
K → X(S,C) = S⁻_(T C)(G_S ∘ PathOut_C),
```

constructed from the coherent A,D above. This is still open. Do not replace
it by an object-only pair or restore the retired identification of arbitrary
Sigma-projection sections with displayed functors. S=Terminal specializes
to the already constructed transformation graph; the general S case must
retain the whole diagram and its higher action. Uniform reverse recursion,
whole inverse/index laws and promotion remain required by the parent plan.
