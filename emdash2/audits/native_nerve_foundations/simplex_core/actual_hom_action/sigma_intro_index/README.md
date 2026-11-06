# Recursive whole index of Sigma introduction

Date: 2026-11-06
Status: qualified non-library continuation; native reconstruction remains open
Parent: [recursive Sigma-section index](../section_index/README.md)
Owner: [computational reassessment](../../../../../../docs/EMDASH_NATIVE_NERVE_COMPUTATIONAL_REASSESSMENT.md)
Evidence: [source pins and receipts](verification.json)

Selected successor: [whole section-weakening index and PathOut cone](../pathout_cone_index/README.md).
This page retains its own checked source boundary.

## Construction and ownership

The existing introduction σ_E:E⇒const(ΣE) has components u↦(x,u).
Its fibre-inclusion extension already computes the lower intrinsic action
at (p,α) to the actual Sigma arrow (p,α). This tranche supplies its missing
whole intrinsic index, at that same extension owner.

For J=Hom_K(x,y), put

```text
R = TotalOp_catd(homd_(id_E,x,u,y,v)) : Catd(O(J)).
```

The [defined index](index_owner.lpfragment) is the arrow action of
Homd_index_from_total_family_func(J) on the existing introduction
σ_R:R⇒const(ΣR). Its type is exactly the original
fdapp1_int_presheaf_arrow(σ_E,x,u,y,v) type. The new rule projects that
owner to the defined index. No new primitive, inverse, comparison-cell input
or operational equality argument is introduced.

This is a new whole constructor computation with a defined body. It is not
a theorem inferred solely from the previous scalar beta rules. The body
[typechecks before the rule is installed](index_reference_before.lpfragment),
and its whole component [compares to the existing Sigma-Hom fibre inclusion](component_reference_before.lpfragment)
on the unchanged parent runtime.

Only **one rewrite rule** is added, in emdash3_2_sigma_fibre_inclusion.lp.
The selected core remains byte-for-byte the parent's core, SHA-256
`1ea8da69afda03edce94b96255ed13e4ccb5a230e46d127a40d71cf780983301`.
The existing lower component, scalar and ordinary-functor owners stay in
place. The target family is inferred: a literal Const(ΣE) pattern was brittle
when constant E made ΣE reduce to a product. The source-correspondence guards
are retained; independent minimality of each guard is not claimed.

## Iterated action

The [next-Hom consumer](next_hom.lpfragment) starts from the original
introduction's intrinsic index and maps it back through the existing
coefficient interface. Its whole displayed map compares to σ_R.
Its intrinsic arrow action then computes

```text
(A, Ω) ↦ sigma_arrow(R, A, Ω),
```

where A and Ω are arbitrary correctly typed higher inputs. A different Ω is
rejected. Thus the selected whole index exposes further action through the
same Sigma introduction at the next Hom level. The result is generic in K
and E; this finite qualification is not an all-dimensional confluence proof.
The [point](point_controls.lpfragment), [whole component](component_comparison.lpfragment)
and [existing lower-owner](owner_controls.lpfragment) observations check the
two projection routes, including nonidentity fibre data.

## Unit scope correction and rejected detour

The unit investigation initially compared a core-only baseline with a scope
that also imported the fibre-inclusion extension. Those scopes already have
different scalar runtime presentations:

- Core only: the [direct intrinsic unit](core_unit_baseline.lpfragment) retains id_Σ. Six original ordinary,
  dual-source and terminal cases pass at the unchanged selected core.
- After the existing extension: its scalar introduction clause returns the
  pair of identities. A [baseline control](module_unit_controls.lpfragment)
  confirms that this is not runtime-convertible to id_Σ, and that the existing
  Sigma identity unifier proves the typed comparison.

The extension baseline passed before the new whole-index rule. The same
controls pass with the new rule. No old passing runtime assertion is weakened
or relabelled. The distinction is an inherited computational boundary, not a
new identity convention. Literal normalization across both presentations is
still a scoped promotion-review obligation; no global identity rewrite is
introduced here.

An unselected attempt moved all lower owners into the core, added constructor
unit intersections and varied their order. It did not resolve that literal
unit test. Its [representative source](unselected_core_owner.lpfragment) and
receipt inventory are retained. All those core edits and the accompanying
removal of extension rules were discarded. The selected implementation adds
only the whole index at the existing extension, preserving its older rules.
The small bounded unit trace completed; full native normal-form expansion
was not repeated.

## Qualification and native boundary

The focused next-Hom scope passes **12 inputs in 95.192s / 315,928 KiB**,
receipt `20261106T124147Z-d6c34a7539564acd8b4d0bb999691e70`.
The unchanged extension-unit baseline passes in 88.435s / 312,852 KiB,
receipt `20261106T124006Z-22a096df66e54b9cbf4ec1769254182c`.

The [terminal-source index controls](terminal_index_controls.lpfragment)
pass in a separate 13-input focused scope, 97.476s /
315,472 KiB, receipt `20261106T125147Z-6e1f5251eb974d359877a1743808e0f6`.
They exercise the actual whole-index/ordinary-functor intersection and reject
a different base arrow. No implementation changed after the coupled check,
so that aggregate was not repeated for these additional observations.

The original native higher reconstruction still fails, receipt
`20261106T124344Z-9631e34b745c448585716d608ce50d6e`, 168.335s.
Its independent changed-filler assertion passes before the original tail
equality fails. Its 50-input closure differs from the parent's retry only in
the Sigma fibre-inclusion module. The original test and every other source,
including the core, are unchanged. This support construction is not the
second walking inverse or a native equivalence.

The coupled **268-input scope passes in 284.731s / 1,601,188 KiB**, receipt
`20261106T124656Z-5670de8cd96e47d382c281f3aae783ae`. Its inherited inputs differ
only in the fibre-inclusion module. The [warning ledger](warning_review.json)
records 2,852 critical-pair reports versus 2,850, 181 replaceable patterns
unchanged, and no parser issue. The two additions concern whole/capped
component projection and the constant-terminal-source index intersection.
The strict inferred-slot audit has no unreviewed compound slot; this does not
replace manual review of the new owner. Production promotion and broader
coherence remain open.

## Replay and next step

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/sigma_intro_index/replay.py --mode integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/sigma_intro_index/replay.py --mode integration
```

The source-pinned replay also retains `reference`, `baseline-core-units`, `baseline-units`, `focused`,
`terminal-controls` and `native-pending`. Failed diagnostic modes preserve their nonzero exit status.
The focused 180s/2GiB and coupled 300s/2GiB guards retain serial execution,
subject reduction, no swap, 64MiB file limits and explicit GC settings.
No production source, default resource profile or checker patch changed.

Next construct the native universal transformation's actual whole index from
its canonical Sigma data. The new introduction and previous recursive
Sigma-section operations are now available. Also distinguish the scalar
hom_con_identity_graph_sec computation from the whole index required by its
identity-graph consumer. Do not add more general Q/duality comparisons merely
because the original inverse remains open, or replace that inverse by a rule.

A subsequent [fixed-square component experiment](../native_index_boundary/README.md)
checks the expected local body at its actual intrinsic type but still fails
the native higher reconstruction. It remains unselected; this page's runtime
is still the implementation baseline. The next whole-family U_t contract is
written explicitly in that investigation.
