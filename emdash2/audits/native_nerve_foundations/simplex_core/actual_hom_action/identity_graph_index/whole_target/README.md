# Whole identity-graph index

Date: 2026-10-30
Status: whole target comparison, defined index and existing section-action projections qualified in the native audit; native higher-tail reconstruction still open
Parent: [canonical Sigma–Hom unit](../README.md)
Evidence: [source pins and replay modes](../../verification.json)

Current continuation: [the strict-input index square](../../strict_index_naturality/README.md)
now has a whole proof; the actual extracted cell computation and native inverse
remain open. The evidence below retains this graph-index checkpoint.

## Construction and computation

The previous reference index now has the actual required source and target.
The [whole target proof](whole_target_path.lpfragment) compares complete
functors I→Op_cat(Cat_cart), where I=Hom_(TotalOp_cat A)(y,x).
It uses the whole represented transport unit, the preceding canonical
Sigma–Hom computation, total-Hom duality and the existing index presentation.
It was checked **before** installing the specialized target view below.
This is not an inference from agreement at each index object.

One generic [total-Hom comparison](total_hom_family_view.lpfragment) is added
as a structural proof-time view:

```text
TotalOp_catd(hom_(F,w)) ≐ hom_con(O(B),w,O(A),O(F)),  F:A→B.
```

Here O is total duality. Both runtime family heads and the original F,w
remain. The [independent arrow reading](total_hom_arrow_path.lpfragment)
checks the original precomposition/postcomposition action; it does not give
an R-action to an arbitrary lax transformation. [Controls](total_hom_controls.lpfragment)
reject a different F or endpoint. The [index-object cancellation](index_object_cancellation.lpfragment)
is a derived whole-functor equality, not a new runtime cancellation rule.

The proved equality supports a [narrow whole-target view](target_view.lpfragment).
Its conditions retain the base and endpoints, both actual graph points,
the full transport and the self-comma reference family. [Wrong-family and
wrong-point controls](target_controls.lpfragment) reject their replacements.
No equality proof is passed to an operational symbol.

The [defined index owner](index_owner.lpfragment) is the actual image of the
existing self-comma identity section on the Hom category under
Homd_index_from_total_family_func. The canonical terminal inputs of
fdapp1_int_presheaf_arrow project to this body. The graph section stays lax.
The new owner has no rewrite on its own head and carries no supplied
comparison or inverse data.

The [action reviewer](action_controls.lpfragment) checks both piapp1_fapp0
and piapp0 of the whole piapp1_func. Both compute to the existing opposite
Sigma arrow (g,id_g). A same-carrier alternative (g,θ) retains an arbitrary
higher endomorphism θ and is not collapsed to that identity filler. Earlier
negative attempts had mismatched dependent/dual Hom carriers and are recorded
as invalid controls, not successful noncollapse evidence.

The [explicit body observation](direct_action.lpfragment) separately applies
the total-family operator directly to hom_identity_graph_index and evaluates
at g. It also computes to (g,id_g), bypassing the original section-owner
pattern; the two public projection checks therefore do not stand alone.

## Qualification and remaining boundary

The whole target proof without the specialized target view passes in 49.364s,
receipt `20261030T183641Z-8aa02854b0ff4e67a1e31bd86aab0753`.
The focused 23-input scope passes in 48.058s / 251,828 KiB,
receipt `20261030T190322Z-556ed2e1306c469c95ac7d907d7382e5`.
The coupled **218-input scope passes in 152.102s / 1,384,768 KiB**,
receipt `20261030T190619Z-476c464611004c3193cce675055c4db0`.
The direct-body observation then passes in 51.493s, receipt
`20261030T191150Z-e1585fe01f9742e98d535ddc65cbd801`, with no implementation
change or repeated coupled check. These differing scopes/times are not a
performance comparison.

Against the preceding 207-input scope, the warning counts, term-head and
rule-family inventories are unchanged: 2,796 critical-pair reports and 181
replaceable patterns, with no parser issues. The inferred-slot audit has
zero unreviewed candidates; owner-specific patterns were reviewed separately.
These checks do not establish confluence or production qualification.

The [actual native higher-tail retry](native_pending.lpfragment) still fails
at its required equality in 75.520s, receipt
`20261030T190429Z-d9ac1ddcf91a4aff93596eab62acf1e2`. The original higher input
remains present. The retry uses compact printer settings only; conversion,
subject reduction and resource settings are unchanged. A printed residual
alone is not evidence for a missing rule: isolate the remaining composed
displayed-action computation before proposing another projection.

NativeSigmaRestrictionComparison(C), the second walking inverse, subsequent
simplicial/cubical inverse laws and production promotion remain open.
The native work is audit-only. No production source, frontend pin, book or
main branch changes in this tranche.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode graph-whole-target-derived --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode graph-index-qualified --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode graph-index-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode graph-index-direct-action --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode graph-index-native-pending --assemble-only
```

The focused and coupled profiles remain 180s/2GiB and 300s/2GiB respectively,
with serial execution, subject reduction, 64MiB file limits and no swap.
The last mode reproduces an expected failure, not a qualified inverse.
