# Canonical Sigma–Hom unit and graph-index boundary

Date: 2026-10-30
Status: whole Sigma–Hom computation and source-duality controls qualified; later whole-target/index qualification is linked below
Owner: [native implementation outline](../../../../../../docs/EMDASH_NATIVE_NERVE_IMPLEMENTATION_OUTLINE.md)
Evidence: [exact sources, owner positions, receipts and warning inventories](../verification.json)
Parent: [intrinsic vertical composition](../vertical_composition/README.md)

Current continuation: [the whole target comparison and defined graph index](whole_target/README.md)
now pass, with the original section action through both projection routes.
The native higher-tail comparison remains open. The sections below retain
this tranche's earlier source boundary and unsuccessful index attempt.

## The reference and its earlier remaining requirement

The [reference index arrow](reference.lpfragment) is an actual image of the
existing self-comma identity section on the Hom category under
Homd_index_from_total_family_func. It is well typed at its own endpoints.
Its source agrees with the required index source, but the [candidate at the
actual target](candidate.lpfragment) still fails its whole target-presheaf
comparison. No rule for fdapp1_int_presheaf_arrow of hom_identity_graph_sec
has been installed.

The [diagnostic comparisons](values.lpfragment) establish the representable
transport unit, the represented Homd unit and the full Hom category at every
symbolic index. Those results are not substituted for the whole-family
comparison. The graph section remains lax. The public Homd x/u/y/v/f ladder
and its existing classifiers are unchanged.

## Whole represented Sigma–Hom computation

Write Pₓ=Σ(z:A),Hom_A(x,z) and J=Hom_A(x,y). The canonical family is

```text
g ↦ Hom_Pₓ((x,idₓ),(y,g)) = CommaFib(id_J)[g].
```

Its objects retain the data (q,β:q→g). For θ:g→h, its action is
(q,β)↦(q,θ∘β); it does not replace the Hom category by a terminal category.

The [whole computation](unit_owner_inferred.lpfragment) and [higher
projection ladder](projections_inferred.lpfragment) use the existing hom_
and postcomposition owners. They cover the whole family, first Hom functor,
its component and capped action, and the declared next-Hom/ordinary-view
projection paths. Every higher input remains an argument of the referenced
comma-family action.

This is an added structural computation extending the existing Sigma–Hom
category formula at its semantic owners. It is not described as a theorem
derived solely from matching objects. Before the new rules, the original
Sigma action was checked independently using the [generic raw-postcomposition
reading](raw_postcomp_path.lpfragment) and [explicit composition proof](action_semantic.lpfragment).
The latter reached the still-failing whole Hom-action comparison after its
Sigma-arrow calculation and reference-functor formation had checked.

The [higher comparison](higher_pending.lpfragment) and [controls](controls.lpfragment)
exercise the whole next-Hom output, the alternative projection order, the
target identity, an arbitrary nonidentity source loop and distinct higher
cells. Operational symbols do not receive any of these equality proofs.

## Recovered support and identity projections

Seven fragments from the earlier **receiver** [transport audit](../../../transport_verification.json)
were absent from this simplex assembly. They are reused unchanged at their
recorded owners: Cartesian evaluation through T/R, both distribution orders,
represented component/evaluation comparisons, Sigma inclusion's whole and
capped Hom actions, Cartesian Sigma-map evaluation and the typed Sigma
identity view. Their original higher, unit and noncollapse reviewers are
included. This does not resume the paused legacy donor thread.

Two missing identity projections are supplied at their existing owners:
[hom_con_int's target action](hom_con_unit_inferred.lpfragment), and
[TotalOp_funcd](totalop_funcd_unit.lpfragment). The latter consumes its
declared Cartesian map; it does not admit arbitrary lax maps to that profile.
[Their controls](unit_controls.lpfragment) retain general endomorphisms.

The first Sigma–Hom rules matched the literal identity carrier and failed
when the source was transposed. The selected patterns infer that carrier,
following the existing covariance-unit convention, while retaining the
identity constructor, source object, represented family and fixed inclusion.
The [source checks](source_units_final.lpfragment) pass for T, R and total O,
including hom_con_int's erased total-source identity. Identity normal forms
that erase the identity constructor itself are not qualified by these checks.

The [whole coefficient cancellation](dual_family_inverse.lpfragment) is also
derived from the existing R-composition and total-family involution laws.
That proof introduces no new runtime cancellation rule.

## Evidence and replay

The initial coupled scope, before the inferred-carrier adjustment, passed
**205 inputs in 161.672s / 1,359,196 KiB**, receipt
`20261030T155605Z-7e32a5b1f14f48a8b38e81fd749d96af`.
The source-duality qualification then passed in **119.922s**, receipt
`20261030T164028Z-d814b92db2af435d999d0a89f5309811`.
The final coupled scope passes **207 inputs in 153.021s / 1,354,844 KiB**,
receipt `20261030T170111Z-9af787ddf7384e4ebc8be5280d92599c`. The actual
index-candidate retry still fails at the whole target family in 43.417s,
receipt `20261030T170408Z-5de8eb3a81f248139f39ec69e0942c11`. No wall-time
speedup is inferred from different scopes or execution times.

The final warning inventory has **60 net additional critical-pair reports**
against the preceding vertical-composition scope (2,736→2,796), unchanged
181 replaceable patterns and no parsing issue. The ledger distinguishes
restored transport support, canonical unit/projection interactions and
source-identity normalization. Remaining identity-head-erasing cases include
Path_cat, Product_cat, Homd_coeff_cat and Terminal_cat. They are explicit
qualification limits, not a prerequisite to develop general Q coherence.
Counts and typed controls do not establish full confluence. Production
promotion and the remaining whole-duality interactions stay open.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode graph-dual-source-qualified --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/replay.py --mode graph-index-final-pending --assemble-only
```

The focused and coupled scopes retain 180s/2GiB and 300s/2GiB respectively,
with subject reduction, serial execution, file limits and no swap. Expected
failures remain distinct from passes. The incidental duplicated-rule run was
discarded by restoring the exact first passing temporary source snapshot;
its receipt is retained without counting it as selected evidence.

Next resolve the **whole negative target-family presentation**, using the
existing whole transport and duality interfaces. Do not replace the failed
candidate by an unsupported declaration at the desired type, infer the whole
family from its values, or strengthen the graph section to strict. Native
reconstruction and the second walking inverse remain unproved. Production
sources, main, book and frontend pins are unchanged.
