# Comma comparison under the native nerve core

Date: 2026-11-17 UTC
Status: corrected MVP and full comma owner qualified; ordinary component-proof gate open
Parent: [MVP owner integration](../mvp_owner_integration/README.md)
Plan: [MVP promotion](../../../../docs/EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md)
Evidence: [receipts and exact inputs](verification.json)

The 273-input nerve MVP interaction scope is qualified. Its existing-library
gate fails while checking `comma_basechange_gamma_target_link`. This audit
isolates that compatibility problem; it changes no nerve definition or public
Homd contract. Production remains unchanged.

## Finding

The original declaration type forms. A trace of the original body reaches
`try_unif_rules`, emits three weak-head logs for the unification relation,
then allocation-fails before any rewriting-tree walk is logged. In the pinned
checker, `Eval.tree_walk` forces the lazy tree/capacity before that first log;
`Tree.update_dtree` constructs these lazily. This points to construction of
the combined unification decision tree, not a mathematical inconsistency.

The reduced whole-map consumer still allocation-fails with the old compound
comma view. With that view withheld, it finishes in 79.115s / 318,916 KiB
with an ordinary unsolved endpoint equation. The law cannot simply be deleted.
Removing inferred product-category slots from two unrelated projection views
passes their focused positive/noncollapse controls, but does not repair this
failure. Abstracting the original section term alone is also insufficient.

## Qualified smaller formulation

The smaller view compares total duality of `Sigma_map(id)` with the actual
identity map. It retains the base, both families and identity indices as
constraints. Unlike the old view, it does not pattern-match a long composite
containing product projection, Sigma map, reframe and a final functor.

That view alone leaves the surrounding composite comparison unresolved.
The defined `comma_target_total_dual` helper additionally keeps the underlying
functor's declared family as the codomain in its result type. Its body is
still the existing `TotalOp_transf` applied to the original transformation.
The canonical helper and the negative control preserving a general displayed
map pass in **80.301s / 319,500 KiB at 180s/2GiB**, receipt
`20261117T040424Z-960a6a74c7f7467489dab3d1d618cee6`.

The production candidate replaces the old compound view with the smaller
identity view, adds that protected defined helper, and applies it to the
original underlying map and two-step transformation. Its public declaration
is byte-for-byte unchanged. Expanding the new helper and the old `raw0`
definition gives the identical original body, modulo whitespace. No new
primitive, equality-proof argument or independent comparison is supplied.
The actual unchanged central diagnostic now passes the previously failing
link and subsequent definitions. It stops at the later
`comma_classification_raw_reindex` with a finite whole-section equality in
**549.412s / 2,707,936 KiB at 900s/4GiB**, receipt
`20261117T041043Z-a244b0e288bd444fa24ae6418be577bf`. The allocation failure is
resolved in that consumer; the complete diagnostic is not green. The next
review concerns propagation of whole displayed-map comparisons through the
section-postcomposition alias, whose former stable owner supplied a dedicated
congruence view.

## Reproduction and dispositions

The section follow-up now has a focused baseline/control. The baseline accepts
the probe-only comparison between two views of a supplied map, then fails to
propagate it through `section_postcomp_sec`. Migrating the former stable-head
congruence to the actual displayed composite passes in **113.669s /
491,912 KiB at 180s/2GiB**. The unchanged section/Sigma reviewers and negative
controls preserving the map and section also pass. No probe-only map view is
added to the production candidate. The complete 273-input MVP scope then
passes in **336.861s / 987,744 KiB**, retaining the original Ω normal form.
The central diagnostic checks the entire comma owner, then reaches the later
`one_cat_hom_comparison_unit_component_path` in
`emdash3_2_one_cat_hom_comparison_data.lp`. Its projected-composite object
action does not yet compare with the declared unit endpoint. This is a finite
proof obligation, not the former allocation failure.

An unselected candidate moves the existing generic reconstruction-component proof
before the unit/counit observations and obtains those proofs by specialization.
All public declarations, operational definitions and rules are unchanged;
only proof order and the two proof bodies change. Its direct 50-input owner
check fails at the generic component proof with the same projected-object
comparison. Staging alone is insufficient. The current investigation tests a
proof-time projection/application join while retaining runtime heads and data;
it does not postulate a unit or counit law.

From the Git root:

```bash
python3 emdash2/audits/native_nerve_foundations/mvp_comma_rule_interaction/prepare.py --mode canonical
```

The command assembles an ignored package, verifies every input hash, and
prints its target. It does not run Lambdapi. Use the existing guarded runner,
pinned checker and recorded per-target settings. Keep subject reduction,
serial execution, no-swap containment and file limits enabled.

| Mode | Recorded boundary |
| --- | --- |
| `body-trace` | Original localized body allocation-fails at 4GiB; trace only that command. |
| `generic` | Abstracting the whole input map does not avoid allocation at 2GiB. |
| `product-slots` | Projection guards/noncollapse pass; reduced comma consumer still allocation-fails. Unselected cleanup. |
| `without-view` | Finite unsolved equation, with no allocation failure. Diagnostic omission only. |
| `identity-view` | Smaller identity law avoids allocation but does not yet align the composite. |
| `unit-view` | The shorter contextual composite rule still allocation-fails. Unselected. |
| `canonical` | Defined helper with canonical result family and smaller identity view passes. |
| `production` | Original link and subsequent definitions check; later `raw_reindex` section comparison remains unsolved. |
| `section-control-base` | Supplied test-map comparison checks, but its whole-section use fails. |
| `section-control` | Migrated whole-section congruence, original reviewers and map/section noncollapse controls pass. |
| `production-section` | Entire comma owner checks; later ordinary unit-component proof remains unresolved. |
| `mvp-section` | Same corrected core; complete 273-input nerve interaction scope passes. |
| `proof-stage` | Existing general component proof reaches the same object-projection mismatch. Unselected. |

Replay when changing the recorded core comparison rules, comma owner or
checker decision-tree implementation. Do not rerun unsuccessful variants for
reassurance. Resource failures remain distinct from unsolved typing equations.
