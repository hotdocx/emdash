# Native higher-cell boundary projections

Date: 2026-11-16
Status: non-library candidate; original higher-cell carrier and its Sigma projection now typecheck; complete reconstruction and coupled qualification remain open
Parent: [whole native target action](../native_target_action/README.md)
Plan: [native adaptation](../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)

## Actual result

The unchanged `native_index_action_reference.lp` now checks. For the original
moving modification fibre Θ_A and θ : Obj(Θ_A), the existing
`sigma_arrow_fibre(theta)` is admitted at the exact carrier of the extracted
cell of `nerve_native_negative_index`. No raw triple replaces Θ_A, and no
operational constructor acquires a path or separately supplied comparison.

The 52-input qualification passes in **259.773s / 942,892 KiB**, with subject
reduction and a 450s / 2GiB guard. It includes the old whole target-action
comparison, both generic laxness noncollapse controls, the Sigma projection
observations/units/constant-family cases, and changed-arrow controls for the
pre/postcomposition comparison.

This is formation of the required original higher-cell projection. It does
not by itself prove that the complete graph reconstruction returns θ.

## Repairs at existing owners

1. The identity-family pre/postcomposition comparison now compares its two
   actual arrows in side conditions. Its former repeated pattern variables
   required literal agreement before the already-proved right-whiskering
   comparison could run. With that existing whiskering view, the original
   source boundary closes and one target boundary remains.
2. The target boundary compares precomposition by two actual mapped arrows,
   whose source categories differ. A sufficient whole/capped comparison
   checks both images, all endpoints and the following arrow. The unrestricted
   version interfered with an existing lax-transformation accumulation proof
   and is rejected. The candidate retains an explicit composite-functor guard
   and both component functors.
3. The older horizontal-action comparison used `Product_pair _ _` three
   times. Its six unspecified category arguments caused six unresolved Cat
   metavariables. The repaired RHS supplies the actual Hom categories and
   identity carrier; the LHS retains corresponding endpoint comparisons.
   This rule originates in production commit `ca8b2072b` (2026-08-20), before
   the strict-default migration. This is a type-inference repair of the same
   law, not an injectivity assumption for Obj.
4. The resulting single boundary is the next Hom of Sigma projection.
   The [earlier projection candidate](../native_index_projection_comparisons/README.md)
   now has a concrete consumer. Its whole/point/next-Hom ladder, constructor
   and constant-family joins close that boundary. The first whole Hom head
   stays stable. Omitting the point beta makes the generalized next-Hom rule
   fail subject reduction, so the candidate retains the complete ladder.

The earlier runtime Sigma candidate did not help the old five constraints.
It is reconsidered here only after the preceding repairs expose its actual
consumer. No new nerve inverse or stronger naturality for general FF is
assumed.

## Higher computation boundary

`higher_beta.lpfragment` is a proposed projection clause for the already
selected whole native negative-index constructor. It retains the actual
modification `(A,theta)` and returns the now-typed
`native_index_action_projection(...,theta)`. Unlike the retired raw
`(A,(B,Gamma))` rule, it does not require inference of an unspecified inner
Sigma family.

The clause passes subject reduction and the direct runtime observation through
the original whole moving-fibre lift. An independently typed unrelated cell
is rejected. The 57-input local controls and minimal inspection pass in
**278.162s / 1,119,416 KiB**, using the previously measured 450s / 3GiB
original-readback profile. The full normal form has no remaining native
negative-index, `fdapp1_int_cell` or `fdapp1_int_hom_fapp0` head. It retains
`sigma_arrow_fibre(theta)` under three Sigma base-change occurrences.
`higher_readback_spine.json` records that inspected structure and normal-form
hash; the complete printed term remains in the receipt's log.

The unchanged complete reconstruction assertion still fails at the outer
graph/Sigma composite (276.649s). A broader inspection import also exposes an
existing strict-total-duality **runtime** assertion failure in
`native_strict_laxity_controls.lp:24`. Its two inspected normal forms retain
dual postcomposition versus ordinary `tapp1`, respectively; see
`strict_duality_readback.json`. This is an open compatibility obligation,
not permission to weaken or remove the assertion. The minimal readback omits
that unrelated control import solely to inspect the original expression.

An unselected continuation generalizes Sigma base-change's recursive next-Hom
rules from constructor-visible endpoint arrows to arbitrary arrows. Without
its capped whole-comparison view it fails subject reduction (89.621s). With
that view it passes subject reduction and reaches the original readback,
which still fails at one base-change/identity-composition equation (265.969s).
It introduces no object eta expansion. Complete unit/constructor/overlap
qualification is still required; resume the passing `higher-qualified` state
unless explicitly continuing this `pullback-point` experiment. The old mutable
probe directory now contains the latter, unselected source.

The earlier `fixed_input_hom.lpfragment` attempt to derive a generic whole
Hom comparison through a strict identity leaves two identity-boundary
comparisons and remains unselected. It is not a new prerequisite. The
early placement of the whiskering view before its horizontal-action owner
also remains a recorded failed experiment.

## Reproducibility and acceptance

`verification.json` records exact source closures, owner-position edits,
checker identity and outcomes. Failed modes deliberately reproduce failures.
The replayer uses the parent's pinned temporary full-source assembly; no
production source is changed.

```
python3 emdash2/audits/native_nerve_foundations/native_boundary_projection/replay.py --mode higher-qualified
```

Use `--assemble-only` to inspect exact source assembly without another
Lambdapi run. All checks retain warnings, subject reduction, serial execution,
64MiB file limits, no swap and `OCAMLRUNPARAM=o=20,v=1024`.

Before promotion, qualify the full coupled source, review the additional
projection overlaps, retain the actual higher input through the complete
reconstruction, and preserve both observation orders. Required degeneracies
and production/frontend integration remain open. The existing all-degree
indexed cubical and augmented semisimplicial coefficient packages are not
replaced or redefined by these boundary repairs.

Warning counts are scope-specific: the 52-input qualification reports 2,255
critical pairs and 182 replaceable-pattern suggestions; adding the higher
projection reports 2,266 critical pairs in the original consumer. These are
not confluence claims. `warning_review.json` preserves exact inventory hashes
and the separate failed-scope counts. No parser issue is reported.
