# Pi/Sigma frontend requalification

Date: 2026-11-17 UTC
Status: selected transfer and late-fixture repairs qualified; complete shared run failed thirteen cases, all repaired in focused scopes; final integration open
Plan: [section-profile correction](../../../../docs/EMDASH_SIGMA_SECTION_PROFILE_CORRECTION_PLAN.md)
Baseline checkpoint: `6c523f10930a407fe44a28695fd34e532a048b3a`

The preserved frontend candidate is restored and adapted to the installed
native source. The current work removes the three retired classifier
identifications, inherits the existing forward section owner through the
binder closure, and uses it in fixed-source PathInd. It does not alter native
mathematics or the generic LF checker.

`selected_modules.cjs` inventories the currently selected module data.
`review_source.py` compares complete selected native declarations with the
accepted frontend baseline `f0e22340`, and records literal provenance-fragment
matches. Abbreviated/derived provenance strings do not count as exact matches.
[source_review.json](source_review.json) is an inventory, not qualification of
all rules or permission to update hashes.

The [qualification record](qualification.json) records selected-clause review
and five native receipts covering 54 assertions. Pins for the binder forward
map, displayed transformations, recursive chain and fixed-source PathInd now
name the current native source. `source_review.json` is regenerated from the
current selection; the qualification record owns the semantic disposition.

`live_pin_modules.cjs` and [live_pin_review.json](live_pin_review.json) review
existing additional live-pin scopes and shared-pin dependents: 104 declaration
rows across 34 module specifications are unchanged from `f0e22340`.
All thirteen selected native conformance cases pass. The
mixed-ladder test now emits complete phase linkage, checked
variable types and typed whole comparisons. The isolated opposite-Hom
comparison fails under independent native inference but passes as an explicitly
typed whole definition, with no native rule change. See receipt
`20261117T151153Z-65318904bd48433fa051c508c2f725fc` and the living plan.
The corrected fixture then exposed a separate runtime mismatch:
`categorical.mixed-action.represented-coefficient-object` previously returned the stable
represented owner in TypeScript, whereas native normalization selected its
ordinary composition body. Minimal native replay:
`20261117T151639Z-921cef5347a94b3c86d5db91aaaae805`. Both overlapping native
clauses predate this slice. The transferred rule now selects the actual native
composition body. Its complete native fixture passes with 101 assertions;
the thirteen cases total 256 assertions. See
[live-pin qualification](live_pin_qualification.json) for exact receipts and
the eight advanced pins. No runtime assertion was replaced by a proof-time
test, and no native or generic-checker rule changed.

Typecheck and lint pass; the first focused replay is
140 passed / 18 optional native skips. The first shared aggregate finished
1,808 passed / 31 failed / 63 skipped. Its exact inputs and failures are in
[aggregate_initial.json](aggregate_initial.json). The subsequent scoped
repairs are recorded in [aggregate_followup.json](aggregate_followup.json):
historical PathOut review isolation, explicit forward section computation,
four further source bindings, the unchanged article diagrams' current byte
binding, and the bounded sparse-file fixture. The joint application/exchange
reviewer fixtures now use Cart and pass all 11 owning tests. The corrected
shared aggregate reported all 1,839 tests passing, but its main worker exhausted
the 2GiB V8 heap and exited nonzero. The
[heap-boundary record](aggregate_heap_boundary.json) preserves that failure.
A source-identical replay used a 3GiB V8 heap under the same 4GiB no-swap
process bound. It completed 3,008 tests: 2,890 passed, 13 failed and 105
skipped, without heap failure. This reached later registered cases beyond
the earlier heap-limited report. The [complete run](aggregate_3g.json)
retains its input snapshot and failures.

The thirteen failures have passing focused dispositions in
[late_fixture_qualification.json](late_fixture_qualification.json): current
Cartesian internal-Pi/Sigma stress declarations and computations, explicit
frozen acquisition sources, migrated PathOut ownership and runtime counts.
The final nine-scope replay passes 48 tests with six optional skips. The
current native oracle checks 25 declarations and twelve whole runtime
comparisons, including the declaration bodies and a negative control
(41 assertions). No generic checker or native source changed. The aggregate
is not retroactively green; final shared integration remains open.
The ordinary runtime classifier distinction and negative implicit-retyping controls remain. No arbitrary
Sigma-section inverse is supplied. The historical ND acquisition contract is
not repinned by this review.

## Preserved minimal reproducers

The [untyped opposite-action assertion](reproducers/op-action-isolated.lpfragment)
failed at native inference in `20261117T151032Z-e724d6f7db5a44dc8f374a059f8a0942`.
The [explicitly typed version](reproducers/op-action-typed.lpfragment) passed in
`20261117T151153Z-65318904bd48433fa051c508c2f725fc`. The [represented object
comparison](reproducers/represented-object.lpfragment) failed at the stable
head in `20261117T151639Z-921cef5347a94b3c86d5db91aaaae805`. The earlier
qualification explains the resulting transfer repair. Their original bytes
are retained for diagnosis outside the registered library.

## Reproduction

From the repository root, run the inventory scripts through the same bounded
Node/ts-node environment used for frontend checks:

```bash
mkdir -p emdash2/tmp/probes/pi-sigma-frontend-20261117
node --require ts-node/register emdash2/audits/pi_sigma_section_profile/frontend_requalification/selected_modules.cjs > emdash2/tmp/probes/pi-sigma-frontend-20261117/selected_modules.json
python3 emdash2/audits/pi_sigma_section_profile/frontend_requalification/review_source.py
node --require ts-node/register emdash2/audits/pi_sigma_section_profile/frontend_requalification/live_pin_modules.cjs > emdash2/tmp/probes/pi-sigma-frontend-20261117/live_pin_modules.json
python3 emdash2/audits/pi_sigma_section_profile/frontend_requalification/review_source.py --selection emdash2/tmp/probes/pi-sigma-frontend-20261117/live_pin_modules.json --output emdash2/audits/pi_sigma_section_profile/frontend_requalification/live_pin_review.json
```

[native_selection.json](native_selection.json) records existing test files,
their opt-in flags and all thirteen selected case names. Run these serially
against the pinned checker; each emitted probe uses the repository's existing
60s/2GiB guard. The mixed test checks typed definitions and complete runtime
comparisons, not only endpoint values. Historical failed logs remain retained
execution evidence and do not override the current result.
