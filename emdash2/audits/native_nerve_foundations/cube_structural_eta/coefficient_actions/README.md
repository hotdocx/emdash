# Cubical coefficient actions and whole face naturality

Status: qualified non-library native coefficient action and whole face naturality, 2026-11-13.
Parent: [whole indexed simplex coefficient comparison](../../simplex_core/indexed_comparison/README.md).

The native level coefficient iterates the existing `nerve_native_arrow_coeff`,
whose object is the production `CubicalArrow_cat = LaxArrow_cat`. A stable Nat
owner preserves the existing `CubicalLevel_cat(C,n)` types and the complete
coefficient-Hom action. Agreement with the literal whole-functor iteration
is derived by Nat induction. Map identity/composition are checked separately
through the actual recursive action and the existing arrow coefficient.

The production {L,R,*} word recursion is then implemented in the Cartesian
coefficient category. Source/target are the existing endpoint transformations
prewhiskered by the previous level; keep is the existing arrow operation's
postwhiskering. These face coefficients are defined operations, with no new
face or nerve-equivalence axiom. Their whole components are compared with
the unchanged production `cube_face_action_func` by word induction.

The keep case retains production's pseudo-functor capability. The existing
`native_arrow_capability_path` compares capability choices only in the proof;
no capability argument is erased at runtime. Whole face naturality on
Cart(A,B) follows from the coefficient transformation and its component
comparison. The existing face order and public code decoder are retained.

## Source and validation boundaries

The [source review](source_review.json) records three shared-source differences
between the current simplex package and the earlier cubical selected-inverse
package. This lane keeps the current kernel/helpers, imports the unchanged
production cubical levels/faces and the existing capability comparison, and
does not silently transfer the earlier cubical qualification.

The 32-input level check passes (receipt
`20261114T024323Z-6b945016f6e34b88b83ab8ccb0858094`) in 235.394 seconds / 360,796 KiB with
the explicit 900s/2GiB import-heavy profile. The 40-input component comparison also passes in 199.585 seconds / 370,112 KiB
(receipt `20261114T025708Z-05bc5d65473a4d0fa250436129b2c745`). The coupled
278-input coefficient-naturality scope passes in 583.234 seconds / 1,384,212 KiB
at 1200s/2GiB (receipt `20261114T030340Z-f76e5f3e0459482fb0c6acc8dbd4572c`).
Its parent import takes 581.73s; the new coefficient proof/consumer import
takes 0.62s. All 265 parent inputs and the retained higher-data normal form Ω
are unchanged. Checks retain warnings, subject reduction, serial execution,
file limits and no-swap containment. Production sources are unchanged.

The warning inventory is 2,969 critical-pair reports / 181 replaceable
patterns, with no parser issues. Thirteen new reports concern the Nat
constructor projections and existing identity presentations. The independent
Nat laws and actual face consumers qualify the intended typed comparisons;
the [warning review](warning_review.json) does not claim confluence. Level and
component-only warning inventories agree exactly.

The [verification record](verification.json) pins the current parent,
production dependencies, capability comparison, checker and exact inputs.
Replay:

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/coefficient_actions/replay.py --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/coefficient_actions/replay.py
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/coefficient_actions/replay.py --mode levels
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/coefficient_actions/replay.py --mode components
```

Geometric coefficient comparison, whole cubical coefficient assembly,
remaining higher-action diagnostics, required degeneracies and integration
remain open.
