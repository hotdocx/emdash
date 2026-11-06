# Total-duality extraction review

Date: 2026-11-05
Status: comparison proofs qualified on the accepted runtime; extraction bridge rejected for adoption
Parent: [strict-input intrinsic index cell](../strict_index_cell/README.md)
Evidence: [checked inputs, operations, outcomes and receipts](verification.json)
Native audit runtime baseline: `ca3c7ad3`; unchanged by this review

## Qualified proof support

Two small proof files use the accepted audit source without any candidate rule:

- [Whole comparisons through total duality](inputs/native_total_post_paths-a8511a6e8845.lpfragment)
  apply the existing total functor to the already checked strict post/left
  reading, including a subsequent arbitrary postcomposition. The comparison
  remains between complete functors.
- [The scalar projection](inputs/native_strict_post_point_path-63660d8b614a.lpfragment)
  evaluates that original whole strict-post law at an arrow. It compares the
  off-diagonal action with the retained precomposition presentation of the
  same strict post/left action.

These are ordinary proof outputs. No equality argument is added to an
operational symbol. The proof-only scope passes **7 inputs in 65.680s /
269,668 KiB**, receipt `20261106T000159Z-f476015e9ef64f5ba2012982ed52217f`.
Its core hash is exactly the accepted runtime hash. Its complete warning
inventory, including locations and rule families, matches the prior focused
scope: 2,014 critical-pair reports, 176 replaceable patterns, no parser issues.
Those are focused-scope counts, not the larger coupled-scope counts.

## Unselected experiments

The whole ordinary total-duality operator restricted along inclusion does
not currently compare with the included Cartesian operator. Adding broader
compatibility views did not by itself type the proposed extraction body;
those views were removed from the minimal experiment and are not adopted.

The minimal bridge uses the actual Hom action of TotalOp_cart_func_func on
a strict input. With the derived comparisons reflected at their consumed
owners, its whole body typechecks. The first runtime projection attempt
fails subject reduction at the scalar observation. The scalar comparison
and sufficient fixed-postcomposition congruence make that attempt type
preserving, but it then fails an existing strict total-dual unit assertion.
No check was run with subject reduction disabled.

The computed unit forms are:

```text
candidate: id at opposite-postcomposition of F[p] and ε[y]
existing:  id at the off-diagonal action ε[p].
```

They express the same conventional pre/right reading mathematically, but
the runtime owners differ. Changing the generic strict identity anchor to
the target did not repair the observation: both traces retained the same
pair of forms. That anchor change is also unselected. This review does not
weaken the existing runtime acceptance test.

The isolated native diagnostic deliberately omits the already failing unit
reviewer, solely to reach the original reconstruction equation. It retains
the original higher-input noncollapse test and still fails the required
higher-tail equality in 114.567s, receipt
`20261105T235614Z-66fcca2abf7445508404600aab8fbccf`. This is a diagnostic
failure, not qualification evidence. The bridge neither closes the native
requirement nor preserves all existing computations, so it is set aside.

## Next construction to investigate

Preserve the accepted runtime and start from the original extracted cell,
instead of selecting an identity through the Cartesian presentation.
Writing O=TotalOp_cat, for strict F,G:A→B and a conventional lax ε:F⇒G:

```text
g : Z→Y,  f : Y→X
λ_ε(g) : G[g] ∘ ε[Z] ⇒ ε[Y] ∘ F[g].
```

The point calculation suggests that the comparison of O(ε) at gᴼ,fᴼ is
the total-dual reading of G[f] postcomposed with λ_ε(g). This retains a
noninvertible λ_ε(g); when f is identity it should recover the existing
canonical unit observation.

A whole candidate can use the existing precomposition telescope's action
on λ_ε(g), prewhisker by G's whole Hom action, and then apply total duality.
The variable f must remain internal in that construction. Its whole
boundaries, projection orders and native consumer still need qualification;
the point calculation above is not a completed omega-level construction.
Do not supply a comparison cell, assume an inverse, or change the global
identity normal form merely to make this candidate pass.

## Replay and ownership

The replay reuses the pinned parent mode and preserves each tested source
variant using small fragments and exact input hashes. It does not retain a
second whole core file. Candidate modes preserve the actual failure status;
`--assemble-only` checks reconstruction, not mathematical success.

```bash
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode proof-support --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode unit-regression --assemble-only
python3 emdash2/audits/native_nerve_foundations/simplex_core/actual_hom_action/total_duality_review/replay.py --mode native-isolated --assemble-only
```

The 180s/2GiB focused profile, serial guard, 64MiB file limit, no-swap policy
and pinned checker are unchanged. Admission-only status 75 is separate from
a checker result. Production, main, book and frontend pins are untouched.
Whole native reconstruction, the second walking inverse and the remaining
nerve obligations remain open.
