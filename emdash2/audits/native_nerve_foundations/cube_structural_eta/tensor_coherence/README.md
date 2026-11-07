# Geometric face identities and the tensor-composition boundary

Date: 2026-11-07
Status: qualified non-library geometric identity; right-tensor gap resolved by later continuation; general geometric word composition remains open
Plan: [native adaptation](../../../../../docs/EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md)
Parent: [independent geometric face words](../geometric_words/README.md)

Current continuation: the [generic accumulation repair](../tensor_composition/README.md)
qualifies the formerly failing profile/right-tensor composition proof. This
identity-only replay retains its original scope and does not install that
repair or its admission-beta view. The failure narrative below records the
pre-repair source boundary, not the current selected continuation.

This slice supplies the identity law for the independent geometric keep-map.
It retains the original shape maps and their explicit zero-dimensional cases.
No geometric map is defined by conjugating a native map through the nerve
comparison.

## Explicit structural boundary

The earlier word construction imported fixed-parameter right-closure beta/eta.
This continuation also imports the previously recorded
[whole target-naturality contract](../../right_closure_naturality.lpfragment).
It specifies the compatibility of the selected canonical curry with actual
target postcomposition. That compatibility is an explicit part of the
biclosed interface here; it does not follow from fixed-parameter inverses
alone. The broader mixed postcomposition-exchange contract remains excluded.

An **unselected** [proof-time view](pending/profile_beta.lpfragment) was tested
for whole canonical admission/forgetting beta at the admission owner:

```text
include(A,B) ∘ admit(A,B) ≐ id_[A,B].
```

The [before control](before.lpfragment) distinguishes that missing whole
comparison from the already computing transformation and modification
readbacks. The selected identity scope does not install this view or any
other new rule. It uses only the other whole composite, admit ∘ include,
through the existing
[derived restoration proof](../../profile_restore.lpfragment) relative to
closure target naturality.

## Derived consumers

The [right tensor identity](right_identity.lpfragment) is derived for the
actual map defined by right uncurry and profile precomposition:

```text
(A ⊗ id_B) ≐ id_(A⊗B)
```

No tensor identity law is postulated and no tensor rewrite is added.

The [geometric identity construction](identity.lpfragment) uses internal Nat
induction. It relates the public identity code to its raw keep-word, proves
that reversing that word preserves it, and derives identity of the original
shape map Qₙ→Qₙ. Fixed oplax precomposition gives the corresponding whole
identity on geometric diagrams at every n, including zero.

The [controls](controls.lpfragment) retain arbitrary ordinary transformations
and higher cells through admission/forgetting, reject identifying unrelated
higher cells, and confirm that whole canonical beta has not been installed.

## Earlier unselected composition attempt

The retained [profile proof attempt](pending/profile_laws.lpfragment) and
[right tensor proof outline](pending/right_laws.lpfragment) are not imported
by the selected scope. The intended argument cancels the middle canonical
admission/forgetting pair, uses ordinary precomposition coherence, then
reflects through the actual right-closure inverses.

The three-input ordinary congruence diagnostic passed with arbitrary outside
maps. Its specialization in the profile-composition chain left the
comparison between `(admit ∘ pre(F)) ∘ pre(G)` and `admit ∘ pre(G∘F)` unsolved.
Explicit middle terms, a named checked congruence step, and opaque checked
proof leaves did not repair this consumer. Neither proof opacity nor the
candidate beta view was selected in this identity-only scope. This was a
concrete checker/proof-construction boundary, now diagnosed by the later repair;
the recorded failures did not establish a mathematical obstruction.
The manifest records each exact input snapshot, including the unsuccessful
attempts and the separate passing congruence diagnostic.

## Remaining boundary

Right tensor-map composition was open at this checkpoint and is closed by
the later continuation above. General geometric face-word composition,
reversal/substitution compatibility, geometric/native compatibility in all
dimensions, whole common-index packaging, remaining degeneracies and production/frontend
integration remain open.

## Qualification and replay

The **204-input coupled scope passes in 424.809s / 1,612,492 KiB**,
receipt `20261107T085340Z-c598970439474a6ab05621e5b4b885bd`.
The explicit 1200s/4GiB profile, `o=20,v=1024`, subject reduction, serial
execution, 64MiB file limit and no-swap guard are unchanged. No new proof or
control command exceeds the 0.5s reporting threshold; the reported long
commands are imports. This does not certify overall kernel performance.

Warning categories, families and term heads match the preceding 195-input
geometric scope: 2,936 critical-pair reports, 181 replaceable patterns, no
parser issues. The native Ω normal form and earlier inverse/face consumers
remain in the coupled scope. Production sources and previous replay modes
are unchanged. The selected new fragments contain no rewrite/unification
clauses, opaque proofs or operational proof arguments.

```bash
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-identity-integration --assemble-only
python3 emdash2/audits/native_nerve_foundations/cube_structural_eta/replay.py --mode geometric-identity-integration
```

The [manifest](../verification.json) also preserves exact diagnostic replays:

- `tensor-profile-before`: passing baseline showing absent whole canonical
  beta and retained ordinary higher readbacks.
- `tensor-ordinary-congruence`: passing three-input congruence diagnostic.
- `tensor-composition-pending`: the unselected 22-input composition attempt;
  **expected to exit with a typing failure**, not an acceptance gate.

Their exact assemblies were verified against the measured receipts without
rerunning unchanged checks. The pending diagnostic's 90s import timeout and
450s/2GiB proof failure remain recorded. Its three opaque-proof leaf trials
also failed and remain unselected. The next proof investigation should isolate
the canonical cancellation step from the ordinary congruence step before
adding any further computation rule.
