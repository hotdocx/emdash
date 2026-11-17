# Native nerve MVP owner integration audit

Date: 2026-11-17 UTC
Status: MVP/independent/owner scope qualified; production compatibility open
Plan: [MVP promotion](../../../../docs/EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md)
Review: [existing-owner decisions](OWNER_REVIEW.md)
Evidence: [exact execution records](verification.json)

This audit prepares the qualified nerve export set for production and tests
its changes to eight existing owners against unchanged production consumers.
The parent [extraction](../mvp_extraction/README.md) and the complete 273-input
MVP/independent-reviewer/owner scope are qualified. The latter passes in
365.319s / 1,079,412 KiB at 900s/2GiB, receipt
`20261117T030059Z-86992bfbb7b743b9a75e28652238b139`.
Production compatibility is not qualified: the central consumer allocation-fails
while exact unchanged production passes. Do not promote the overlay based on
the nerve interaction pass.

## Reproduction

From the Git root:

```bash
python3 emdash2/audits/native_nerve_foundations/mvp_owner_integration/prepare.py
```

The command creates an ignored package and prints its absolute path. It
verifies the parent extraction, each owner edit, production dependencies and
prepared module headers. It edits no production file and runs no checker.
Use the repository guarded runner and pinned checker for the selected target;
`verification.json` records exact flags, source hashes, runtime settings and
resource limits. Keep checks serial and subject reduction enabled.

The normal prepared package contains:

- `native_mvp_promotion_controls.lp`: the following independent reviewers,
  then owner controls and the public MVP, in that order; this shares import
  cost while keeping higher-data assertions before native-arrow η;
- `native_mvp_owner_controls.lp`: Sigma projection and existing section checks;
- `emdash3_2_checks.lp`: the unchanged central production consumer;
- `emdash3_2_native_nerve_mvp.lp` and `examples/native_nerve_mvp.lp`: the public
  export set and its interface observations;
- `examples/native_nerve_pre_eta_higher.lp` and
  `examples/native_nerve_pre_eta_square.lp`: original independent higher-data
  observations, before the native-arrow η interface; and
- the reviewed extraction modules with production headers.

## Controls and acceptance boundaries

| Preparation option | Purpose and recorded status |
| --- | --- |
| No option | Owner overlay; focused controls pass, central consumer allocation-fails at 4 and 6GiB. |
| `--trace-comma` | Original definitions with diagnostic type queries; localizes allocation after 103 definitions. |
| `--canonical-comma-family` | Unselected alias experiment; whole family agreement passes but nested section admission fails. |
| `--without-sigma-map-identities` | Unselected isolation control; omitting two identity rewrites does not fix allocation. |
| `--stable-section-owner` | Unselected control restoring the production section head and projections; core passes but central consumer still allocation-fails. |
| `--comma-link-formation` | Type formation passes at 4GiB, preserving preceding definitions and central import order; original body checking remains unresolved. |

The canonical-family and identity-removal controls do not change the selected
candidate. The stable-section control does not repair the central allocation.
The formation control truncates the module after the declared type and a type
query: it supplies no map to the production theory. Each edit has before/after
fragments and exact input/output hashes.

The higher reviewer preserves the original typed whole-action assertion and
normalization query. The two additional direct Ω-equality assertions in
`pre_eta_assertion_review.json` failed inferred-carrier comparison and are not
part of the MVP acceptance contract. No original successful observation is
replaced by either failed experiment.

The initial combined reviewer replay passed the higher action and its original
Ω normalization, then exposes an extraction scoping error in the square
reviewer. Its six assertions originally lived beside a protected helper; five
reference that helper explicitly. `square_owner_checks_edit.json` restores
all six unchanged assertions at their original semantic owner, before η.
The corrected complete replay passes. The external reviewer imports that
owner, and the helper remains protected. This does not qualify the separate
stronger inferred-carrier equality or full raw moving-cell reconstruction.

Replay this audit when changing one of the reviewed owners, the existing
consumer at the recorded failure boundary, or the extraction source snapshot.
The immediate task is production compatibility; broad normalization redesign
and full raw moving-cell reconstruction remain separate work.
