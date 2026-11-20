# Local main handoff for foundations and face-indexed nerves

Date: 2026-11-18
Status: development baseline for parallel work. The nerve research goal is paused.
Source: `goal/strict-functor-duality-v3.2` through `f9a8ddb8`, plus this preservation checkpoint.
Previous local main: `1c54971f982f0bb2eb7f371ae9c3b31701376dd9` (the October foundations handoff).

`~/emdash1` fast-forwarded to `b30eae64` on `main`. The subsequent checkout
verification records evidence for the same mathematical and executable sources.
The later merge `776927cf` integrated the Homd communication and canonical
notation on local main. It changed documentation. For the decisions leading
to the face-indexed scope, the original higher-cell control and the
confluence worktree boundary, see the [nerve retrospective](EMDASH_NATIVE_NERVE_RETROSPECTIVE_2026-11-20.md).
For the remaining repository checks, the [phase two handoff](EMDASH_REPOSITORY_READINESS_PHASE_2_HANDOFF.md)
records the phase-one checkpoint, resource measurements and restart commands.

Start new worktrees from local `main`. The native entry exports the semicubical
and augmented semisimplicial comparisons at arbitrary internal dimension. Both
have whole encoders and decoders, actual inverse data, both inverse laws, and
action on faces, index Homs and Cartesian coefficients. Their contracts include
native-arrow reconstruction, tensor biclosure, terminal-join universality,
whole family/action internalization and profiled inverse assembly. The derived
comparisons and their assumptions are inventoried in the
[public entry](../emdash2/emdash3_2_native_nerve_mvp.lp) and [promotion plan](EMDASH_NATIVE_NERVE_MVP_PROMOTION_PLAN.md).

The underlying foundations use strict functors and conventional lax transfors.
`Hom_Cat` is `Functor_cat`. Families and represented Hom use `Cat_cart`.
The dimension-one and total opposites have distinct higher actions. The direct
identity Homd ladder and defined FF-relative extension are described in
[Foundations](../emdash2/reports/EMDASH_FOUNDATIONS.md).

## What the checkpoint qualifies

| Scope | Evidence available to a new worktree |
| --- | --- |
| Native nerve library | The [installation manifest](EMDASH_NATIVE_NERVE_MVP_PROMOTION_MANIFEST.json) names 209 new theory/entry modules, seven reviewers and thirteen existing owners. The [public qualifier](../emdash2/examples/native_nerve_mvp_qualification.lp) covers all 216 new registered targets in its 275-input closure. |
| Broader native validation | The central diagnostic and the affected compiled consumers pass. The last full native CI attempt stopped after 66 passes at a transpose allocation failure. The unchanged target and reviewer subsequently passed with the existing 2 GiB / 90 s GC profile. The remainder of that run is unverified. [Integration record](../emdash2/audits/native_nerve_foundations/mvp_production_integration/transposes_profile.json) |
| TypeScript | The explicit forward Sigma-section repair is in `ddf405a7`. The last full run had 2,890 passes, 13 failures and 105 skips. The repairs in `9556f808` passed all affected scopes, including the native stress oracle. A green full shared run remains outstanding. [Frontend qualification](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/README.md) |
| Exposition | Book 0.11.0-dev, chapters 28–29, and overview 0.5.0-dev, §8.5, describe the MVP and its assumptions. Source, render and repeat PDF checks passed at `7b7e5e62`. The draft sources and [artifact hashes](../emdash2/audits/native_nerve_foundations/mvp_exposition/qualification.json) are tracked. |

The November 18 handoff check rebuilt the public qualifier from a fresh Git
export and passed in 735.993 s with 991,444 KiB peak child RSS, under the
existing 900 s / 2 GiB budget. Warning totals, term heads and rule-family
counts matched the November 17 source-only check. The receiving `main` checkout
also passed the registered MVP check on all 275 source inputs with its own
locally built checker in 710.552 s. Root typechecking passed. Three focused
frontend suites passed 22 tests with four optional skips.

<a id="starting-from-the-fast-forwarded-main"></a>
## Start a fresh math thread

Start from the actual branch, revision and local changes in the chosen
worktree. Read the [native SOP](../emdash2/AGENTS.md) and use the
[report index](../emdash2/reports/INDEX.md) to locate the mathematical owner
and its first consumer. For a fresh checkout bootstrap its own pnpm link
graph. For formal work, build and verify the [pinned batch checker](../toolchains/verification.json).

```bash
./scripts/bootstrap-worktree.sh
./scripts/emdash dev doctor --formal
python3 scripts/verification-toolchain.py build-batch
python3 scripts/verification-toolchain.py verify-batch
```

For a registered reviewer in a cold checkout, stage the source closure and
compile each missing parent at its own reviewed profile. The following example
checks terminal reindexing. Substitute the actual reviewer for the task.

```bash
batch_bin=$(python3 scripts/verification-toolchain.py batch-path)
PATH="$batch_bin:$PATH" python3 emdash2/scripts/check_staged_target.py \
  --fresh --compile examples/prof_reindex_terminal_normalization.lp
```

For the entire face-indexed nerve export, use
`PATH="$batch_bin:$PATH" bash emdash2/scripts/check_native_nerve_mvp.sh`.
That qualifier checks its full dependency closure from source. The
[TypeScript handoff](TYPESCRIPT_ELABORATOR_V3_2_HANDOFF.md)
identifies the frontend profiles that have transferred. The root hook, toolchain
builder, resource guard, LP target registry, native sources, book/article
sources and the correspondence draft `emdash2/tmp/EMAIL.md` all travel in Git.
The [October handoff inventory](../emdash2/audits/strict-default-action-boundary/RETAINED_AUTHORING.md)
records the earlier experimental material.

## Deferred research and recovery

- **Cubical degeneracies.** The [first-coordinate geometric audit](../emdash2/audits/native_nerve_foundations/geometric_first_faces_review.md) checks a split shape map and its face law. The [preserved native outer-coordinate experiment](../emdash2/audits/native_nerve_foundations/deferred_degeneracies/README.md) records the later source, its first failing assertion and the unexecuted geometric part. All-coordinate insertion, its index relations and compatibility with the comparison are open.
- **Simplicial degeneracies.** Implementing repeated vertices on the selected join shapes and native dependent fillers, including face and degeneracy relations on an enlarged index, remains future work. The installed index counts vertices and currently classifies injective monotone maps. [NF-4S](EMDASH_NATIVE_NERVE_FOUNDATIONS_ADAPTATION_PLAN.md#construction-architecture-and-required-outcomes)
- **Original varying higher cell.** The [Sigma-Hom diagnostic](../emdash2/audits/native_nerve_foundations/native_sigma_statement/README.md) records the open reconstruction and its resource diagnosis. Its historical replayer pins source bytes. From a checkout or Git export of `2fac79b6dc4a097b771bb459b9f26c0dc50ee2fe`, `python3 emdash2/audits/native_nerve_foundations/native_sigma_statement/replay.py --mode graph-induction --assemble-only` reconstructs the 67-input case and `--mode right-6g --assemble-only` reconstructs the 82-input case. The first proof still has an open constructor equation. The second qualified map admission at its original carrier. These two assemblies were recovered from Git during this handoff.

The [handoff verification](../emdash2/audits/native_nerve_foundations/mvp_production_integration/main_handoff.json)
records the preservation inventory and validation. The Git-tracked sources
are sufficient for the public API and the selected research replays. A local
supplement keeps 1,161 additional distinct experimental payloads from three
ignored probe directories. It lives under `emdash-handoffs/native-nerve-supplement-f9a8ddb8-20261118.tar.gz`
inside the shared Git directory (`git rev-parse --path-format=absolute --git-common-dir`).
The verification record gives its SHA-256. Inside the archive, `INDEX.json`
maps hashes to original paths, and each `blobs/<sha256>` entry holds the
corresponding original bytes. All entries were read back and verified. To
move this optional historical supplement to another machine, copy the archive
separately from the Git clone.

Historical replayers that check the executable digest expect the November 17
checker (`94dc5576…`). The receiving checkout built and verified the same Git
source and patch with executable digest `a1bd42c7…`. For an exact historical
execution, the shared Git directory also holds `emdash-handoffs/lambdapi-batch-94dc5576-20261118.tar.gz`.
Restoring it into an empty cache and running `python3 scripts/verification-toolchain.py verify-batch --directory <restored-cache>` verified the original build.
Use that cache in the historical worktree when the replayer pins the binary.
Source assembly with `--assemble-only` is independent of this executable.

Local logs, compiler objects, generated source trees and node_modules belong
to their individual worktrees. The [consolidated plan](EMDASH_STRICT_FUNCTOR_DUALITY_FOUNDATIONS_PLAN.md)
and [follow-up ledger](EMDASH_STRICT_FUNCTOR_DUALITY_FOLLOWUP_LEDGER.md)
retain the open work for an explicit resumption.
