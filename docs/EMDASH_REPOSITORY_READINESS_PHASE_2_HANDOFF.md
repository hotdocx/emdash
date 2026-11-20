# Phase two handoff for repository readiness

Phase one closed on local `main` on November 20, 2026. Its maintenance
checkpoint is `504a263df0fe3af5d1b8372e28625406279457ae`. The preceding nerve retrospective and plan
consolidation are in `05bde5ad`, and the dual-CLI recovery setup is in
`371d2222`. A new math thread can take an independent task from this
checkpoint. Use the [foundations handoff](EMDASH_FOUNDATIONS_MAIN_HANDOFF.md)
and [native SOP](../emdash2/AGENTS.md) for mathematical authority.

## What phase one checked

- The repository doctor found the formal and print prerequisites. The local
  batch checker verified at SHA-256 `a1bd42c79a67e0a138dbad7d9e695032bbda9df03e7d38b6594d642de5617f2a`.
  The registry and source-health inventory cover 1,604 targets. All 229
  installed nerve files match the [promotion manifest](EMDASH_NATIVE_NERVE_MVP_PROMOTION_MANIFEST.json).
- Whole-tree document hygiene, tooling, workspace checks, test registration,
  TypeScript typechecking and lint passed. The five focused CLI suites passed
  51 tests. The full-tree docs and tooling receipts are
  `docs-20261120T105919Z-3bfc117139954835964c0b813894c063` and
  `tooling-20261120T105919Z-0a23e3e58c634768b2ddac38e34122ce`.
  A real benchmark evaluated a relative run file from outside the
  checkout. The packed package installation, release preflight and standalone
  reviewer build passed.
- The current 0.11.0-dev book passed its local render, PDF and font checks at
  426 pages and 18 embedded fonts (local PDF SHA-256
  `d0cb07f9c9eabaaf48707781428d2b0cf3f987f51ed3138ab0414494c62580be`). The checked-in PDF remains 0.10.2-dev.
  Its retained Markdown was reproduced with the assembler at `bc37e5fc`,
  then regenerated with one portable audit citation and one code span.
- Codex and Antigravity recovery tests passed. `verify` identified the known
  unindexed October 28 response 0332. Its file is preserved. `verify --require-indexed`
  makes missing coverage an explicit failure for reviews that require it.
  [Archive coverage](EMDASH_NATIVE_NERVE_RETROSPECTIVE_2026-11-20.md#coverage-and-local-replay)

## Resume the outstanding checks

Start at the Git root. Check the actual worktree and ancestry. In a fresh worktree run
`./scripts/bootstrap-worktree.sh` and `python3 scripts/verification-toolchain.py build-batch`
before verifying the batch checker. Local runtime receipts
live under `emdash2/logs/check-runs/` and `emdash2/logs/devops/` in the phase-one
worktree. Supplemental build and stage logs are in
`emdash2/logs/devops/readiness-504a263d/`. A fresh checkout can reproduce
the checks directly from Git.

```bash
git status --short --branch
git merge-base --is-ancestor 504a263df0fe3af5d1b8372e28625406279457ae HEAD
./scripts/emdash dev doctor --formal
python3 scripts/verification-toolchain.py verify-batch
batch_bin=$(python3 scripts/verification-toolchain.py batch-path)
```

1. **Finish the three-reviewer formal smoke gate.** Inspect available memory
   and competing workloads. The gate prepares the arrow-diagram dependency in
   a fresh package and checks the original arrow, terminal reindexing and
   Freyd reviewer files. Its cumulative budget is 900 seconds. Its final
   Freyd reviewer has a registered 6 GiB / 180 s profile. Phase one observed
   roughly 4–5.6 GiB available to the whole host. A diagnostic at a lower
   2 GiB cap exhausted allocation after about 130 seconds. The full smoke
   gate at its registered profile remains unqualified.

   ```bash
   free -h
   PATH="$batch_bin:$PATH" ./scripts/emdash dev check --gate formal-smoke
   ```

   The cold arrow run timed out during the core import at 90 seconds. The core
   alone passed under its existing 2 GiB / 180 s profile in 143.158 seconds.
   With the final fresh-package command, arrow diagrams passed in 12.406 s
   (receipt `20261120T105951Z-118b9abc72af44ffa9c9aa3bc2c11460`) and
   terminal reindexing passed in 7.886 s
   (`20261120T110009Z-0fd24dae69f548db86c101b8483d2012`). Both used their
   registered 2 GiB / 90 s reviewer budgets. The 2 GiB Freyd diagnostic is
   `20261120T103221Z-1d72957bc7d24a8fbe1fe35b5d93fdaf`.
   In a separate Freyd dependency investigation, the terminal-adjunction observations
   owner failed at 2 GiB and passed at 3 GiB on the same 100 inputs. Its
   registry entry now selects that measured profile. The 261-module Freyd
   source closure still needs its end-to-end reviewer result. If investigating
   individual parents with `--fresh --compile`, one native snake-pairs owner
   has a distinct 8 GiB profile. [Resource controls and receipts](DEVOPS.md#resources-and-receipts)

2. **Qualify the full shared TypeScript suite.** The last complete historical
   aggregate had 2,890 passes, 13 failures and 105 skips. All thirteen
   received passing focused dispositions. Phase one ran the focused CLI
   tests, typecheck and lint. A clean final exit from the full suite is still
   needed. The historical 3 GiB worker replay used a 4 GiB no-swap process
   group, a 128 MiB file limit and a 7,200-second outer deadline. The
   configured DevOps TypeScript gate currently allows 3,600 seconds. Keep
   the two execution profiles distinct. Run the recorded standalone profile
   separately from high-memory native checks, on a host with headroom.

   ```bash
   systemd-run --user --scope --quiet --collect \
     --property=MemoryMax=4G --property=MemorySwapMax=0 \
     prlimit --fsize=134217728:134217728 --core=0:0 -- \
     timeout --signal=KILL 7200s env NODE_OPTIONS=--max-old-space-size=3072 \
     ./scripts/pnpmw run check:ts
   ```

   Save the complete log and terminal exit status. If a case fails, compare
   its actual owner and source pins with the [frontend qualification record](../emdash2/audits/pi_sigma_section_profile/frontend_requalification/README.md)
   before changing evidence or giving the suite a larger budget.

3. **Broader native CI is a separate qualification.** At the last integration
   attempt, 66 targets passed before a transpose allocation failure. The owner
   and its reviewer subsequently passed under a measured 2 GiB GC profile.
   For a later full run, use `PATH="$batch_bin:$PATH" make -C emdash2 ci`
   without a blanket 90-second override. Record any first failed or unreached
   owner. [Native integration record](../emdash2/audits/native_nerve_foundations/mvp_production_integration/transposes_profile.json)

The confluence worktree has its own uncommitted research. Degeneracies and
raw higher-cell reconstruction remain paused. The optional Google Developer
Knowledge lookup can be checked after the user confirms local Application
Default Credentials are ready. The mathematical checks run independently
of that connection.
