# Codex and Antigravity in the same worktree

Start either `codex` or `agy` at the Git root or inside a package. Both use
the repository's `AGENTS.md` files. Read the nested SOP for the files in
scope. One CLI can carry a task through design, implementation, validation
and self-review. Install the second CLI when someone will use it.
Each worktree must contain the hook definitions and scripts for the agents
used there. Host plugin installation is shared across worktrees.

## Hand off a design or change

1. The author records the task, decision to review, worktree, branch and
   `git rev-parse HEAD` in the existing plan or handoff message. For a dirty
   worktree, list the affected paths, including untracked files. Record the
   relevant patch or content hashes if editing will resume before review.
2. The reviewer opens that worktree and reads the applicable SOP and plan.
   For a design, check assumptions, owners, alternatives and the proposed
   acceptance test. For an implementation, inspect `git status --short`,
   `git diff --cached`, `git diff` and the named new files. Reproduce the
   focused check for a disputed finding. Keep one writer for a shared file.
3. The reviewer returns findings with file locations, evidence, any checks
   they ran and the revision or patch they actually examined. The writer
   records the disposition and checks for each fix. Either agent can take
   the next editing turn. Describe a solo pass as a self-review.

After Codex implements a change, open `agy --mode plan` in the same
worktree and adapt this review request.

> Review the changes to FILES against PLAN at REVISION, including the named
> untracked files. Inspect the diff and focused test results. Return findings
> in priority order with file locations. Leave edits to the author.

For the reverse handoff, open `codex --sandbox read-only` in the worktree
and give it the same request. For a design review, replace the diff with the
plan section and the decision the author needs. Carry the reviewer's conclusion
and any unresolved objection into the plan. Request another agent explicitly
when wanted. The hooks only archive and supply recovery pointers.

For a requested one-turn review, either agent can invoke its peer from the
worktree shell. Set `review_request` to the scoped request with the actual
paths and revision, then choose the command for the reviewer.

```bash
# Antigravity reviews a Codex design or patch
agy --mode plan --print-timeout 3m --output-format json -p "$review_request"

# Codex reviews an Antigravity design or patch
codex exec --sandbox read-only "$review_request"
```

Inspect the returned findings and any denied actions before recording the
review as complete. If the peer is unavailable, the author can continue
with the normal single-agent checks.

## Recover a decision

| Provider | Hook definition | Worktree-local archive | Command from the Git root |
| --- | --- | --- | --- |
| Codex | [.codex/hooks.json](../.codex/hooks.json) | `emdash2/tmp/ai-responses/` | `python3 scripts/infinity_codex.py` |
| Antigravity CLI | [.agents/hooks.json](../.agents/hooks.json) | `emdash2/tmp/ai-responses-antigravity/` | `python3 scripts/infinity_antigravity.py` |

Append `list --limit 5`, `latest-id --session SESSION`, `resolve ID`,
`show ID` or `verify` to either command. On a fresh installation, inspect
`/hooks`, complete a short turn, look up its ID, and compare `show` with
the reply. Codex requires trust for the current hook definition. Both
adapters use the same Python standard-library archive writer, private file
modes, SHA-256 checks, immutable responses and per-provider indexes.

Use `infinity-codex:<session>:<turn>` or
`infinity-antigravity:<conversation>:step-<index>` to cite a decision.
Either CLI can run either reader. The prefix identifies its producer. If
the archive is in a different worktree, run the reader there or supply
`--archive-root PATH` before the subcommand. For handoffs across machines,
include the decision and evidence in the plan so the recipient can review it
without access to private history.

For a retrospective, identify a range by session and turn IDs. The Codex
archive contains completed final responses. A native rollout can also
locate visible user and commentary messages. Check the physical files
against the index when counts differ. `verify` checks the indexed hashes
and lists any response files lacking a sidecar. Use `verify --require-indexed`
when every physical response must be covered. Both modes are read-only.
The [post-0331 example](EMDASH_NATIVE_NERVE_RETROSPECTIVE_2026-11-20.md#coverage-and-local-replay)
shows two distinct finals with the same printed sequence number.

New report plans use `Infinity-Origin` and `Infinity-Decision-Responses`.
For a registered report, append a decision with the producer's command.

```bash
python3 scripts/infinity_antigravity.py annotate-plan --decision "$decision_id" emdash2/reports/PLAN.md
```

The first Antigravity annotation of a legacy plan converts its two
`Infinity-Codex-*` field names. Appending a decision retains the origin and
previous decision IDs. For root plans outside `emdash2/reports/`, put the ID
directly in the existing decision ledger.

## What the hooks capture

Codex supplies the final response in its Stop payload. Its existing resume,
compaction and prompt hooks supply recovery pointers. Google documents a
different Stop contract, with a conversation UUID, a transcript path,
a termination reason and idle status. [Codex hooks](https://developers.openai.com/codex/hooks)
and [Antigravity hooks](https://antigravity.google/docs/hooks/).

On the first invocation of an explicit user turn, Infinity Antigravity
records the minimum response step and supplies pointers for both archives.
This also covers `agy --conversation ID` resumes, which can skip
`SessionStart`. If the model yields while a command or subagent is still
working, the CLI can start another invocation at zero when the result
arrives. At the non-idle Stop the hook records the intermediate step number
and a hash of its text. At the new invocation it checks that checkpoint
against the same CLI transcript, allowing native system notifications on
either side of the invocation boundary. In a live background-task check on
`agy` 1.5.15, both Stops reported `NO_TOOL_CALL`. The idle flag changed
from false to true, and the archive captured the terminal reply once.

On a successful, fully idle Stop the hook saves the terminal model response's
`content` exactly. The transcript step supplies the stable lookup key because
`executionNum` can reset. The adapter reads up to 16 MiB from the tail and
accepts the documented `transcript.jsonl` or the observed
`transcript_full.jsonl` in the CLI's conversation directory.

Google's public hook contract describes event fields. In a fresh and a
resumed turn on `agy` 1.5.12 (2026-11-19), the CLI reported `NO_TOOL_CALL`
and a terminal `MODEL / PLANNER_RESPONSE / DONE` row. The adapter recognizes
that row. If a final is missing, truncated, malformed or from an unknown format,
check the hook stderr and the private `events.jsonl`. A duplicate Stop
preserves the first response. Conflicting content for its ID produces a
diagnostic. Only the final content field is copied. Prompt, reasoning and
tool records stay in the native transcript. CLI sessions spanning other workspace roots
are outside this capture scope.

For an interrupted session, inspect its entries in the archive's private
`events.jsonl`. New entries record the CLI's stop reason, idle flag and
error presence when available. Older `incomplete_stop` entries combine
several outcomes. A quota error or cancellation disarms the execution.
A subsequent explicit user message starts a new boundary in the resumed
conversation. A process exit can occur before a Stop is delivered. The
presence of a model text row or a `GOAL_COMPLETE` marker alone cannot
establish completion. For historical recovery, compare the full native
row with the recorded Stop and the following turn boundary. Backfilled
files use their recovery time for `captured_at`.

The hook regression tests run without an agent login.

```bash
make -C emdash2 infinity-codex-test infinity-antigravity-test
```

## CLI setup and optional tools

Use `agy update` and `agy --version` for the installed release. The CLI runs
independently of the Antigravity desktop app and standalone IDE. Install a
desktop surface if you want its editor or graphical review interface. The
repository adapter targets the CLI's conversation directory. [Google downloads](https://antigravity.google/download)
and [workspace customization discovery](https://antigravity.google/docs/customization-discovery/).

| Need | Antigravity entry point |
| --- | --- |
| Help using Antigravity | Built-in `/antigravity-guide` searches the official product guide. [Guide command](https://antigravity.google/docs/commands/antigravity-guide/) |
| Help writing hooks, rules or plugins | Built-in `/agy-customizations` loads the customization reference. [CLI commands](https://antigravity.google/docs/cli/reference/) |
| Look up Codex hooks or OpenAI APIs from Antigravity | Register OpenAI's public documentation server with `agy mcp add --type http openai-developer-docs https://developers.openai.com/mcp`. It allows anonymous access. [OpenAI Docs MCP](https://developers.openai.com/learn/docs-mcp) |
| Search Google developer and Gemini API documentation | Google's `retrieving-developer-knowledge` skill and Developer Knowledge MCP server. [Official skill](https://github.com/google/skills/tree/main/skills/developers/retrieving-developer-knowledge) and [CLI connection instructions](https://developers.google.com/knowledge/mcp?tab=google-antigravity) |
| Work with local Emdash mathematical data | Install the [Emdash plugin](../plugins/emdash/README.md#local-antigravity-installation). Both CLIs use the same algebra skill and Node MCP server. |

Use the personal Antigravity MCP configuration for Google credentials and a
quota project. The documented Google-credentials setup requires Application
Default Credentials, the Developer Knowledge API enabled in the selected
project, and permission to use it. In `agy`, `/mcp` reports the actual
connection and tool list. `agy mcp list` reports configured servers. A local
Emdash installation can run independently of Google documentation access.
The repository's `emdash-cloud` companion uses an authenticated GetPaidX
connection. Local recovery and peer review work without that service.
