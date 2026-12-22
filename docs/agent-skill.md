# The agent skill and hooks (C24)

Agents should use Mochi correctly and cheaply without being told how: no git, land when
done, and on a flag the one right next step, acting on the report instead of re-reading
files. `tools/agent/` provides one skill and one hook script for Claude Code, Codex and
OpenCode, and an installer.

| File | What it is |
| --- | --- |
| `skill/mochi/SKILL.md` | The skill, the one source: the loop by example, what each exit code means and what to do. Its `<!-- session -->` block is what the hooks inject at session start. Every harness reads this format (`name`/`description` front matter). |
| `mochi_hook.py` | The hooks, one script for all three harnesses (below). |
| `opencode/mochi.js` | The OpenCode plugin: runs `mochi_hook.py` from OpenCode's plugin events. |
| `install.py` | `install.py claude\|codex\|opencode\|all [--home DIR] [--uninstall] [--dry-run]`. |
| `hooks_test.sh` | Checks every hook mode on real `mochi` output, the OpenCode plugin under node, and the installer. |
| `eval/` | The before/after measurement below (`setup.sh` task, `run.sh` one session, `meter.py`). |

## The hooks

| Mode | Claude Code | Codex | OpenCode | What it does |
| --- | --- | --- | --- | --- |
| `session` | SessionStart | SessionStart | `experimental.chat.system.transform` | Inside `ws/NAME`: the skill's session block, NAME filled in (5 lines). Elsewhere nothing. |
| `pre` | PreToolUse (Bash) | PreToolUse | `tool.execute.before` (bash) | Refuses `git` inside a workspace or a Mochi store (exit 2), naming the mochi command for status, commit, log and rebase. `git -C elsewhere`, `git --version` and `git diff --no-index` pass, as does anything under a real `.git`. |
| `post` | PostToolUse | PostToolUse | `tool.execute.after` | Suggests the next command and reports changes to a tracked conflict after tools. |
| `stop` | Stop | Stop | `session.idle` (sends one prompt) | If the workspace has files newer than its last landing and `mochi workspace status` confirms edits, blocks the stop once with the land command. Never twice in a row. |

Install, per harness (only these files are written; uninstall restores the configs exactly):

- all: `~/.local/share/mochi/agent/mochi_hook.py` and `skill/mochi/SKILL.md` (the hooks' copy).
- claude: `~/.claude/skills/mochi/SKILL.md`; in `~/.claude/settings.json`, the four hook
  entries whose command runs `mochi_hook.py`, and nothing else.
- codex: `~/.codex/skills/mochi/SKILL.md`; in `~/.codex/config.toml`, one block between
  `# >>> mochi agent hooks` and `# <<< mochi agent hooks <<<`, appended last the first time
  and replaced in place after that, so the trust keys of the hooks already there
  (`config.toml:stop:0:0`, by position) do not move. The installer never writes
  `[hooks.state]`: **Codex runs the hooks only after a person approves them once in Codex's
  hooks review screen** (board C24-D1, Kiran).
- opencode: `~/.config/opencode/skills/mochi/SKILL.md` and `plugins/mochi.js`.

The installer refuses a `settings.json` that is not JSON, or a `config.toml` that would not
parse, and touches nothing then.

## Client changes (shell only, `spec/Main.lean`)

Two traps that cost agents calls, fixed in the client:

- **Run from inside the workspace.** Run inside `ws/NAME`, `mochi conflicts` used to read the
  workspace's own `.mochi` as a store and answer "nothing to resolve", exit 0, even with items
  open on `main`. `land NAME` failed with "not a workspace". Now any workspace command
  started inside `ws/NAME` runs from the store's directory, before taking the lock, as if
  started there.
- **The workspace remembers its remote.** `workspace new NAME --remote URL` writes
  `ws/NAME/.mochi/remote`. A workspace command given without `--remote`, where there is no
  local store, uses the named workspace's remote, else the remote of the workspace it was
  started in, else `MOCHI_REMOTE`. Before, it answered "no .mochi here".

Neither touches `spec/Mochi` or a proof. `tools/remote_test.sh` checks that a remote
workspace records its URL and otherwise equals the local one.

## The conflict flow (corrected)

After a conflicted landing, the agent's workspace is based on its own landing. A `resolve`
from there conflicts again (exit 5, and it prints `flags: clean`). The previous skill said
to edit and resolve there. The flow that works is: `mochi refresh NAME` (the workspace moves
onto `main`, conflicted files are written as one side, and each side is in
`.mochi/conflicts/PATH.CHANGE`), write what both meant, run the tests, and then
`mochi resolve F<n> L<c> --workspace NAME`. `hooks_test.sh` runs this flow.

## Coordinated agent sessions

With current clients the post-tool hook checks the conflicted landing's ID and
asks the agent to claim it. Set `MOCHI_COORDINATE=1` for automatic claims on
direct `mochi land ... --json` or `../bin/land` calls returning a matching
workspace. The worker must run inside its workspace, stay there to resolve, and
use a remembered remote or local store. Keep multi-command shells and explicit
remote overrides manual. Set `MOCHI_COORDINATE=0` for legacy prompts. Older
clients without a status command keep the old flow by default.

The hook tracks one landing seed per working workspace in
`.mochi/agent-watch.json`. It stores IDs, status, owner and a near-expiry
timestamp. Even after a successful resolve the winner checks its original
landing for missing or uncertain edits. The hook polls
that group after tools and at stop, also after an OpenCode edit or read.
It reports changed ownership, expanded IDs or resolution on the next tool result.
A single poll times out after four seconds. A running model step or tool
cannot be interrupted. A waiting agent can use `mochi conflict wait L5
--workspace a3 --timeout 30 --json` for bounded blocking. An agent holding
the claim must renew and release it explicitly. No hook refreshes files,
resolves a conflict, deletes work or infers success from silence.

New OpenCode arm C runs automatically enable coordination when the selected
client advertises `mochi conflict claim`. Pass `--no-coordinate` to
`prepare_run.py` for the baseline or `--coordinate` to require support.
Older clients and existing run manifests keep the legacy flow. The isolated
harness needs a matching runtools copy. Preparation copies the plugin and hooks
into the run's bin directory. The role's `bin/agent` calls `runtools.py agent`,
which wraps OpenCode with `bin/agent-tools/opencode/coordinate.py`.
The wrapper preserves the config and adds a local plugin URL.

For standalone OpenCode 1.19.6 workers, pass
`--model zai-coding-plan/glm-5.4` to `prepare_run.py`. Each role then uses
`opencode run --format json --model zai-coding-plan/glm-5.4 "$prompt"`.
Omit the model with the interactive tmux driver. The JSON mode requires
a configured provider and existing sandbox setup.

For a fresh GLM pilot using the standalone container launcher, mount
`tools/agent` read-only at `/agent` in each C worker and use this command
in place of the plain OpenCode invocation. Retain the existing timeout, sandbox,
provider, environment, and model configuration. Use the coordinated arm C prompt
from `prepare_run.vcs_prompt`. The plugin tells the agent to stay in its
claiming workspace. The pilot's `../bin/refresh` and `../bin/resolve` apply
to the current workspace.

```sh
python3 /agent/opencode/coordinate.py /opt/bin/mochi run --format json --model zai-coding-plan/glm-5.4 "$1"
```

## Measuring a new run

Save one complete OpenCode `run --format json` log per worker, without stderr,
and the same run's `.mochi/events.jsonl`. Run the following from the repository
with `capture` pointing to the capture directory. Include scratch workspace names
after the originating workspace. Assign each alias once.

```sh
python3 tools/agent/eval/coord_metrics.py \
  --events "$capture/w1s00-2C/mochi/.mochi/events.jsonl" \
  --worker "a1=$capture/w1-w1s00-2C-a1.log" \
  --worker "a2,a2r,a2s=$capture/w1-w1s00-2C-a2.log" \
  --worker "a3,a4=$capture/w1-w1s00-2C-a3.log"
python3 tools/agent/eval/coord_metrics_test.py
```

The report gives per-worker time, tool calls, input, output, reasoning,
cache reads, cache writes and provider totals. Times are milliseconds.
`step_ms` sums complete step intervals. `tool_busy_ms` takes the union of tool
intervals. A mixed step stays in one bucket. Missing usage or an incomplete
log is an error. Keep clocks synchronized across the store and workers.

- `blocked_attempt` covers steps containing only refused resolves of closed
  or held items. A legacy unknown ID counts only with an earlier receipt for
  all requested IDs and no subsequent conflicted landing before the call.
  Successful already-resolved checks are separate. Repeated calls overlap
  earlier requested IDs within that worker and can be legitimate.
- A candidate window starts at a conflicted landing closed by a different
  worker and ends at a matching notice, closure response, or the log end.
  It counts whole steps limited to reads, edits, diffs and fresh workspaces.
  Split these at the resolution time. Edits after closure are counted individually
  even if their step began earlier. Independent work may fall in the window.
- Shell tests, status calls and other work including review stay separate.
  Command latency covers direct shell tools only, including wrapper overhead.
  Compound shells containing a resolve get a count without attributed
  command latency. Internal hook subprocesses have no separate OpenCode event.

On the archived run the analyzer reproduced all three workers' totals.
Regex had one refused retry. Two edits occupied one complete candidate step
after closure (5,524 ms, 72,168 tokens). Three earlier steps, including one
spanning closure, used 45,832 ms and 200,025 tokens. Five edits started
after closure. The broader retrospective below also includes manual diagnosis
after the failed retry. Avoid interpreting any bucket as realized savings.

## W1 2C replay

Run `sh tools/agent/hooks_test.sh` after building the client for an isolated
three-workspace integration test. Run `python3 tools/agent/eval/replay_glm2c.py`
with Node and Python 3.11+ for the recorded workload and paired plugin checks.
No model account is needed. The sanitized fixture contains the event times,
IDs, action categories and step counters. To regenerate, run
`python3 tools/agent/eval/extract_glm2c.py CAPTURE_DIR` on a copy of the pilot
directory. It reads pilot.out, the 2C events journal and the a3 OpenCode log.
It checks Regex's full 2,278,654-token sum against the pilot's agents.csv.

OpenCode 1.19.6, GLM-5.4, Mochi 1990, W1-s00, AWS, one team.
Regex landed L5 at 421.216 s. Phone in a2s resolved F467, F2004, F4006,
L3 and L5 in change 7 at 491.819 s. Five of six Regex edits started after
closure. The first post-closure tool finished at 492.165 s. The retry ran at
513.334–513.510 s and returned unknown F467. Last step at 604.632 s.
The 112.813 s since closure includes useful validation and waiting.

| Regex work | Steps | Tools | Step seconds | Tool seconds | Input | Output | Cache reads | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Failed retry alone | 1 | 1 | 1.662 | 0.176 | 327 | 167 | 72,128 | 72,622 |
| Candidate duplicate steps wholly after closure | 7 | 8 | 24.518 | 0.282 | 7,378 | 2,556 | 512,064 | 521,998 |
| All candidate duplicate steps | 11 | 17 | 72.825 | 0.444 | 16,829 | 7,910 | 757,568 | 782,307 |

Rows overlap. Count entire model steps devoted to the scratch workspace,
reads, diff, edits, retry and ensuing command diagnosis. Exclude tests,
verification, conflict listings and the final answer. The post-closure subset
also excludes a four-edit step spanning closure. Step seconds sum OpenCode's
step start to finish intervals. They omit inter-step gaps. Tool seconds are
included in step time. Cached tokens are part of reported totals.

The paired replay feeds the same land command to the legacy and coordinated
hooks. The latter receives simulated contention then a preserved closure. Only
under the assumption that Regex follows both notices and needs no recovery,
removing the 11 candidate steps leaves 11 of the 22 observed post-land steps,
10 tool calls and 828,649 tokens. That scenario skips six edits and one retry.
The replay cannot measure new inference, coordination, review or waiting costs.
A missing or uncertain result requires inspection. No live model speedup follows.

Run `python3 tools/agent/eval/conflict_hooks.py 7` for seven alternating
pairs against the same local binary with separate private stores. On the MBP,
median milliseconds including Python startup and local client work were

| Hook after | Legacy | Coordinated |
|---|---:|---:|
| First conflicted landing | 52.41 | 61.56 |
| Second conflicted landing | 52.40 | 52.78 |
| Successful resolution, winner | 30.15 | 52.64 |
| Tool after closure, other worker | 30.51 | 52.94 |

An unchanged poll took 52.06 ms. The legacy closure hook gave no notice.
Both coordinated workers received change 6 and an uncertain result.
The waiting worker kept its local edit. Before the winner check, a separate
seven-pair run measured 112/88 and 90/74 ms on the first and second landings
and 49/84 ms on the waiting worker's next tool. Machine load varied widely.
No stable speedup is established.

The offline test checks the launcher, plugin callback on an edit, restart
between hook invocations, group expansion, expiry and uncertain or incomplete
results. OpenCode 1.18.30 listed the plugin in its resolved config. An isolated
run with a local stub failed constructing the system prompt even with plugins
disabled. The Node test exercises plugin callbacks directly. A full OpenCode
model session with coordination remains unmeasured.

## Measured (2026-12-10, one run per arm, 0.81M tokens in all)

The task (`eval/setup.sh`) is E1-shaped and small. Agent `dev` adds `slugify` to a three-file
Python package, exports it and tests it. Meanwhile `bob` has already landed `titlecase` on
the same import line and the same file end, so dev's landing is always conflicted. The
prompt is the same in both arms, and its only Mochi sentence is "This project uses Mochi for
version control (the `mochi` command), not git ... land it as agent `dev`". Each arm ran as
one interactive Claude Code session (Opus 5.5, auto mode, `--setting-sources project`, no
MCP, no API key, from `eval/run.sh`). Both arms used this change's client. *before* had no
skill and no hooks. *after* had the skill (as a plugin dir) and the hooks from the
settings.json that `install.py claude` writes. `eval/meter.py` counts the tokens and the
mistakes.

| | before | after |
|---|---|---|
| model calls | 13 | 7 |
| tokens (input + output + cache) | 533K | 275K |
| `mochi --help`, `merge-heads` improvised | 3 | 0 |
| mochi commands that failed (exit 1/2) | 2 | 0 |
| resolve that could not close (resolved in its own workspace) | 1 | 0 |
| whole-file re-reads after the report | 4 | 2 (after `refresh`, to see which side the file holds) |
| git commands | 0 | 0 |
| outcome | landed; main has both; nothing open | landed; main has both; nothing open |

Both arms got it right in the end, but *before* paid for working it out. It ran `mochi --help`
twice and read `.mochi/` and the log. It resolved in its own workspace (conflicted again,
as the old skill would have had it do), then improvised `merge-heads`, `refresh` and a second
resolve. *after* did land, refresh, merge, resolve with the ids, and stopped: half the calls
and half the tokens. One run per arm on one task is an illustration, not a result.
Neither arm tried git, because the prompt said not to. The `pre` hook is for the case where
nothing says so, and `hooks_test.sh` checks it.

## Why (E1 pilot, arm C)

The pilot's Mochi arm used 4.20M tokens to the git arm's 2.05M (`docs/e1-agent-ux.md`). Cost
is model calls times context (about 40-80K tokens a call), so what the skill and hooks aim
at is calls: the calls spent finding out what to do (the resolver read the harness's source
and ran `strings` on the binary), the calls spent re-reading what the report already showed
(listing and diffing `.mochi/conflicts`), and the calls a wrong step costs (a resolve that
cannot close, a git command, a missing `--remote`).

## Resolve retry JSON

A fresh resolve reports its effects in `committed`, `change`, `wrote` and
`removed`. A known closed retry returns `already_resolved`, false, null
and empty path lists. An exact retry can identify `replayed_change`.
Inspect `resolved_by`, `resolutions`, `remaining` and `reconciliation` before
continuing. A closed retry never updates workspace files. If an edit is not
preserved, `mochi conflict inspect` says whether the resolution or a later
landing changed it. See
[conflict coordination](conflict-coordination.md) for examples and exits.
