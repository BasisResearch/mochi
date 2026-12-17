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
| `post` | PostToolUse (Bash) | PostToolUse | `tool.execute.after` (bash) | After a flagged `land`, or a `refresh`: one line with the next command and its ids (after a conflict it looks up the `F` ids with `mochi conflicts --json`, which the land report does not carry). It does not repeat the hunks: the report has them. |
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

## Resolve retry JSON (Kiran approved, 2026-12-17)

A successful `mochi resolve --json` reports what this attempt actually did.
`committed` says whether it appended to the store; `change` names this attempt's
new landing, or is null. `wrote` and `removed` list the full workspace paths
written or removed, including workspace metadata and recovery copies. On an
idempotent replay, `committed` is false, `change` is null and `replayed_change`
names the earlier landing. The attempt may still acknowledge that landing by
writing its base and reads files; those paths appear in `wrote`. Use `exit`,
`resolved` and `open` to decide whether the resolve succeeded.

Refused resolves retain their effect-free error replies. These fields do not
change `land` replies or the text output.
