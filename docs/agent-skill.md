# The agent skill and hooks

Agents in a Mochi workspace need four commands, and they need the report of a flagged landing in a form they can act on without re-reading files or the docs. `tools/agent/` provides that for Claude Code:

| File | What it is |
| --- | --- |
| `skill/mochi/SKILL.md` | The skill: land, then refresh or resolve, in about a dozen lines. Copy it to `~/.claude/skills/mochi/` or a project's `.claude/skills/mochi/`. |
| `mochi_hook.py session` | SessionStart hook: inside a workspace, five lines of context with the commands, filled in with the workspace's name. Outside a workspace it prints nothing. |
| `mochi_hook.py post` | PostToolUse hook (matcher `Bash`): after `mochi land`, `resolve` or `refresh` (or a wrapper that prints their JSON), the flags, the hunks and the exact next command. It adds nothing after a clean landing, or after any other command. |
| `settings.json` | The hook entries for a Claude Code settings file (`MOCHI_TOOLS` is this repository's `tools/`), and `MOCHI_AUTO_UPGRADE=1`: a client refused by a newer remote upgrades itself and runs the command again (`docs/mochid.md`, "Client upgrades"). |
| `hooks_test.sh` | Checks both hooks on real `mochi` output. |

`MOCHI_CMD=../bin` shows the commands as a harness's wrappers (`../bin/land`), and `MOCHI_REMOTE=URL` adds `--remote URL`.

## Why (E1 pilot, arm C)

The pilot's Mochi arm used 4.20M tokens to the git arm's 2.05M. Cache reads were 96% of them, so the cost is the number of model calls times the context, about 40-80K tokens per call here. What added calls:

- About 2.3M tokens went to flags that `mochi resolve` could not close: a resolve had re-created the conflicted files under new keys, and the flags named the old keys. Two agents and the resolver re-checked `main`, re-ran tests, read the harness's source and ran `strings` on the binary. This is fixed in the engine (`Agent/Resolve.lean`), with no change to the protocol.
- About 0.68M tokens went to real textual conflicts. All three tasks appended a class to `_other.py` and edited the same import line in `__init__.py`. Arm A paid about 0.57M for the same conflicts. Two to three of those calls per agent listed and diffed the sides under `.mochi/conflicts/`, which the report now carries.

All three stale flags in the pilot (L3, L5, L7) were true at any granularity. Each agent had printed the whole file (`cat`) or the conflict sides, and pytest imports every module. L7 also caught a real loss: a3fix's resolution of the conflict had dropped `IsPhoneNumber`.
