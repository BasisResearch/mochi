# E1 arm C: where the pilot's tokens went, and what changes

Pilot run pair `e1-pilot-{A,C}-W1-k3-s00-r0` (CooperBench dirty-equals task 43, features 3, 5 and 8, three Claude Code agents and a resolver). Measured from the transcripts on the box, deduplicated per message id.

| | Arm A (git) | Arm C (Mochi) |
|---|---|---|
| Total tokens | 2.05M | 4.20M |
| Cache reads | 1.89M (92%) | 4.02M (96%) |
| Model calls | 36 | 68 |
| Context per call | 41-67K | 40-80K |

Cost is roughly calls × context: the first call already carries about 41K tokens of system prompt and tools. Fewer calls is what saves tokens.

## Arm C by phase

| Phase | Tokens | Calls |
|---|---|---|
| Feature work and first landing (a1, a2, a3), resolver idle | 0.96M | 18 |
| Real textual conflicts: all three tasks append a class to `_other.py` and edit the same import line in `__init__.py`. Listing and diffing the sides, merging, `resolve` | 0.68M (arm A: 0.57M for the same conflicts) | 11 |
| Flags that `resolve` could not close (L5, L7): re-checking `main`, re-running `resolve`, reading `runtools.py`, `strings` on the binary, handoffs and the resolver's whole session | **2.3M** | 39 |

**The 2.3M was a liveness bug, not imprecise flags.** a3fix's resolve of the conflicted files (change 7) re-created them under new keys (f467 → f5030, f2004 → f5114), as `snapshot` does with any conflicted file. L5 and L7 were flagged on the old keys, and `resolvedBy` required a later change to read those exact keys, which no change could do any more. Fixed in change 23 (`Agent/Resolve.lean`). A flagged key now counts as read again if the resolver read it, or, when it is no longer live, read the file now at the path the flag shows. Proved sound (`resolvedBy_sound`) and always attainable (`resolvedBy_complete`, `reread_dead`, `showKey_keyPath`). Replaying the pilot's store with the fixed binary: L5 and L7 are both resolved by change 9, a3chk's `resolve L7` (a3's 10th call).

**The stale flags were true.** All three (L3, L5, L7) hold at any granularity:
- L3 and L5: the agents had `cat` the whole `__init__.py`. a2 also printed lines 1-57 of `_other.py`, whose import line a1 and a3 changed.
- L7: a3fix read the conflict sides.
- pytest imports every module, so every test run reads every file whole.

**Measured at function/class level (lead's question, 2026-12-07).** Splitting each file at the reader's base into top-level blocks (each `def`/`class` with its decorators, and each module-level statement such as an import or `__all__`), the unseen changes touched:

| Unseen change (on base 1) | `_other.py` | `__init__.py` | `tests/test_other.py` |
|---|---|---|---|
| 2 (a1) | `from typing import …` (line 2); an insert after the last line | `from ._other import …` (line 21); an insert anchored on `__all__` | none |
| 3 (a3) | inserts anchored on lines 1-2 (`import re`); an insert after the last line | line 21; `__all__` anchor | an insert after the last line |
| 5 (a2) | line 2; an insert after the last line | line 21; `__all__` anchor | `from dirty_equals import …` (line 5); an insert after the last line |

No change touched an existing class. Every flag comes from module-level imports, which each flagged agent had read: a2 ran `cat __init__.py` and `sed -n 1,57p _other.py`, a3 ran `cat` on both files, and a3fix read and rewrote both whole. A per-block rule therefore raises L3, L5 and L7, and it would even if pytest's imports were not counted as reads. They were not false positives: each pair of changes edited the same import line, which is also why L3 and L5 were conflicted. The flags cost so much because of the resolution bug, not because the rule was imprecise.

L7 also caught a real loss: a3fix's resolution dropped a2's `IsPhoneNumber`, and a2 restored it in change 10. A per-function read set for Python gives the same three flags on this pilot (precision gain: 0 of 3). With the fanotify capture, reads are whole-file opens, so a finer read set would need a different read source (partial reads by the agent and no import of the module). That is a change to how arm C captures reads.

## Expected effect on the same pilot

| Change | Calls saved | Tokens saved (est.) | Needs a protocol change? |
|---|---|---|---|
| Resolution fix (change 23) | a2's calls 16-23, the resolver's 26 post-ticket calls, a3's handoff | about 2.2M | No: deploy the new `mochi` on the server (`deploy-from-mochi.sh`) |
| Hunks in the land report (change 24): `changed`, `sides` | the list/diff-the-sides call per conflicted agent (a2 call 8, a3 call 6) | about 0.12M | No: `bin/land` prints `mochi land --json`, so the fields reach the agent; the event log is unchanged |
| `mochi refresh` (change 24) | on a stale-only flag, `fresh` + checks become one call | 0 on this pilot (both flags were conflicted) | Yes, for arm C: needs a `bin/refresh` wrapper |
| Skill and hooks (`docs/agent-skill.md`) | turns spent finding out what to do next (the resolver read `runtools.py` and the binary) | not measured | Yes: hooks are the same in every arm |

With the first two, this pilot's arm C would land at about 1.9M tokens against arm A's 2.05M. That is one run, so it is an estimate, not a result.

## For the lead: protocol questions (nothing below has been changed)

`tools/experiment/PREREG.md` fixes the arms to differ only in the version-control paragraph and `bin/land`, with hooks the same in every arm. Each of the following would change the protocol and needs your decision and a dated PREREG commit:

1. **Deploy the fixed `mochi` before the first confirmatory run,** so every confirmatory arm-C run uses one binary. This is a tool bug fix, but the pilot ran the old one.
2. **`bin/refresh`** (runtools `refresh` → `mochi refresh <ws> --json`) for arm C. It is a new tool, beyond `bin/land`.
3. **SessionStart/PostToolUse hooks for arm C** (`tools/agent/`). These break "same hooks in every arm". A comparable alternative is a post-land hook in every arm: for git, the conflicting hunks after a failed rebase.
4. **Resolution means "seen", not "survived".** L5 counts as resolved by change 9, when `main` still lacked a2's code. This is the documented rule, unchanged here, and agents found the loss by running tests. H2's grader measures this.

The version-control paragraph may change. The current arm C text says `../bin/land` "moves this workspace onto the new `main`", which is not what happens: only the base moves, and the files stay the agent's. A draft that fixes that and mentions the report, with no new tools, of about arm A's length:

> Version control: this directory is a Mochi workspace started from `main`; it is not a git repository and git is not available. When your work is ready, run `../bin/land`: it records the workspace as a change and lands it on `main` (`mochi land`), which never blocks. It reports conflicts and stale flags (a file you read changed on `main` since you started), with the changed lines and both sides of each conflict, so you need not re-read whole files. `../bin/conflicts` lists what is open (conflicted files F<n>, flagged landings L<n>). To resolve, run `../bin/fresh <name>` for a new workspace `../<name>` on the current `main` (a conflicted file is written as one side), fix the files there, run the tests, and run `../bin/resolve <id>...` from it. Resolve them yourself or run `../bin/handoff "<what>"` to give them to the resolver.
