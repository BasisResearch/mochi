# `mochi next`: a bounded next action

`mochi REPLY --json | mochi next` prints the commands to run next. How to use it is in
[the agent workflow](agent-workflow.md#the-next-action-bounded).

## Design

- `Impl/Agent/NextAction.lean` is a function of one reply. Joined conflicts are `Coord.groupIds`, the grouping a claim uses.
- `Shell/NextAction.lean` reads standard input and prints. `main` runs it before the store lock, telemetry and the release check.
- The byte reader is untrusted. Its value is used only if the proved encoder prints it back as the input, and then it is the value `Forge.Json.parse` gives (`accept_sound`).
- Both modules turn off `compiler.extract_closed`. With it on, their constants were built at the start of every `mochi` command, which added 112 KiB to each.

The post-tool hook (`tools/agent/mochi_hook.py`) already suggests a command after a land, resolve or refresh.
`mochi next` serves agents without the hook, and the `conflicts`, `conflict` and `workspace status` replies.

## Measurements

MBP (10 cores, 16 GB), 2026-12-22, base 2011, load 3.7. `before` is the same base without the three edits to `Main.lean`.
Medians of 21 rotated rounds on a private store of 30 landings, half of them flagged. Peak RSS is `ru_maxrss` from `wait4`.
For the pipeline it is the larger of the two processes.

| Command | ms | Peak KiB | Bytes out |
|---|---:|---:|---:|
| `version`, before | 22.63 | 41,072 | 17 |
| `version`, after | 22.36 | 40,992 | 17 |
| `workspace status --json`, before | 25.94 | 43,456 | 118 |
| `workspace status --json`, after | 26.04 | 43,344 | 118 |
| `conflicts --json`, before | 67.67 | 44,656 | 2,893 |
| `conflicts --json`, after | 68.56 | 44,544 | 2,893 |
| `conflicts --json \| next` | 71.63 | 44,560 | 539 |
| `next`, 10 items, 1,980 bytes in | 22.25 | 41,184 | 486 |
| `next`, 1,000 items, 204,798 bytes in | 29.83 | 44,352 | 1,174 |
| `next`, 10,000 items, 2,107,404 bytes in | 102.99 | 70,128 | 8,376 |

A separate run of `version`, 150 rounds with a second copy of `before` as the control, gave 21.18 and 21.38 ms for the two
copies and 21.42 ms for `after`. Median peak RSS was 41,040, 41,040 and 40,960 KiB.

```sh
(cd spec && lake build mochi Mochi.Shell.NextActionTests)
python3 -B tools/next_action_test.py
python3 -B tools/next_action_bench.py --before OLD_MOCHI
```

## Limits

- Output grows with the number of open ids, which are never cut. The last row above lists 1,000 open ids.
- It saves output, not work: the command before it does everything it did.
- It adds one process to the pipeline. No effect on a model's tokens or calls has been measured.
- A `land` report names conflicted files by path, not by `F` id. Its next action is the claim, whose reply has the ids.
- Commands carry no `--remote`; the workspace remembers its own.
- A single string of many megabytes costs many times its size in memory while it is checked. Input stops at 16 MiB.

## Related work

Pages are PDF pages of the PLDB copies. Both papers are analogies for the design, not evidence for it.

- `conf/popl/FieldRT95`, Field, Ramalingam and Tip, *Parametric Program Slicing*, POPL 1995, doi:10.1145/199448.199534, p. 1.
  A constrained slice holds for every input that satisfies the given constraints. Likewise the answer here is cut to one
  group of conflicts and holds for that reply only.
- `journals/pacmpl/LuanYBS019`, Luan et al., *Aroma: Code Recommendation via Structural Code Search*, OOPSLA 2019,
  doi:10.1145/3360578, pp. 14-15. Aroma clusters similar results so that each cluster gives one recommendation, then
  returns the top five. Here joined conflicts give one action, with five witnesses by default.
