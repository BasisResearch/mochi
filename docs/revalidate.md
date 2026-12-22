# Rerun only the checks a refresh affects

After a stale landing the agent runs `mochi refresh`, then its tests, then `mochi resolve`
([agent-workflow.md](agent-workflow.md)). `tools/revalidate.py` picks the tests to run: those
that a changed input could affect, on the evidence recorded when they last passed. It is
optional. No `mochi` or `mochid` command calls it.

```sh
mochi refresh NAME --json > /tmp/refresh.json
python3 tools/revalidate.py plan ws/NAME --suite suite.json --refresh /tmp/refresh.json                # look
python3 tools/revalidate.py run  ws/NAME --suite suite.json --refresh /tmp/refresh.json --log reads.log # run them
mochi resolve L41 --workspace NAME
```

`reads.log` is the log of a running `tools/linux/mochi-reads` ([linux.md](linux.md), section 3).
The default is `$MOCHI_READS_LOG`. Without a log every check runs and nothing is recorded.
`--refresh none` judges the workspace as it stands, when no landing is being resolved.

The choice to skip a check is made by this Python script. It is tested, not proved.

`suite.json` lists the checks. Each runs in the workspace, with only `PATH`, `HOME`, `LANG`,
`LC_ALL`, `TMPDIR`, `PYTHONDONTWRITEBYTECODE=1` and its own `env`:

```json
{"checks": [{"name": "graph", "argv": ["python3", "tools/graph_reads_check.py"], "env": {}, "hermetic": true}]}
```

`"hermetic": true` is the suite author's statement about what the result depends on. That may be
argv, env, the executable, and the names, executable bits and contents of the workspace's files.
It may also be things outside the workspace that stay as they are. A check that uses the network, the clock, unseeded randomness, or a
file's size or mtime must not say it. Without it the check always runs.

## What evidence exists

| Evidence | What it shows | Enough to skip a check? |
| --- | --- | --- |
| A landing's `reads`, and the changes its report calls stale | what the whole session read | No. They do not say which check read what. |
| `refresh`'s `changed` and `also_changed` | what differs between two bases | No, for the same reason. |
| `.mochi/imports` | Lake's module graph | Not used. Lake decides what to rebuild. |
| `mochi-reads` log | every open of a path under a root, in order, with `lost` where events were dropped | Yes, cut to one check's run. |

`run` opens a file of its own before and after each check. The lines between those two opens are
the check's (a barrier, as [linux.md](linux.md) describes for a landing).
A check that passes gets a record: its command's identity, a hash of all the tree's paths, and
the SHA-256 of each file opened. It is kept in `WS/.mochi/revalidate.json`.

## When a check is reused

Only if all of these hold. Otherwise it runs, and the report says which one failed.

1. The refresh succeeded and the workspace is still on the base it reports (not asked with
   `--refresh none`).
2. The check is declared hermetic, and its argv, environment, executable's bytes, kernel
   version and workspace path are those recorded.
3. No path in the workspace was added, removed, or changed between file, executable, directory
   and link. `stat` is not in the log, so a check may have looked for any path and not found it.
4. Every file it opened has the recorded content. A file edited and put back does not count.

A run leaves no record in these cases:

- the check failed, or a process it started outlives it;
- the log is missing, does not begin with `mochi-reads 2`, or has a `lost` or unreadable line;
- a path came, went or moved during the check, or a file it opened was written;
- the check opened `.mochi`, `.git` or `.lake`;
- the tree has a link out of the workspace, any link in a `.lake`, or another file system
  mounted in it. Opens through those are not logged under the workspace.

For a check with a record, the set is the smallest this evidence allows. The check reruns for a
changed input, a changed identity, or a path change whose effect the log cannot rule out. The
last is coarse. A landing that adds one file reruns everything.

## Limits

- A change outside the workspace is not noticed, except to the executable `argv[0]` names. After
  upgrading a compiler, an interpreter behind `sh -c`, a library or a file in `$HOME`, delete
  `WS/.mochi/revalidate.json`.
- A check that sees the workspace at another path, as in a container or a bind mount, is
  recorded without its reads. Do not declare it hermetic.
- Restarting an older `mochi-reads` on a log that a new one began hides its losses.
- The capture needs Linux and root. On macOS every check runs, every time.
- Checks that open `.lake`, such as those running `spec/.lake/build/bin/mochi`, always run.
- A process that leaves the check's process group and is still running is not noticed.
- A check that only `stat`s something in `.lake`, `.mochi` or `.git` is not noticed.
- Opens by other processes during a check count as the check's. That can only add reruns.
- `run` and `mochi-reads 2` are untested under a real fanotify. The tests use
  `tools/revalidate_sim`, which logs Python's own opens, and build `mochi-reads.c` against a stub
  kernel. To test on Linux, start `mochi-reads DIR > LOG` as root, then run
  `REVALIDATE_TEST_DIR=DIR REVALIDATE_TEST_LOG=LOG python3 -B tools/revalidate_test.py`.

## Measurements

`python3 -B tools/revalidate_bench.py` on the MacBook Pro (10 cores, load average about 8, five
alternating pairs per case, 2026-12-22). The suite is seven of the Python testers in `tools/`,
in a copy of this repository's `tools`, `docs`, `coord` and `spec`. "All" runs every check
without this script. "Selected" is `revalidate.py run`, with the simulated capture's cost
included. A real `mochi-reads` was not measured.

| Case | Checks run of 7 | Median ms, all → selected | Max ms | Median CPU ms | Peak MiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| unrelated file | 0 | 1,192 → 85 | 1,302 → 103 | 1,169 → 82 | 18 → 27 |
| one check's script | 1 | 1,324 → 350 | 1,408 → 529 | 1,298 → 345 | 18 → 28 |
| helper of three | 3 | 1,299 → 638 | 1,858 → 843 | 1,276 → 629 | 18 → 28 |
| file added (all run) | 7 | 1,386 → 1,650 | 1,617 → 1,950 | 1,354 → 1,631 | 18 → 28 |

Peak is the largest single process. When everything must run, recording costs about 260 ms over
the seven checks, or 19%. The saving therefore depends on the checks being slower than that
overhead, about 40 ms each here, and on landings that add or remove no file.

## Sources

Page numbers are PDF pages of the PLDB copies.

- Verifying traces (record the hashes of what a task read, and rerun it if one differs):
  Mokhov, Mitchell and Peyton Jones, "Build systems à la carte: Theory and practice", JFP 2020,
  `journals/jfp/MokhovMJ20`, doi 10.1017/s0956796820000088, p. 24. Untracked dependencies and
  volatile tasks, here `hermetic`: p. 43.
- Recording each command's reads at the OS level and skipping it when none changed (Fabricate):
  the ICFP 2018 version, `journals/pacmpl/MokhovMJ18`, doi 10.1145/3236774, p. 27.
- Soundness before minimality, and stamps compared against the current files: Erdweg, Lichter
  and Weiel, "A sound and optimal incremental build system with dynamic dependencies", OOPSLA
  2015, `conf/oopsla/ErdwegLW15`, doi 10.1145/2814270.2814316, p. 8. A missing file is a value
  a task can depend on: p. 7.
- Selecting affected tasks from the previous run's graph: Konat, Erdweg and Visser, "Scalable
  incremental building with dynamic task dependencies", ASE 2018, `conf/kbse/KonatEV18`,
  doi 10.1145/3238147.3238196, pp. 2 and 7.
