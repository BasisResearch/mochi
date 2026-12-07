# Agent workflow (C13): arm C of the experiment

These are the commands that arm C of `docs/experiment-plan.md` runs on, covering parts 2, 4 and 5 of `docs/c13-spec.md`. Each agent works in its own workspace checked out from a base. It lands through the proved landing engine and hands conflicts and stale flags to one resolver. Landing never blocks.

All commands are non-interactive. With `--json`, a command prints exactly one JSON object on stdout; errors also go to stderr without `--json`. Run `mochi` from the directory that holds `.mochi`. A workspace named `NAME` lives in `ws/NAME`.

## Commands

| Command | What it does |
| --- | --- |
| `mochi workspace new NAME --base N` | Writes the files of landed change `N` into the new directory `ws/NAME` and records the base in `ws/NAME/.mochi/base`. |
| `mochi workspace new NAME --base head` | The same, for the head of `main` (see below). |
| `mochi workspace rm NAME` | Removes `ws/NAME`. |
| `mochi land [--intent I] [--read PATH]... WS` | Records the workspace as a change on its base, lands it, prints its flags and moves the base to the new change. The read set is described below. |
| `mochi conflicts` | Lists every item: conflicted files on `main` (`F<inode>`) and flagged landings (`L<change>`), each open or resolved. |
| `mochi resolve ID... --workspace WS [--intent I] [--read PATH]...` | Lands the resolver's workspace as `land` does, and reports whether each named item is now resolved. |
| `mogi export GIT-DIR [--branch B]` | Writes `main`'s files into the git repository `GIT-DIR` as one commit on branch `B` (default `mochi-main`), and checks it (see below). |

`WS` is a workspace name or a path containing `/`. The workspace id recorded in changes and events is the directory's last component.

**Head workspaces.** If `main` has one head change `f`, the workspace is based on `f`. If it has several heads and none of its files is conflicted, a change with no content of its own is landed on all of them first, and the workspace is based on that. Either way it lands like any other workspace and is never refused. If the head has conflicted files, the workspace records the heads and lands only while they have not moved. Otherwise the landing would undo the changes since, so it is refused (exit 1): make a new workspace. The resolver's workspace is the only one that meets this case.

A conflicted file is written as one side. Every side is in `ws/NAME/.mochi/conflicts/PATH.CHANGE`: each landed change's own version of the file, for the resolver.

**Read sets.** A landing's read set is the union of:

- the captured reads in `WS/.mochi/reads`: one workspace-relative path per line, cleared after each landing;
- any `--read PATH`.

On Linux, prove-tree's fanotify capture (`tools/linux/mochi-reads`, `ReadCapture.readSet`, branch `m1-linux`) records the files opened in the workspace by processes other than `mochi`, so the agent's claims are not needed. The integration point is the `agent` function in `spec/Main.lean`: fill `Input.reads` from `ReadHook.capturedReads` before walking the workspace (board question on C13).

**Resolution.** A stale landing is resolved once a landed change has seen it and every change it had not seen, and has read again each path it was flagged on. A conflicted landing, or a conflicted file, is resolved once its files are clean on `main`.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Success. `land`/`resolve`: landed clean, and every named item is resolved. `conflicts`: nothing open. |
| 1 | Failed; nothing was changed (not a workspace, unknown change or item, the head moved under a conflicted head workspace, a store error). |
| 2 | Usage error. |
| 3 | `land`/`resolve`: landed, and the landing is flagged stale or conflicted. |
| 4 | `conflicts`: some item is open. |
| 5 | `resolve`: landed, but some named item is still open. |

## JSON output

```
workspace new  {"ok":true,"workspace":"alice","path":"ws/alice","base":1,"files":2,"conflicted":[],"exit":0}
               "base" is N, or {"head":[2,3]} for a conflicted head
workspace rm   {"ok":true,"workspace":"alice","exit":0}
land           {"ok":true,"workspace":"bob","change":3,"flags":["stale"],
                "stale":[{"change":2,"workspace":"alice","paths":["lib.py"]}],
                "conflicts":[],"reads":["lib.py","main.py"],"exit":3}
resolve        as land, plus "resolved":["F1","L3"],"open":[]
conflicts      {"ok":true,"items":[ITEM...],"open":["L3"],"exit":4}
  file item    {"id":"F1","kind":"file","path":"lib.py","open":true}
  landing item {"id":"L5","kind":"landing","change":5,"workspace":"bob","flags":["stale","conflicted"],
                "stale":[...],"open":false,"resolved_by":6}
mogi export    {"ok":true,"branch":"mochi-main","commit":"<hex>","files":4}
failure        {"ok":false,"error":"...","exit":1}
```

## Event log

`.mochi/events.jsonl` is append-only, one JSON object per line, each with `ts` (milliseconds since the Unix epoch, from the shell's clock) and `event`:

| `event` | Fields |
| --- | --- |
| `workspace_new` | `workspace`, `base` |
| `workspace_rm` | `workspace` |
| `land` | `workspace`, `change`, `flags`, `stale`, `conflicts`, `reads` (the landing report) |
| `flag` | `workspace`, `change`, `flag` (`stale` or `conflicted`), `stale` (witnesses, for `stale`) |
| `conflict` | `workspace`, `change`, `path`: one line per path the landing left conflicted |
| `resolve` | `workspace`, `change`, `ids`, `resolved`, `open` |

The lines are written once the landing's batch is durable, while the store lock is held, so their order is the landing order.

## What is proved

All of this is in `spec/Mochi/Impl/Agent/` and `spec/Mochi/Git/Export.lean`. There is no `sorry`, and only the standard axioms are used.

- **The flags are the spec's.** `reportData_spec`: the report that `land`/`resolve` print and log for change `c` is the indexed landing engine's report for landing `c` on the repository's Level B state just before it.
  - Its flags satisfy `FlagsOK`: stale iff `Stale`, conflicted iff `Conflicted`, clean iff neither.
  - Its stale witnesses are exactly the landed changes `c` had not seen that wrote a path `c` read (`mem_staleBy`, `staleBy_iff`).
  - Its conflicted paths are exactly the paths `c` writes whose content is not clean afterwards (`mem_reportConflicts`).
- **Through the proved engine.** Each process rebuilds the engine state by replaying the store through `LandingIndexed`. Every replay is an engine run, and so a run of the Level B spec with the op log (`replay_ok`, `replay_spec`).
- **An exact backend.** `repoB` is the engine's `Backend` for whole repositories.
  - `Clean` is decided exactly on every snapshot (`cleanL_iff`, `cleanT_iff`): by `flatten` when its serial run ranks the graph, which always holds on well-formed histories, and otherwise by a brute force taken from the definition (`cleanBrute_iff`).
  - A per-key cache of `clean` is part of the representation invariant (`rep_addK`).
- **Repositories stay `mochi` repositories.** `land_store`: on the store files, `land` and `resolve` are exactly `mochi snapshot --on BASE` followed by `mochi merge`. `wsNew_store`: `workspace new` is nothing, or one `mochi snapshot`. `other_neutral`: `workspace rm` and `conflicts` never write the store. `agent_twin`: every agent command keeps the repository one built by `mochi` commands, so `twin_outputs` and the forge's `serve_twin` hold for repositories built by agents.
- **`conflicts`.** `conflictFiles_spec`: each `F` item is live at its path, and its Level A content is not clean. `flagged_sound`: each `L` item's flags were exactly the spec's when it landed.
- **Events.** `event_parses`: each line is the encoding of the JSON object built from the report, and parses back to it.
- **Export.** After `git fast-import` writes the commit (untrusted), the shell reads the commit's objects back from git. The core then hashes them itself (`ofBatch`, `Verified`) and resolves the commit's tree through the proved importer.
  - `exportCheck_sound`: if the check passes, the commit git names has a tree that reads back as exactly `main`'s files.
  - `exportFiles_eq`: those files are the checkout of `main`'s head, which `sim_checkout_head` proves is the reference checkout.
- **Read sets.** `snapshot` records the read set as the file keys of the given paths in the base tree (`readKeys`).

Brute-force evidence:

- `tools/agent_workflow_test.sh` runs end to end: every command, the JSON shapes, exit codes and events, export, and eight parallel landings. It passes on macOS and on the Hetzner box (Ubuntu 26.04, ext4).
- `impl_check` compares `cleanL` and `cleanBrute` with the reference flattening on random op sets, both well-formed and not.

## Limits and open items

- **Moved conflicted heads.** A head workspace on a conflicted head is refused if the head moves before it lands. Lifting this needs a `merge-heads` command in the checkpointed CLI: a new `Cmd`, with its Twin and checkpoint proofs.
- **Executable bits.** Mochi does not record them, so `mogi export` writes every file as mode `100644`.
- **Lost event lines.** A process killed after its batch is durable but before its event lines are appended loses those lines. The landing itself is in the store, and `mochi conflicts` still reports it.
- **Re-created files.** The resolver re-creates a conflicted file under a new inode, as `snapshot` does with any conflicted file. Later read sets name the new inode.
- **Speed.** Each command replays the store through the engine. On a 163-file, 40,000-line repository, `land` takes about 3 seconds on the MBP.
