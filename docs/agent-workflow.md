# Agent workflow (C13): arm C of the experiment

These are the commands that arm C of `docs/experiment-plan.md` runs on, covering parts 2, 4 and 5 of `docs/c13-spec.md`. Each agent works in its own workspace checked out from a base. It lands through the proved landing engine and hands conflicts and stale flags to one resolver. Landing never blocks.

Every command also runs against the canonical store at `https://mochi.kirancodes.me` with `--remote URL`. The output, exit codes and JSON are identical to the local command's (proved: `Remote.remote_eq_local`), and no local store is needed. `mochi clone` and `mochi pull` copy the store (`docs/mochid.md`, C18). If a landing fails with a transport error, run the same `land` (or `resolve`) again without touching the workspace. If the first attempt landed, the retry lands nothing and prints the original reply, with the same change id (`Remote.land_twice`).

All commands are non-interactive. With `--json`, a command prints exactly one JSON object on stdout; errors also go to stderr without `--json`. Run `mochi` from the directory that holds `.mochi`. A workspace named `NAME` lives in `ws/NAME`.

## Commands

| Command | What it does |
| --- | --- |
| `mochi workspace new NAME --base N` | Writes the files of landed change `N` into the new directory `ws/NAME` and records the base in `ws/NAME/.mochi/base`. |
| `mochi workspace new NAME --base head` | The same, for the head of `main` (see below). |
| `mochi workspace rm NAME` | Removes `ws/NAME`. |
| `mochi land [--intent I] [--read PATH]... WS` | Records the workspace as a change on its base, lands it, prints its flags and moves the base to the new change. The read set is described below; C17's proof gate is below too. |
| `mochi conflicts` | Lists every item: conflicted files on `main` (`F<inode>`) and flagged landings (`L<change>`), each open or resolved. |
| `mochi resolve ID... --workspace WS [--intent I] [--read PATH]...` | Lands the resolver's workspace as `land` does, and reports whether each named item is now resolved. |
| `mochi obligations` | Lists the open `sorry` obligations on `main` (`NAME@STATEMENT-HASH`) and who holds each (C14 P6). |
| `mochi claim O --workspace WS` / `mochi release O --workspace WS` | Claims an obligation for the workspace's agent, refused if another agent holds it (first-come under the store lock), or releases it. Both land a change with no edits through the engine. |
| `mochi merge-heads [--agent A] [--intent I]` | Lands a change with no edits whose dependencies are all of `main`'s heads (`workspace new --base head` runs it when there are several). |
| `mogi export GIT-DIR [--branch B]` | Writes `main`'s files into the git repository `GIT-DIR` as one commit on branch `B` (default `mochi-main`), and checks it (see below). |

`WS` is a workspace name or a path containing `/`. The workspace id recorded in changes and events is the directory's last component.

**Head workspaces.** If `main` has one head change `f`, the workspace is based on `f`. If it has several, conflicted or not, `mochi merge-heads` first lands a change with no edits whose dependencies are all the heads, and the workspace is based on that change. So a head workspace lands like any other: snapshot on its base, then merge. It is never refused, even if `main` moves while the resolver works.

A conflicted file is written as one side. Every side is in `ws/NAME/.mochi/conflicts/PATH.CHANGE`: each landed change's own version of the file, for the resolver.

**Read sets.** A landing's read set is the union of:

- the captured reads in `WS/.mochi/reads`: one workspace-relative path per line, cleared after each landing;
- any `--read PATH`.

On Linux, with the fanotify capture running (`tools/linux/mochi-reads`, `MOCHI_READS_LOG`), the captured reads replace `WS/.mochi/reads`: the files opened in the workspace by processes other than `mochi` since the workspace was made or last landed (`ReadCapture.sliceReadSet`; `docs/linux.md`, section 3), so the agent's claims are not needed. `workspace new` writes `WS/.mochi/created` and `WS/.mochi/start`, and each landing records its barrier in `WS/.mochi/start`: where the next landing's reads begin.

**Resolution.** A stale landing is resolved once a landed change has seen it and every change it had not seen, and has read again each path it was flagged on. A conflicted landing, or a conflicted file, is resolved once its files are clean on `main`.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Success. `land`/`resolve`: landed clean, and every named item is resolved. `conflicts`: nothing open. |
| 1 | Failed; nothing was changed (not a workspace, unknown change or item, a store error). |
| 2 | Usage error. |
| 3 | `land`/`resolve`: landed, and the landing is flagged stale or conflicted. |
| 4 | `conflicts`: some item is open. |
| 5 | `resolve`: landed, but some named item is still open. |

For `land`/`resolve`, exit 3 also covers `decl_stale` and C17's proof gate. For `obligations`, 4 means some obligation is open.

## JSON output

```
workspace new  {"ok":true,"workspace":"alice","path":"ws/alice","base":1,"files":2,"conflicted":[],"exit":0}
               "base" is the change the workspace is based on
workspace rm   {"ok":true,"workspace":"alice","exit":0}
land           {"ok":true,"workspace":"bob","change":3,"flags":["stale"],
                "stale":[{"change":2,"workspace":"alice","paths":["lib.py"]}],
                "conflicts":[],"reads":["lib.py","main.py"],"exit":3}
               land also reports "decl_stale":[{"change":2,"workspace":"a","decls":["D.foo"]}] (C14 P5: an
               unseen landing changed a declaration this change's declarations use) and
               "p4_dropped":[{"path":"D.lean","theorem":"D.one"}] (C14 P4: main had proved the same
               statement meanwhile; its proof is kept and this change's is dropped, so there is no conflict)
resolve        as land, plus "resolved":["F1","L3"],"open":[]
obligations    {"ok":true,"obligations":[{"id":"D.one@9c00…","decl":"D.one","path":"D.lean","line":3,"holder":null}],
                "unclaimed":[...],"exit":4}
claim/release  {"ok":true,"obligation":"D.one@9c00…","holder":"a1","change":2,"exit":0}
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
| `claim` / `release` | `workspace`, `obligation`, `change` |
| `p4` | `workspace`, `change`, `dropped` (theorems whose proof was dropped in favour of `main`'s) |
| `gate` | `workspace`, `change`, `how`, `ok`, `pinned_changed`, `new_axioms`, `theorems_lost` (C17's proof gate, when it ran) |

A `flag` event with `"flag":"decl-stale"` carries `decl_stale`, and one with `"flag":"gate"` carries `gate`.

## The proof gate (C17)

With a policy in `.mochi/pinned` and the elaborated facts in `.mochi/facts` and `WS/.mochi/facts`, `land` and `resolve` also run P1-P3 of `spec/Mochi/Spec/Facts.lean` over the facts Lean's elaborator reports: a landing that weakens a pinned statement, gains an axiom (`sorryAx` included) or loses a theorem is **flagged** — exit 3, a `gate` event and a `flag` event — and still lands, like any other flag.

```
.mochi/pinned     pin NAME      the statement of NAME may not change
                  approve NAME  NAME may change or lose its proof
```

`leanfacts` writes the facts (it links Lean's elaborator; `mochi` does not):

```
leanfacts . write        elaborate main, write .mochi/facts
leanfacts . write alice  elaborate ws/alice, write ws/alice/.mochi/facts
leanfacts . gate         the exact verdict for the last landing, from the store
```

The `gate` object's `how` says what the verdict is worth: `exact` when the landing merged nothing and both facts files are current, `merged` when the landing was stale or conflicted (so the merged content is not the workspace's and the report is approximate), and `off`, `missing`, `stale-facts` or `other-base` when it did not run. `leanfacts . gate` recomputes it exactly from the store, where both views are available. Details and the theorems: `docs/proof-plan-c17.md`.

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
  - The backend runs `cleanLF`: the same checks on the indexed snapshot of `Impl/Fast` (`FL.flatten`), built from the snapshot's own ops in `O(n log n)` (`cleanLF_eq`: it is `cleanL` on every snapshot with `Inv`; the reference checks are quadratic). Applying a change groups its edits by key once (`addC_eq_addCF`), and `LSnap.apply` runs in linear time (`apply_eq_applyF`, `@[csimp]`).
- **The declaration read set is computed once per landing.** `spanTab` computes the change's tree, past and grouped edits once, and each file's serial order once (a thunk, forced by the first declaration of the file that asks); `spanWith_eq`: it is `spanOf`, which redid all of it per declaration.
- **Repositories stay `mochi` repositories.** `land_store`: on the store files, `land` and `resolve` are exactly `mochi snapshot --on BASE` followed by `mochi merge`. `wsNew_store`: `workspace new` is nothing, or one `mochi merge-heads`. `other_neutral`: `workspace rm` and `conflicts` never write the store. `agent_twin`: every agent command keeps the repository one built by `mochi` commands, so `twin_outputs` and the forge's `serve_twin` hold for repositories built by agents.
- **`merge-heads` is a `mochi` command like the others,** proved at every layer: the reference store (`Built.mergeHeads`, `good_mergeHeads`: the store invariant holds after it), reloading (`load_mergeHeads`), the fast binary against the reference (`mhStep`, a case of `twinStep`), and the checkpointed command path (`fgood_mergeHeads`, `mh_ok`, cases of `runC_refines`).
- **`conflicts`.** `conflictFiles_spec`: each `F` item is live at its path, and its Level A content is not clean. `flagged_sound`: each `L` item's flags were exactly the spec's when it landed.
- **Events.** `event_parses`: each line is the encoding of the JSON object built from the report, and parses back to it.
- **Export.** After `git fast-import` writes the commit (untrusted), the shell reads the commit's objects back from git. The core then hashes them itself (`ofBatch`, `Verified`) and resolves the commit's tree through the proved importer.
  - `exportCheck_sound`: if the check passes, the commit git names has a tree that reads back as exactly `main`'s files.
  - `exportFiles_eq`: those files are the checkout of `main`'s head, which `sim_checkout_head` proves is the reference checkout.
- **Read sets.** `snapshot` records the read set as the file keys of the given paths in the base tree (`readKeys`).

Brute-force evidence:

- `tools/agent_workflow_test.sh` runs end to end: every command, the JSON shapes, exit codes and events, export, and eight parallel landings. It passes on macOS and on the Hetzner box, including a resolver landing after `main` moved and `merge-heads` over nine heads (Ubuntu 26.04, ext4).
- `impl_check` compares `cleanL` and `cleanBrute` with the reference flattening on random op sets, both well-formed and not.

## Limits and open items

- **Executable bits.** Mochi does not record them, so `mogi export` writes every file as mode `100644`.
- **Lost event lines.** A process killed after its batch is durable but before its event lines are appended loses those lines. The landing itself is in the store, and `mochi conflicts` still reports it.
- **Re-created files.** The resolver re-creates a conflicted file under a new inode, as `snapshot` does with any conflicted file. Later read sets name the new inode.
- **Speed.** Each command replays the store through the engine. On a 163-file, 40,000-line repository, `land` takes about 3 seconds on the MBP.
