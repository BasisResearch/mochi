# Agent workflow (C13): arm C of the experiment

These are the commands that arm C of `docs/experiment-plan.md` runs on, covering parts 2, 4 and 5 of `docs/c13-spec.md`. Each agent works in its own workspace checked out from a base. It lands through the proved landing engine and hands conflicts and stale flags to one resolver. Landing never blocks.

Every command also runs against the canonical store at `https://mochi.kirancodes.me` with `--remote URL`. The output, exit codes and JSON are identical to the local command's (proved: `Remote.remote_eq_local`), and no local store is needed. `mochi clone` and `mochi pull` copy the store (`docs/mochid.md`, C18). Retry a transport failure with the same input. A closed resolve returns a read-only receipt and checks the original edits on current head. Claim before resolving. See [conflict coordination](conflict-coordination.md).

All commands are non-interactive. With `--json`, a command prints exactly one JSON object on stdout; errors also go to stderr without `--json`. Run `mochi` from the directory that holds `.mochi`. A workspace named `NAME` lives in `ws/NAME`. A workspace command started inside `ws/NAME` runs from the store's directory as if started there. A workspace made with `--remote URL` records it in `ws/NAME/.mochi/remote`, and later workspace commands without `--remote` and without a local store use it (else `MOCHI_REMOTE`); `docs/agent-skill.md`.

## Commands

`mochi log [-n N]` works locally and with `--remote`. It includes merge changes,
newest first, with 20 landed rows by default. `--json` retains every submitted
change, its original dependencies and its landed flag; `-n` limits text only.
The CLI log uses a complete history, even though the forge's browser folds
internal merge changes. A failed complete-log request reports an error rather
than falling back to that filtered list.

Workspace names are reserved in the store until `workspace rm`. A fresh client
must choose a new name, or explicitly reuse a reservation with `--adopt` or
`--from OLD`. The current protocol has no separate client holder identity, so
this applies to every live name, including legacy reservations. Disconnecting
or restarting the daemon does not release a name. A collision refuses before
any merge, audit event or checkout write; an unreadable registry also refuses.
The explicit reuse flags never authorize overwriting an existing local checkout.

| Command | What it does |
| --- | --- |
| `mochi workspace new NAME --base N` | Writes the files of landed change `N` into the new directory `ws/NAME` and records the base in `ws/NAME/.mochi/base`. |
| `mochi workspace new NAME --base head` | The same, for the head of `main` (see below). With several heads it lands a merge change first and then checks out; if it refuses instead (a bad merge batch, or a store that will not reload) the merge is **not** kept, so nothing is written and nothing says a change landed (`wsNew_refusal_no_effect`, `mergeThen`). |
| `mochi workspace new NAME --base N\|head --remote URL [--reuse WS]` | Lays the files down from the base `WS` was made with and asks the server only for what differs. `WS`'s own edits are never copied. Without `--reuse`, `--base head` takes the neighbour in `ws/` with the newest manifest from the same URL, if that manifest is at most 1 MiB. The result is the ordinary checkout. Naming a workspace that does not exist asks for the whole tree. |
| `mochi workspace rm NAME [--discard-unlanded]` | Removes a clean `ws/NAME`. Refuses and lists unlanded paths unless `--discard-unlanded` is given; an unreadable base also refuses by default. |
| `mochi workspace new NAME --base N\|head --adopt` | Explicitly reuses a reserved name. `--from OLD` also authorizes reuse while carrying OLD's unlanded edits. |
| `mochi land [--intent I] [--read PATH]... WS` | Records the workspace as a change on its base, lands it, prints its flags and moves the base to the new change. The read set is described below; C17's proof gate is below too. |
| `mochi refresh WS` | Moves the workspace onto the head of `main`, keeping its edits, without landing: the files become what `land` would make `main` (computed in memory), and the base the head. Lists the hunks of the files the base change read that changed, and the other changed files by name. A file the workspace edited at a path `main` has removed, or removed and **re-created** (a new key, so a landing of that edit could reach no file on main -- `recreated`), is **kept, not deleted and not overwritten** -- its bytes are in no change, since the workspace never landed them -- and named under `kept`: land them to open them as conflict items, or delete the file if main's removal is right (C27-R-refresh-drops-edit; `refresh_removes_only_base`). Refused (workspace **and store** untouched: with several heads the merge change is kept only when the refresh succeeds, `mergeThen`) if the edits conflict with `main` (exit 3, with both sides), if `main` already has an open conflict that is not from these edits and the workspace has edits (exit 4, with its `F` items: resolve them first, or land as is), if the workspace's own base has conflicts and it has edits (exit 1), or if a file read since the last landing changed (exit 1: land first). A workspace with no edits moves onto any `main`, a conflicted one included. See below. |
| `mochi conflicts` | Lists open files (`F<inode>`) and reviews (`L<change>`). A successful listing exits 0. Use `--all` for full intents and resolved flags. JSON includes every item and the open ids. |
| `mochi blame PATH`, `mochi history PATH`, `mochi log [-n N]` (with `--remote`) | The forge's reads as commands (C31-G6): each line of PATH with the change and agent that wrote it; the changes that wrote PATH, newest first; the last N landed changes (20 by default). `--json` prints the forge's answer. History follows the file's inode, so a file a landing removed and re-created starts its history there. |
| `mochi resolve ID... --workspace WS [--intent I] [--read PATH]...` | Lands the resolver's workspace as `land` does, and reports whether each named item is now resolved. Its reads include, at their paths on `main`, everything each named landing `L<c>` read (`Agent.flagReads`), so a resolve with no edits and no `--read` closes a stale flag. |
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

**Resolution.** A review must descend from the flagged landing and all its unseen writers. It must read each flagged file again. A live file requires the exact inode. For a retired inode, the reviewer can check the replacement at its last path or record that the path is absent. The latter is recorded as an `@absent` read only on a flattenable tree. An unrelated descendant cannot supply this evidence. Retiring the replacement preserves the review at that path. See `reviewed_closes` and `resolution_persists` in `Agent/Resolve.lean`. File, tree and dropped-edit conflicts remain separate obligations.

A stale review alone does not mean a file is conflicted. For automation, read the JSON `items` array and check `open` and `kind` (`file`, `tree`, `dropped`, or `landing`). Avoid searching free-form intents for conflict text. To get the next group to resolve, use `mochi conflicts --json | mochi next`.

**Dropped edits, tree conflicts, and conflicted bases** (`Agent/Dropped.lean`; E1 run e1-pilot-C-W1-k3-s00-r3). The lines theory never writes an op against a conflicted document, so a landing re-creates each conflicted file of its base under a new inode and removes the old one. A landing that the resolver had not seen may have added lines to that old inode; they are then in no file of `main`. Three rules keep that from being silent:

- *Dropped edits are listed.* An edit to a file inode with no place on `main` is *settled* only by a landed change that saw it and either removed that inode itself (its workspace showed the lines) or is a resolve naming `F<inode>` (`mochi conflicts` showed them). Every other such edit is an open item `F<inode>` of kind `dropped`, with the changes and the lines they added; the landing that dropped them and the landings whose edits were dropped say so (`"dropped"` in the JSON, exit 5 for a resolve, 3 for a land) and stay open. Having a change in one's past does not settle it: lines on a removed inode are in no checkout. Proved: `no_silent_drop` (every landed edit to a file is on an inode with a place on `main`, settled, or listed), `settles_sound`, `mem_dropped`.
- *A conflicted tree lists its files.* Each inode a conflicted tree involves (no single place, no rooted parent, or a place shared with another inode, as when two resolves each make the file again) is an open item `F<inode>` of kind `tree`; conflicted files are listed at their paths there too. Proved: `treeConflicts_nil` (no listed inode means the tree is clean).
- *Workspaces work on a conflicted `main`*, and only a resolve may settle a conflict. `workspace new` checks out any tree (`lenientTree`: a second entry at one path appears as `NAME~F<inode>`; `lenientTree_clean`: on a clean tree it is the tree). A `land` from a base with a conflicted file or tree is refused (exit 1): it would keep whichever side the workspace holds. A `resolve` must name each conflict of its base (`F<n>`).

**Self-contained reports.** A stale or conflicted landing reports what changed, so the agent need not read whole files again (`Agent/Report.lean`):

- `changed`: for each stale file the landing read that is not conflicted, the hunks from the agent's file to `main`'s (`@@ -OLD +NEW @@`, then context, `-` and `+` lines; two lines of context, at most 200 lines).
- `sides`: for each conflicted file, the hunks from the agent's side to each other side, with that side's change and workspace.

The hunks come from a checked diff: `segsOld_segsOf` and `segsNew_segsOf` prove that the kept and old parts are exactly the first file and the kept and new parts exactly the second, whatever the untrusted matcher (`lcsPairs`) proposes. `tools/report_check.py` applies the printed hunks to random two-agent landings and compares with `main` and with the sides. The event log is unchanged.

**Refresh: the cheap path after a stale flag.** After a landing flagged stale and not conflicted, `mochi refresh WS` puts `main` into the workspace (the agent's landed edits are already in it), the agent re-runs its tests, and `mochi resolve L<c> --workspace WS` lands the re-read and resolves the flag, with no handoff. `tools/revalidate.py` can run only the tests whose recorded inputs the refresh changed ([revalidate.md](revalidate.md)). Proved (`Agent/CliProof.lean`): `refresh_store` (the store is untouched, or gets one `merge-heads` when `main` has several heads, so `agent_runs` and `agent_twin` cover it), `refresh_open` (exit 4 only when `main` has conflicts the workspace did not make and the workspace has edits, and then it only prints: no workspace file, base, event or store write), and `refresh_reads` (when it moves the workspace, every file read since the last landing has the same content in the new base as in the old, so read sets still name what the agent read), `refresh_removes_only_base` (every workspace file it removes still held its base's checkout bytes, or the workspace had no edits at all: it never removes a file the workspace had its own bytes in), and `refresh_refusal_prints`/`refresh_refusal_no_effect` with `refresh_open_cmd` (a refresh that does not exit 0 only prints -- no store write and no workspace write -- stated at the command, which is where C27-R-refresh-refusal-writes was: `refresh_open` was true of the inner `refreshOn` and false of `refreshActs`, whose merge batch sat in front of it). `workspace new --base head` shares it too (`wsNew_refusal_prints`, `wsNew_refusal_no_effect`, stated on `runAOn` as C27-R-spec-family's A is), and `claim` and `release` through `noteWith` (`noteWith_prints_of_refusal`, `noteWith_refusal_no_effect`, and `noteWith_store`, now "the merge, or nothing"). Over `--remote`, refresh needs a `mochid` built from this change.

## The next action, bounded

A `--json` reply grows with the diffs, the witnesses and, for `conflicts`, every
landing ever flagged. `mochi next` reads one reply on standard input and prints
the commands to run next, at most `--limit` witnesses (5 by default, 50 at most)
and the count of everything it left out.

```
$ mochi land bob --json | mochi next
{"ok":true,"exit":3,"next":["mochi refresh bob --json","mochi resolve L3 --workspace bob --json"],
 "note":"after refresh, rerun the tests before resolving","ids":["L3"],
 "witnesses":[{"kind":"stale","id":"L3","change":2,"workspace":"alice","paths":["lib.py"]},
  {"kind":"changed","path":"lib.py","at":"@@ -1 +1 @@","omitted_diff_lines":3}],"omitted_witnesses":0}
$ mochi conflicts --json | mochi next --workspace bob
```

1. It takes replies of `land`, `resolve`, `refresh`, `conflicts`, `conflict` and `workspace status`. Any other input is an error, never a guess.
2. It exits with the reply's own code, so a pipeline keeps it.
3. Ids are never cut. `conflicts` answers with one group of joined conflicts (the coordinator's own grouping), and `open` still lists every open id.
4. A list does not say whose turn it is: pass `--workspace`, or the commands carry the placeholder `WS`.
5. Diffs are not in the output. After a `land`, whose reply is printed once, keep it with `mochi land bob --json | tee land.json | mochi next`.
6. It reads only standard input: no store, lock, network or telemetry. The other commands do no work for it.

The value it acts on is the one the proved JSON parser gives (`NextAction.accept_sound`), and the witness count is exact (`shown_hidden`).
`tools/next_action_test.py` runs the printed commands until nothing is open, and `tools/next_action_bench.py` measures it.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Success. `land`/`resolve`: landed clean, and every named item is resolved. `conflicts` returned the list, possibly nonempty. |
| 1 | Failed; nothing was changed (not a workspace, unknown change or item, a store error, or a `land`/`resolve` refused because its base has a conflict it does not name). |
| 2 | Usage error. |
| 3 | `land`/`resolve`: landed, and the landing is flagged stale or conflicted. `refresh`: refused, the edits conflict with `main`. |
| 4 | `refresh`: refused, `main` has an open conflict (not from the workspace's edits), so there is no single `main` to refresh onto. |
| 5 | A resolve was refused or a closed retry requires review. Inspect remaining IDs and reconciliation. |
| 6 | A claim is contended or expired, or the requested wait timed out. |

For `land`/`resolve`, exit 3 also covers `decl_stale`, C17's proof gate and C15c's `field_conflicts`. For `obligations`, 4 means some obligation is open.

## "publishing this merge needs a clean joined-tree statement check"

A `refresh` or a `workspace new --base head` has to land a `merge heads` change when `main` has
several heads. On a tree with a pinned statement set (`spec/pinned`, which Mochi's own tree has)
that merge is admitted only against a receipt that names a clean statement check for **every**
current head, so without one the command is refused and nothing is written:

```
refused: publishing this merge needs a clean joined-tree statement check for every current head;
nothing written. Run tools/checked_refresh.py with a checked numbered baseline
(a head header alone is insufficient).
```

It is not about your edits, and it is not an error in your workspace. It means `main` is forked
at this moment. What to do, cheapest first:

- **Wait.** `mochi-auto-merge.timer` looks for green forked heads every minute and publishes a
  checked join. A join builds `spec/` and extracts its statements, so it takes minutes; on a busy
  day the fork can outlive several of them.
- **Use a numbered base.** `mochi workspace new <you> --base <N>` never merges, so a checkout and
  the work on it are never blocked by a fork. Only the move onto `head` is.
- **Join it yourself**: `tools/checked_refresh.py` with a checked numbered baseline, which is what
  the message asks for.

Since change 2135 the refusal arrives **before** the merge is planned. It used to be computed by
`RequiredMerge.guard`, which takes the plan as an argument, so a request that was always going to
be refused paid for the whole merge plan first: measured against production with two heads on
2026-12-25, `mochi refresh` took 2 min 50 s to say no and `mochi resolve` 2 min 59 s. It is now
about 2 s, and `outcome=refused:merge` in the journal says the early gate did it.

## JSON output

```
workspace new  {"ok":true,"workspace":"alice","path":"ws/alice","base":1,"files":2,"conflicted":[],"exit":0}
               "base" is the change the workspace is based on
workspace rm   {"ok":true,"workspace":"alice","exit":0}
land           {"ok":true,"workspace":"bob","change":3,"flags":["stale"],
                "stale":[{"change":2,"workspace":"alice","paths":["lib.py"]}],
                "conflicts":[],"reads":["lib.py","main.py"],
                "changed":[{"path":"lib.py","diff":"@@ -1 +1 @@\n def a():\n-    return 1\n+    return 10"}],
                "sides":[],"exit":3}
               a conflicted file adds {"path":"lib.py","change":4,"workspace":"alice","diff":"..."} to "sides"
               land also reports "decl_stale":[{"change":2,"workspace":"a","decls":["D.foo"]}] (C14 P5: an
               unseen landing changed a declaration this change's declarations use) and
               "p4_dropped":[{"path":"D.lean","theorem":"D.one"}] (C14 P4: main had proved the same
               statement meanwhile; its proof is kept and this change's is dropped, so there is no conflict. Also when
               both added the theorem, at the same place of the file. Not when main's proof has a sorry),
               and C15c's typed merge of lean-toolchain and lake-manifest.json:
               "field_conflicts":[{"path":"lake-manifest.json","fields":[{"field":"packages.batteries.rev",
               "main":"\"eeee\"","mine":"\"ffff\""}]}] (the fields that really disagree: two agents bumping
               different dependencies report none, the same dependency to different revisions reports that
               field and no other, and identical bumps report none), with "field_unparsed":["lake-manifest.json"]
               for a typed file that did not parse (then the lines merge stands), and
               "field_merged":[{"path":"lake-manifest.json","text":"{...}"}]: the merged document of
               each typed path some side changed whose fields merge cleanly — what a resolver writes
resolve        as land, plus "resolved":["F1","L3"],"open":[]
refresh        {"ok":true,"workspace":"bob","from":3,"base":5,"changed":[{"path":"lib.py","diff":"..."}],
                "also_changed":["z.txt"],"kept":["p.txt"],"open":["L3"],"exit":0}
  main conflicted {"ok":false,"workspace":"bob","error":"main has open conflicts ...",
                "conflicts":[{"id":"F12","path":"main.py"}],"exit":4}
obligations    {"ok":true,"obligations":[{"id":"D.one@9c00…","decl":"D.one","path":"D.lean","line":3,"holder":null}],
                "unclaimed":[...],"exit":4}
claim/release  {"ok":true,"obligation":"D.one@9c00…","holder":"a1","change":2,"exit":0}
conflicts      {"ok":true,"items":[ITEM...],"open":["L3"],"exit":0}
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
| `refresh` | `workspace`, `from`, `base` |
| `p4` | `workspace`, `change`, `dropped` (theorems whose proof was dropped in favour of `main`'s) |
| `gate` | `workspace`, `change`, `how`, `ok`, `pinned_changed`, `new_axioms`, `theorems_lost` (C17's proof gate, when it ran) |
| `field_conflict` | `workspace`, `change`, `paths` (C15c: the typed fields of `lean-toolchain` or `lake-manifest.json` that conflict, with both sides' values) |

A `flag` event with `"flag":"decl-stale"` carries `decl_stale`, and one with `"flag":"gate"` carries `gate`.

## The proof gate (C17)

With a policy in `.mochi/pinned` and the elaborated facts in `.mochi/facts` and `WS/.mochi/facts`, `land` and `resolve` also run P1-P3 of `spec/Mochi/Spec/Facts.lean` over the facts Lean's elaborator reports: a landing that weakens a pinned statement, gains an axiom (`sorryAx` included) or loses a theorem is **flagged** — exit 3, a `gate` event and a `flag` event — and still lands, like any other flag.

The facts gate sees only what Lean elaborates: a `sorry` that never runs (such as `all_goals sorry` after the goals are closed) uses no axiom, so Lean reports nothing and the gate passes it (change 484 carried one in `snapshotB_core` until it was removed). Kiran's rule is about the text, so `land` and `resolve` also run the text gate themselves, locally as well as on the box (`docs/no-sorry-text-gate.md`): a supplied `.lean` file carrying a `sorry`, tactic `admit` or `native_decide` is refused before anything is planned. Run `python3 tools/no_sorry_text.py spec` (exit 0 clean, 1 found) before landing to see it first rather than as a refusal; with `scope written` in `.mochi/textgate`, `python3 tools/no_sorry_text.py --change WS spec` reads only the files the change writes.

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

## Typed merges for `lean-toolchain` and `lake-manifest.json` (C15c)

Those two paths have a **field document**: `lean-toolchain` is the single field
`toolchain`, and `lake-manifest.json` flattens to `version`, `packagesDir`,
`name`, `lakeDir` … and `packages.<name>.<attr>` per dependency — keyed by the
dependency's *name*, so reordering the `packages` array is not a change.

`land` and `resolve` merge those documents per field (`spec/Mochi/Fields/`:
the change's base, `main` and the workspace go through `Fields.hist3` into the
kind's own `conflictKeys`) and report the fields that disagree in
`field_conflicts`, with a `field_conflict` event and exit 3. So:

* two agents bumping **different** dependencies have no field conflict;
* the same dependency to **different** revisions conflicts on that one field,
  naming both revisions, and on no other field;
* the same dependency to the **same** revision has no field conflict.

The files' bytes are still merged as lines, so a landing can be `conflicted`
on the file while `field_conflicts` is empty: that means the two changes are
independent per field, and `field_merged` carries the document to write — its
text is checked by reading it back (`Lake.printFields_denotes`), so it really
denotes the merged fields. On the layout Lake writes (one field per line) the
lines merge is usually clean as well, so this is the case of two sides editing
the same line, such as the same dependency bumped to the same revision.
