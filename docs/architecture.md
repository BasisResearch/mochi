# Mochi architecture, top down

Companion to `design.md`, which covers the why and the literature. This file lays out the layers. Each layer has a Lean semantics and is related to the layer above it by a refinement theorem. Most of the value is in Levels A–D: the guarantees agents rely on, stated and proved against a high-level semantics. Levels E–G connect that to binaries and are on the back burner. "The running system" below says what is deployed and how each part is checked.

```
A   Histories        sets of changes; content = view of the op set       spec/Mochi/Spec/History.lean
A0  File kinds       generic serializable merge (Serial); graggles; fields  spec/Mochi/Spec/{Kind,Serial,Lines}.lean, spec/Mochi/Fields/
B   Landing          main log, CAS, read sets, staleness, gates          spec/Mochi/Spec/Landing.lean
B'  Facts            fact extractors; Lean proof gates P1–P6             spec/Mochi/Spec/Facts.lean, spec/Mochi/Facts/
C   Agents           workspaces, flags, reports, refresh, resolve        spec/Mochi/Impl/Agent/ (done; concurrency theorem open)
D   Store            objects, snapshots, pushout merge, WAL, cost, crash spec/Mochi/Store/, Impl/, Crash/ (done)
E   API              mochid, wire protocol, forge queries                spec/Mochi/Remote/, spec/Mochi/Forge/ (done, not as an LTS)
F   L programs       mochid, mochi, mochi-fuse in con-agua's L               (back burner)
G   Binaries         x86-64 ELF (Kraken), AArch64 ELF (GDM), Mach-O       (back burner)
```

## The running system (2026-12-08, milestone M1)

Mochi develops itself. The canonical store is served by `mochid` at
`https://mochi.kirancodes.me`; agents check out workspaces from it and land with
`--remote`; the forge rebuilds after every landing; GitHub gets an hourly mirror.
Milestone M1, base Mochi that the fleet can dogfood, was closed in change 96. The box runs build 85 (protocol 3). Change numbers below are Mochi changes.

| Part | What it is | Evidence | Not yet |
| --- | --- | --- | --- |
| `mochid` daemon (C18) | One process holds the store. Its memory is a cache of the durable log; landings go one at a time through the proved engine and store protocol, reads run in parallel (`docs/mochid.md`). | `daemon_run` (T10 holds unchanged), `daemon_snaps`, `load_append`, `planOn_*`; `daemon_crash_test.sh` compares answers with a full replay. | `restart_extends` is proved, but that only the in-flight batch follows the cache's bytes is checked, not proved. |
| DoS limits | 16 reads; 1 landing running and 8 queued, reserved for landings; size and time caps; a landing over its cap stops the daemon before `begin`, so nothing is written. | `admit_bounded`, `landing_reserved`, `read_keeps_lands`, `checkHead_cap`, `checkHead_auth`; `limits_test.sh`. | No memory watchdog on macOS. The accept loop and watchdog are trusted (`docs/TCB.md`). |
| Idempotent landing | A retried request gets the original change, with no new batch. | `land_twice`, `resolve_twice`, `remote_land_twice`, with `reply_survives`; `daemon_crash_test.sh` (random SIGKILL and restart), `retry_test.sh`. | Matched by content (agent, intent, base, files); a landing P4 rewrote is not matched. |
| Protocol versions, `mochi upgrade` | A request of another version is refused in its own encoding; `mochi upgrade` installs the client of the remote's protocol, checked by hash and version; installed clients check the canonical build before dispatch. Custom clients retain opt-in refusal retries. | `decodeRespAt_respFor`, `versionError_encodeResp`, `accept_sound`, `upgradeNeeded_refusal`; `upgrade_test.sh`. | |
| Lock-free local reads | Read-only commands on the daemon's store read log, objects, marker, log again (change 29). | `lockFree_clean`; `lockfree_check.py` (every interleaving); 579 reads during 200 landings, none blocked. | |
| EINTR-safe store calls | Every store system call is retried when a signal interrupts it. The lock is taken in C (`spec/c/mochi_fs.c`), because Lean's `Handle.tryLock` crashes on EINTR, and writes continue after a partial write (change 73). | `tools/remote/eintr_test.sh`: a shim fails a quarter of the calls and makes writes partial, and the output and store stay the same; the lock is taken under a real SIGALRM every 200 µs. | Trusted shell (`docs/TCB.md`). |
| Build-aware upgrade | Deploys stamp the checked-out change into the client (`Mochi.buildChange`, `mochi version --build`) and publish it as `dl/vN/head`. `mochi upgrade` also fetches a newer build of the same protocol (change 75). | `needsFetch_build`, `needsFetch_sound`, `acceptBuild_sound`, plus a brute-force `#guard`. | Clients from before this need `mochi upgrade --force` once. |
| Multi-project hosting | A registry (`tools/site/mochid/projects`). Each project has its own `mochid` daemon at `/NAME/api`, with its own token, forge pages and hourly GitHub mirror; mochi stays the bare URL. The mirror exports from a snapshot, which fixed it hanging on the daemon's lock (change 81). | `route_project`, `route_sound`, `route_injective`, `parse_valid`; `projects_test.sh` (Caddy agrees with `route` on 400 paths; two daemons with separate tokens stay apart). | Cove is registered; its store is empty and it has no forge page yet. |
| Remote workspaces and landing | `workspace new`, `land`, `refresh`, `resolve`, `conflicts` with `--remote`: same output, exit codes and JSON as local. | `remote_eq_local`, `client_performs`; `remote_test.sh`, 18 commands, byte-identical stores. | |
| Refresh | Moves a workspace onto main's head keeping its edits; refuses with exit 4 when main has an open conflict (changes 24, 40). | `refresh_store`, `refresh_reads`, `refresh_open`; `agent_workflow_test.sh`. | |
| Self-contained land reports | Stale reports carry the changed hunks of what was read; conflict reports carry both sides (change 24). | `segsOld_segsOf`, `segsNew_segsOf`; `report_check.py`. | |
| Resolution of flags | A flag on a file a resolve re-created closes by reading the file now at its path (change 23). | `resolvedBy_sound`, `resolvedBy_complete`; the E1 pilot spent 2.3M tokens on this bug. | |
| Stale flags | Files read (fanotify on Linux, or claimed); declarations used (C14 P5); modules a built Lean file imports (C15b, change 43, wire v3). | `staleBy_iff`; `land_decl_same_block`, `declFlags_ok`; `land_graph_sound`, `graph_cover`; `graph_reads_check.py`, `graph_reads_spec_test.sh` (spec/: 267 modules, 1,099 edges). | Build-graph reads need `tools/lake_imports.py` run first; Lake's graph is trusted. Python reads at function level measured, no gain on the pilot (0 of 3; change 35), so not built. C13-Q1: fanotify reads not yet fed to `land`. |
| Conflicts on main, dropped items | Only files in main's tree count (change 31). Since change 84 `mochi conflicts` also lists *dropped* items, edits to a file a landing removed without seeing it, with their lines, and *tree* items, the files of a conflicted tree. | `Repo.mem_conflicts`, `conflicts_nil`; `treeConflicts_nil`, `mem_dropped`. | |
| No silent drops | A landing that re-creates a conflicted file can leave another agent's edit in no file of main. Since change 84 such an edit stays listed until a change that saw it removes the file or resolves `F<inode>`. A land from a conflicted base is refused, and so is a land or refresh that would settle a base conflict without naming it. `workspace new` works on a conflicted tree (`docs/agent-workflow.md`). | `no_silent_drop`, `settles_sound`, `lenientTree_clean`; `tools/drop_check.py`; the E1 C-r3 scenario in `agent_workflow_test.sh`. Found by E1 pilot C-r3, where a resolve dropped another agent's `IsRegex` with no flag. | |
| Merge-heads folding | The forge folds `merge heads` changes out of the change list, keeping the past relation (changes 57, 59). | `fold_path_iff`, `changes_past_iff`, `mergeIds_thin`. | |
| Lean facts, P1-P3 gate (C17) | `leanfacts` runs Lean's elaborator in process and writes `.mochi/facts`; `mochi land` flags a landing that changes a pinned statement, gains an axiom or loses a theorem (change 16). | `extractB_mem`, `exprHash_inj`, `incrRaw_eq`, `verdict_ok_iff`, `verdict_is_spec_gate`; spec/ under an 8,000 MB budget: 266 modules, 18 processes, 7 min 48 s (change 38). | Nothing on the box writes the facts at landing, so Mochi's own landings are not gated. |
| P4-P6 (C14) | Same-statement proofs do not conflict (first lander's kept); declaration read sets; `sorry` obligations as a claimable queue. | `p4Rebase_spec`, `p4_race_check.sh`; `land_decl_same_block`; `mem_obligations`, `queue_store`. | |
| Typed manifest merges (C15c) | `lean-toolchain` and `lake-manifest.json` merge per field (changes 45-52). | `fields_iff_spec`, `disjoint_clean`, `printFields_denotes`; `fields_check.py` (111,453 histories), `fields_land_test.sh`. | Bytes still merge as lines; storing them as fields needs a per-path kind. |
| Shared build cache (C15a) | `mochi build-cache get/put`: Lake outputs keyed by input hashes (change 44, `docs/build-cache.md`). | `valid_recorded`, `get_sound`, `put_get`; box 46.8 s cold vs 2.9 s cached; MBP 48.6 s vs 5.4 s from a local dir. | Filled by hand, not after landing; no GC; slower than a cold build over the MBP's home link. |
| Copy-on-write workspaces and build outputs | Workspace files of 8 KB or more and Lake outputs are clones from one per-machine cache (`~/.cache/mochi/cas`): `clonefile` on APFS, `FICLONE` on btrfs and XFS, written normally on ext4. Also `workspace status`, `workspace gc`, `workspace list` (with the server's stale list), a free-space floor, and `mochi status` (change 68, `docs/disk.md`). | `statusActs_all` (status only prints), `get_sound`; `tools/disk_test.sh` checks that files equal the base plus edits for cloned, uncloned and fallback workspaces, and that ten workspaces of a 4 MB file take no extra space on APFS. | The placement is trusted shell; the decisions come from proved facts. |
| The forge (C16) | A static site of proved forge answers: change pages load lazily (change 28), raw files byte for byte, Pygments colours and Lean outlines computed at build time. | `blame_sound`, `serve_twin`; `site_check.py` opens every view in headless Firefox. | |
| Markdown rendering | Markdown files and READMEs render like GitHub, with a Preview \| Code toggle (a line permalink opens the code) and fenced blocks coloured at build time (change 87). | `site_check.py` opens a Markdown file rendered, as code and at a line range. | Not on the live forge yet: the page there (built 20:06 UTC) predates it. |
| Forge CI and mirror | `mochi-after-land` rebuilds the site from a snapshot of the store after each landing; `mochi-github-sync` (hourly) fast-forwards GitHub's main. | `exportCheck_sound`; GitHub's main has `mochid` commits for changes 34, 50, 60. | |
| Deploy from Mochi | `deploy-from-mochi.sh` builds from Mochi's head in a read-only clone and publishes clients under `/dl/vN` (changes 11, 14, 30, 60). | Deploys no longer land `merge heads` changes (13, 15, 17 were); `/dl/version` is 3, built from change 61. | |
| mogi stack-overflow fix | Every command overflowed once `.mochi/objects` passed about 20 MB (core's list equality at boot); now a proved loop (change 47). | `listEqTR_iff`, `@[csimp]`, no new axioms; all 37 sweep MISMATCHes were this; langlib's 1,031 files byte-identical after (change 56). | |
| Index memory, wasm read side (C21) | Forge reads skip per-op pasts; deep recursions became loops (changes 32, 34). | `answer_thin`, `answer_srcOfT`; `impl_check` about 586k checks per seed, 0 failures; mochid `changes` 2.74 s / 3.79 GB → 0.012 s / 1.68 GB; wasm in node equals native. | Not run in a browser yet (Chrome broken, Firefox stalls); the forge still serves prebuilt files; `raws` still costs 1.3 GB per read. |
| E1 eval harness | Claude Code agents on the box, arm A (git) vs C (Mochi), preregistered. Guards: arm C refuses git in any form; no arm edits the guards, settings or Mochi's log; `budget_watch.py` hard stop every 5 s (change 62). The PREREG amendment of Dec 8 evening (change 89, Kiran: D1 option a) puts change 84 in arm C, makes every earlier run a pilot, and starts a fresh comparison on build 85; the experiment page shows the comparison and the pilot separately (change 90). | Comparison: e1-0589-C done, 3/3 landed, 2/3 pass (2/2 without the IsEmail task defect, change 94), nothing dropped, 1.51M tokens. Pilot: arm A 8/9 pass over 3 Opus runs; arm C C-r3 hit the bug fixed in 84. | e1-0933-A waits for budget (37.29% of the 40% cap used); no result yet. |
| E2: PFR Lean workload (W4) | PFR at `6569112` (Lean v4.34.0) with proofs replaced by `sorry` along its blueprint (218 nodes, 497 edges). Arm C lands through the facts gate; the grader checks statements and axioms; `LEANFACTS_BUDGET_MB` extracts it one module per pass (change 83, `tools/experiment/w4/`). | `selftest.sh` with scripted agents: git conflicts on a proof race and lands a weakened pinned statement silently, while Mochi drops the second proof (`p4_dropped`) and flags the weakening. Arm C dry run on Opus: 3/3 proved, gate exact. | Arm A's dry run and every real run wait for budget. |
| Cove link protocol | Cove's remote-session protocol: UDP on the tailnet, everything in Lean (`docs/link-protocol.md`). Designed in change 80, revised after Kiran's review in 91 (timers, grace period, restarts, sleep, Tailnet Lock, lifecycle). Every statement proved in 93 (L1). The Claude Code adapter (L2, change 95): typed events and a typed send over a message table. | `reliable_no_loss`, `latency`, `good_no_loss`, `rr_wait`, `no_vanish`, `reboot_resumes`, `Idem.handle_twice`; adapter `deliver_step`, `hook_step`; `tools/link_check.py` (14 broken designs rejected), `cove_link_test.sh`. | L2 in progress; daemon and UDP carrier (L3), mochid over the link (L4), Tailnet Lock (L5) not started; decisions D5, D6 open. |

## What a file kind must guarantee, and what it cannot

**Order blindness and "every edit is visible" are cheap.** Any kind gets them by using the op set itself as the view, with everything a conflict. So they can't be the contract on their own: v1 of this file stated them as the laws, and those laws were near-vacuous.

The contract is `Serial.lean`, which is atom-level serializability:

- A kind is a sequential data type (`apply`). Each op declares the locations it reads (its context) and writes, and carries what it saw (happens-before).
- **Law:** ops that don't write each other's context commute. This is the honesty condition on footprints.
- **Schedule:** a listing of all ops that respects happens-before and never lets an op observe a concurrent write to its context.
- **Clean** means that some schedule runs; the result is what it runs to. Otherwise the file is a conflict, and the conflict is data.

Proved, with axioms only `propext`, `Quot.sound` and `Classical.choice`:

- `schedule_unique`: all schedules of the same ops give the same document (the swap argument, as in Mazurkiewicz traces and conflict serializability). So a clean merge is deterministic, whatever order changes arrived in.
- `denotes_unique`: a clean view denotes exactly one document.
- `sequential_clean`: a history where each op saw all earlier ones is always clean, and gives the sequential result. That rules out the trivial everything-conflicts kind.
- A clean result *runs every op*, each on a state that agrees with what its author saw. That is the meaningful form of "no silent loss".

**What can't be guaranteed in general:** that a clean merge is *semantically* right. Footprints are syntactic: one change renames a function and another adds a call to it on a distant line, and their footprints don't touch. Semantic conflict freedom is undecidable in general; Sousa et al. check it per merge by verification. Mochi stacks three nets, each catching strictly more:

1. **Atom-level serializability:** the kind's merge (above).
2. **Change-level serializability (S1):** read sets of files or declarations, so a clean textual merge over something the agent read is flagged as stale.
3. **The semantic gate:** build and tests, and for Lean, kernel re-checking. For "this Lean project still checks", the gate is complete.

**How Pijul compares.** Lines are graph vertices named by (change, index). Edges are labelled with the change that introduced them, and deletion relabels edges as dead. There are three kinds of conflict:

- **order conflicts:** live lines with no path between them, or a cycle;
- **deletion conflicts:** a "zombie" line with both live and dead edges, i.e. a concurrent insertion into deleted context;
- **name conflicts:** for files and directories.

Pijul's patches commute, so it is a CRDT, but nothing is mechanically proved. Its theory is Mimram & Di Giusto's pushout completion. Darcs's commutation-based theory had soundness and exponential-time problems.

In Mochi, graggles are the *efficient representation* of the lines kind. **The interesting theorem** is that the graggle render refines the generic serializable kind, which means Pijul's conflict classes are exactly the non-serializable cases. Our first graggle (`Lines.lean`) fails this: it lacks deletion conflicts, so a line inserted into a concurrently deleted block survives silently. The generic contract catches this. That's the point of stating the contract generically.

Related verified work: Gomes et al., *Verifying strong eventual consistency* (OOPSLA'17, Isabelle, RGA text CRDT); Burckhardt et al., *Replicated data types: specification, verification, optimality* (POPL'14); Attiya et al.'s strong list specification (PODC'16); Liang & Feng, *Abstraction for CRDTs* (PLDI'21).

## Lines kind: Pijul's graggles proved correct (done, 2026-11-15)

`Mochi.Lines.graggle_iff_spec` (`spec/Mochi/Lines/`, about 1,800 lines of proof, axioms only `propext`, `Quot.sound` and `Classical.choice`) states that, for every well-formed multi-agent history, the Pijul graggle is clean and flattens to `d` iff two things hold:

- there is no deletion (zombie) conflict;
- every serial explanation yields `d`. A serial explanation is any happens-before-respecting order of the ops, with each insert placed anywhere between its context lines, and deleted lines kept as tombstones.

So Pijul's order conflicts are exactly nondeterminism, and its deletion conflicts are exactly the zombie rule. The spec was found by brute force: the footprint and live-list versions were both refuted, and the second was refuted by a counterexample, `crossedAnchors`, that one of the provers found. The final spec was checked against 111,000 histories before and during the proof. The proof is split into `Proof/{Zombie,Sound,Swap,Exists}.lean`.

## Level A: histories (done, proved)

- `Change`: id, deps, edits (path plus a kind-specific op), read set, metadata (agent and intent hash).
- `view S p := (kindOf p).render (opsAt S p)`.
- `view_congr`: T2, the view depends only on which changes are in `S`.
- `view_conserves`: T4, every op of every change in `S` is visible.
- `InPast`: causal past through deps. `WF`: ids unique, deps closed.

## Level A0: file kinds

- `SeqType.toKind` (done, `Serial.lean`): the generic contract above.

- `Kind` is a structure: `Op`, `View`, `render`, `render_perm`, `Reflected`, `conserve`, and `Clean`.
- `Lines.kind` (done): a graggle given by predicates over the op set. An insertion names its neighbours and a deletion marks a line dead. A file is clean when its live lines have exactly one order consistent with the edges, passing through dead lines.
- `Fields.kind` (C15c, done, `spec/Mochi/Fields/`, `Store/FieldsKind.lean`,
  `docs/proof-plan-fields.md`): the typed merge for `lean-toolchain` and
  `lake-manifest.json`. An op assigns one field (`set k v`, or `none` to remove
  it); a field's live writers are those no writer of *that field* saw, and a
  field conflicts when two live writers disagree. `fields_iff_spec` is the
  field analogue of `graggle_iff_spec`: on every well-formed history the view
  denotes `d` iff every hb-respecting serial explanation does, so a field
  conflict is exactly nondeterminism at that key and nothing else is a
  conflict. Because the document is a function `Key → Option Val` and `step`
  is total, the only nondeterminism is the order of concurrent writes to one
  key, which is why a conflict belongs to one field: `value_local` and
  `conflict_local` make a field's value and conflict status functions of the
  ops at that field, `disjoint_clean` makes two changes over disjoint fields
  merge cleanly to both documents at once, and `clean_applies` is the
  non-vacuous conservation (every op's assignment *is* its field's value
  unless a writer of that field that saw it replaced it). `sequential_clean`
  rules out the trivial kind. Keying packages by `name` rather than by
  position is what makes concurrent dependency edits independent.
  The two files are `Fields/Lake.lean` (`manifest_roundtrip`,
  `manifest_reparse`, `toolchain_roundtrip`), and `Fields/Three.lean` turns a
  landing's three documents — the change's base, `main`, and the workspace —
  into one history (`hist3`, well formed by `hist3_hist`), so `mochi land`
  reports the conflicting *fields* of `lean-toolchain` and
  `lake-manifest.json` by running the kind itself (`Impl/Agent/Cli.lean`:
  `fieldStatus`, `withFields`; `withFields_all` keeps `land_runs`). The
  whitespace Lake writes is read untrusted-but-checked: `minify` strips it and
  `wsEqB` then checks the file against the canonical encoding of what was
  parsed, so a reading carries `WsEq` (`manifestOfFile_wsEq`) and a `minify`
  bug can only make the typed layer decline. The
  files' bytes are still merged by the lines kind: storing those paths *as*
  fields needs `kindOf` to be a function of the tree (the `.gitattributes`
  plan below), a cross-cutting change to the path dispatch of the
  implementation, the forge and the fast store. Evidence:
  `tools/fields_check.py` (111,453 histories, 0 mismatches),
  `Fields/Tests.lean`, `Fields/LakeTests.lean` and
  `tools/fields_land_test.sh` (the three behaviours against the view, the
  serial explanations, and the real `mochi` binary).
- Next kinds:
  - `Opaque`: a multi-value register, where concurrent writes leave several live versions, which is a conflict.
  - `LeanDecls`: declarations as atoms, which gives P4 (two proofs of the same pinned statement are not a conflict).
  - `Tree`: rename and move as ops on a directory graph.

## Level B: landing (done; S1 and P1 proved)

- `Repo`: `store` (append-only, G1) and `main` (the landing log, the only mutable state, G3).
- `Step`: `submit`, and `land`, which is a CAS append to `main` guarded by `deps ⊆ main` and the gate.
- `Stale r c`: a landed change that `c` did not see wrote a path that `c` read.
- `content_order_independent`: T2 at the repo level; the landing order of the same set is irrelevant.
- `serializable`: S1. If `c` is not stale, every path it read has the same content on main as in `c`'s causal past.
- `Conflicted`, `FlagsOK`: a landing records `Flag.stale` and `Flag.conflicted` (a list, since a change can be both), so staleness and conflicts are *data* in the log (G4 "never silent").
- T11, the op log: `LRepo`/`LStep` log every op with `main` after it. Undo is jj's `op restore`: `restore k` sets `main` to log entry `k`'s value, is gated like a landing, and is itself logged, so it can be undone. `undo_restores` (right after any op, undo gives back the previous `main` and content), `LRun.prefix` (the log and the store only grow), `Step.logged`/`LStep.repo_step` (logged steps are Level B steps or gated restores).
- M1 implementation (`Impl/Landing.lean`, done): an executable engine generic in a content `Backend` and an `ExecGate`, with a past cache that decides `Stale`, per-entry content snapshots (O(1) restore) and CAS by version. `land_refines` etc. (every operation is an `LStep`, flags satisfy `FlagsOK`), `land_complete`/`restore_complete`, `exec_proofGate`. Evidence `tools/land_check.py`.
- G2 (`Impl/LandingIndexed.lean`, done): the same engine over `Std.TreeMap`/`TreeSet` indexes, with every map operation counted in a `Cost` monad. Stale is decided by counting: per path, how often landed changes write it against how often the change's causal past does. A last-writer index is not enough, because of concurrent writers. Each landed change caches its causal past and write counts, and a merge absorbs its other parents by a depth-first walk that stops at the first parent's past. `land_sim` etc. (same results as the list engine, so `iexec_refines` gives `LRun`s), `land_cost` (at most `9·(1 + |deps| + |reads| + |writes| + merge)` map operations, where the merge term covers what the other parents bring that the first lacks, as in `Store.land_cost`), `land_cost_single` (at most one dependency: no history term). Evidence `tools/land_index_check.py`.

## Level B': facts and proof gates (P1-P3 proved)

- A fact extractor is any function of content (G7); D1 says it must factor through `content`.
- `LeanFacts.Decl`: name, statement hash, uses, axioms, and whether it is a theorem.
- `PinnedStable` (P1), `AxiomConserving` (P2), `NoSilentLoss` (P3), combined as `ProofGate`.
- `pinned_invariant`, `axiom_invariant`, `noSilentLoss_invariant`: along any run of the gated system, P1-P3 hold between the start and every later state; `proofGate_invariant_logged` includes restores (undo).
- The invariants assume `SubmitInvariant extract` (a submitted change not on `main` leaves the facts alone; every content-based extractor has it, `SubmitInvariant.ofContent`) and start from a state whose `main` names submitted changes. The earlier unconditional hypothesis made the extractor blind to the store, so for content extractors the invariants were trivial (`submitInvariant_unconditional_trivial`). `test_engine_proofGate` instantiates the whole chain for the test engine.
- P3 requires the surviving declaration to still be a theorem. Without that the gate is not transitive (theorem → sorry-free def → deleted, each step passing), and the P3 invariant is false.
- C17 (`spec/Mochi/Facts/`, `docs/proof-plan-c17.md`, done): the extractor, instantiated. Mochi imports Lean as a library and runs the elaborator in its own process, reading declarations, elaborated statement hashes, references, transitive dependencies, axioms (as `CollectAxioms` collects them) and `sorry` straight off `Lean.Environment` — not from `lean4export`. `extractB_mem` is the membership law `ExecGate.facts` asks for, so `factsGate`/`facts_proofGate` carry P1-P3 to the elaborated facts; `exprHash_inj` makes a statement hash mean the statement; `facts_twin` puts the facts on the store C9 already reads; `incrRaw_eq` makes re-extraction incremental, keyed on each declaration's interface. Command: `leanfacts`. Evidence: `factscheck` on `spec/` itself.
- **The gate on `mochi land`** (`Facts/Land.lean`, done): the facts are derived data in the store (`.mochi/facts`, `WS/.mochi/facts`, policy in `.mochi/pinned`), written by `leanfacts` and read by `mochi land`, so the gate runs in the proved core without `mochi` linking the elaborator. `verdict_ok_iff`/`flagged_iff` (flagged exactly when the gate fails), `mem_verdict_pinned`/`mem_verdict_axioms`/`mem_verdict_lost` (each list is exactly the spec's counterexamples), `verdict_is_spec_gate` (it is `Spec.gate` at the elaborated extractor). Landing never blocks: the verdict is a flag beside `stale` and `conflicted`, with a `gate` event and exit 3. `leanfacts gate` recomputes it exactly from the store (`verdictAt_is_spec_gate`).
- P5 at declaration granularity: `Agent/Decls.lean` with the text provider (atoms), `Facts/Decls.lean` with the elaborated one (names). `factStale_iff`, `declFlagsE_ok`.
- P6: obligations, as `sorry` facts with a queue (`Agent/Queue.lean`); over elaborated facts an obligation is a declaration whose proof really uses `sorryAx` (`Facts.obligations_sorry`).

## Level C: agents (built; the concurrency theorem is open)

Built in `spec/Mochi/Impl/Agent/` and described in `docs/agent-workflow.md`:

- A workspace is a change under construction. Writes extend its edits, and reads extend its read set (files, declarations, build-graph imports).
- `land` never blocks. Every agent command is a sequence of `mochi` commands on the store files (`agent_runs`, `agent_twin`), and each process replays the store through the proved engine (`replay_spec`), so landings serialised by the store lock are runs of B.
- Resolver loop: a flagged landing is an `L` item, a conflicted file an `F` item; `resolve` closes them (`resolvedBy_sound`, `resolvedBy_complete`). `refresh` is the cheap path after a stale flag.

Open:

- The theorem that every interleaving of agents yields a run of B is stated by construction (one process at a time under the store lock), not as a theorem over concurrent clients.
- Footprints as advice: `predictConflict w₁ w₂` sound if, whenever it says no, landing both gives no conflict and no staleness between them.

## Level D: store (done)

Proved: refinement and snapshot = render (`head_eq_content`, `union_isPushout`, Q4), landing cost (`land_cost`, C1), crash T10 (`t10`, `t10_stable`, Q5-Q8), integrity T7 (`cache_sound`, `Impl/ObjStore.lean`). The plan as first written:

The state is closer to the implementation:

- A content-addressed object map (`Hash → Obj`).
- A changeset WAL.
- A snapshot per landed change (tree of blob hashes, with conflicts as objects).
- Derived indexes.

Theorems:

1. **Refinement:** an abstraction function `abs : StoreState → Repo R`, and every store operation simulates a Level B step (or a stutter).
2. **Snapshot = render:** the stored snapshot at `main` equals `view landed`. For lines, this is that a graggle pushout of two snapshots equals the render of the union of their op sets.
3. **Cost C1:** a cost-instrumented semantics where every operation's store accesses are bounded by the change size times log n.
4. **Crash T10:** the Perennial-style crash relation (`ExtSemantics.crash`) over a Ferrite-style durable/volatile filesystem model, and crash adequacy, so recovery reaches `abs` of a prefix that contains every acknowledged write.
5. **Integrity T7:** caches that hold only values fetched by hash agree with the store.

## Levels E–G (back burner)

- **E:** `mochid` and its wire protocol exist and are proved against the local commands (`remote_eq_local`, `Wire.decodeReq_encodeReq`); what remains is the protocol as a labelled transition system. Frontends (CLI, FUSE, forge UI, mogit) are arbitrary clients, and the theorem is that A–D's invariants hold for every client behaviour.
- **F:** `mochid`, `mochi` and `mochi-fuse` written in a fork of L, refining D per function, using con-agua's method.
- **G:** `compile_correct` to Kraken x64 (exists), plus new backends for GDM AArch64 ELF and Mach-O with libSystem contracts.

## Ignore rules and git interop

- **Ignore rules are derived data of the tree (D1).** `.gitignore` files use git's exact pattern language and precedence: per-directory files, then `.mochi/info/exclude` (the counterpart of `.git/info/exclude`), then the user's global excludes file. Because they are ordinary versioned files, they merge like any other file. A Lean `ignored : Tree → Path → Bool` is the spec, differentially tested against `git check-ignore` on fuzzed patterns and paths.
- **Snapshot law:** a workspace snapshot contains exactly the tracked paths plus the untracked, non-ignored ones. As in git, a tracked file stays tracked when an ignore rule later matches it.
- **Ignore changes are flagged.** A change to `.gitignore` that would untrack or hide existing files is a *visible* effect in the forge, never silent.
- **`.gitattributes` chooses the file kind:**
  - `merge=`/`diff=` drivers map to kinds: `binary` and `-text` → Opaque, a registered kind name → that kind, the default → Lines.
  - `eol` and `text` normalisation is part of the Lines kind's `Doc` encoding.
  - `kindOf` therefore becomes a function of the tree. A change that alters a path's kind is a conflict with any concurrent edit of that path.
- **Other git features:** `.gitmodules` submodules are flattened into the monorepo at import; Git LFS pointers are resolved into blobs at import; `core.autocrlf`-style settings map to the eol attribute.

## Order of work

1. **A0 kinds:** a lines instance of `SeqType` with the `commute` law proved (the honest footprints for insert-after and delete), then `Opaque` and `Tree` with renames, then ignore rules and attributes. That covers arbitrary files.
2. **B:** flags in the log, undo, and the P2/P3 invariants (done).
3. **D, the snapshot = render refinement for lines.** This is the riskiest theorem and the one that validates the design, so do it before C.
4. **An executable reference implementation of D in Lean,** differentially tested against git, jj and pijul on replayed history from your repos. This is the first usable system.
5. **C:** agents and the forge on top of the reference implementation.
6. **D: cost and crash.**
7. **E–G.**
