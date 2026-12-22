# Refresh after a historical conflict

A workspace can start at a change that had open file conflicts. In the
Kensa replay, 436 had four undecided files and 440 resolved them. A dirty
workspace based on 436 can now move to 442 if its edits are independent.
Use the same workspace for a retry.

## Reading a failure

| Evidence | Meaning | Action |
| --- | --- | --- |
| A failed status request before any refresh request | The client could not capture the workspace state and modes. | Check preflight separately. The planner never saw these edits. |
| A successful transport reply and a CLI error about historical conflicts or overlaps | The planner could not prove the edits independent. | Compare the listed paths, local edits and main. Keep the workspace. |
| An open head with unresolved files | The head still has conflicts. A dirty refresh refuses. | Run `mochi conflicts`, reconcile the sides and use `mochi resolve`. A clean checkout can move with explicit conflict sides. |
| A changed read | Main changed an input recorded by the workspace. | Re-evaluate the dependent work. Refresh does not clear the read set. |
| A stopped planner, resource refusal or exhausted deadline | The attempt could not complete within its allowance. | Diagnose the limit. Expiry never triggers an internal retry. |
| Two publications overtaking the two preparations | Neither prepared plan was current at dispatch. | Retry refresh in the same workspace after publication settles. |
| A workspace spelling alias | A client write or removal may select an existing entry under another spelling. | Inspect the spellings and use a filesystem that distinguishes them. |

A successful CLI exit, the resulting base, file contents and modes, and the
actual object/log delta determine completion. A journal entry labeled
`answered` can describe a planner refusal. A disconnected client can have
an unknown result. Inspect the workspace and main before retrying.

## Safety and work

* `IndexedConflictStatus.machine_eq` equates the fallback with the mapped
  status machine on a numbered main change with the load, reader, cache and
  table invariants. A missing dictionary is normal on a conflicted base.
  Resource failures still refuse. The fallback uses the original deadline.
* `RefreshConflictView.sides_eq` and `files_eq` preserve side order and file
  bytes. `RefreshFrontier.cachedViews_eq` includes the reply transformation.
  A resolved target skips the second scan for side writes. The number of
  ordinary file graph fallbacks in a view is exactly its number of missing
  or mismatched selections (`measured_eq`). This excludes construction of
  the tables, side rendering and fetching text.
* The reference dirty historical branch requires strict trees, a resolved
  target, untouched first sides, and stable bytes, identity and kind for
  edited existing files. It rejects a removed upstream path that is still
  present locally. `CheckedOverlay.checked_side` and `checked_edit` relate
  successful decisions to whole path slices, including deletion. The
  byte-array and loaded paths share the decision. The edit list is computed
  once and shared between checking and application.
* The historical guard compares edited paths with target rows the overlay
  can install. `independent_separate` and `separate_prefix` exclude both
  directions of folded prefix collision. A pair needs a distinguishing
  ASCII component. This conservative rule can reject distinct Unicode
  names. Path comparison can still scan the target once per edit-list
  entry. This is intended for sparse edits.
* The client checks all ordinary workspace write and removal destinations
  before applying actions when it has captured edits. If an unobserved
  spelling resolves to an existing leaf, it stops. This uses the same
  workspace walk as mode capture and avoids following ancestor links.
  The shell assumes a stable workspace, correct filesystem operations and
  status from that base. It cannot reconstruct distinctions already lost
  at checkout. A folding checkout can carry a pre-existing directory case
  difference as a local deletion and addition. The client warns when
  a supposedly removed path still selects a file. This can also happen on
  an intentional case-only rename. Check paths on a case-sensitive volume
  before landing. In particular, a later land from a folded checkout can
  silently revert upstream edits. The warning does not block that land.
* Resolve retry and typed resolution invoke the same refresh client with
  the original remote and project flags. A failed probe retains the
  original refusal. A committed JSON resolve retry suppresses the exact
  text announcement for a mode change already named in the reply.
* Each stale mapped ticket is terminal. The writer discards it without
  effects and wakes the original handler, which can prepare one replacement
  from the latest publication outside the writer. Both attempts use the
  original request and admission time. `MappedRetry.prepared`, `accepted`
  and `retry_bound` enforce fresh dispatch and a single shared budget under
  a monotone clock and a child respecting its allowance. A second move
  refuses. `turns_bound` counts at most twice the queue capacity in selection
  turns after two successful joins. It excludes preparation, scheduling,
  and elapsed service time. Neither the queue nor the OS guarantees a
  wall-clock response time.

## Private reproduction

Use a case-sensitive volume, a loopback daemon, and fresh private copies.
Keep logs and source data private. Verify frame boundaries before taking
prefixes. For the 476-change source there are 476 object and 952 log
frames. The 442 prefix must contain 442 and 884 respectively. Exclude
startup and warmup. Use the release 2003 CLI for both arms. Keep the pool
at two, child memory at 7500 MB, the hard planning deadline at 180000 ms
and the status dictionary limit at 96 MB.

1. Check out 436 both from the pre-resolution prefix and by number from
   the 442 store. Check out 442 independently. Compare exact paths against
   the stored tree before applying edits.
2. Append a line to an unchanged file, add a file, set the executable
   bit of another unchanged file and record an unaffected file as read.
   Apply the same edits to the independent 442 checkout for the oracle.
3. Run the actual client refresh. Inspect preflight, queue, plan, replan,
   outcome and durable count. Check the resulting base, all working file
   hashes, link targets, mode bits, mode baseline and reads. Compare both
   store files byte for byte. The old `.mochi/conflicts` side files can
   remain as recovery material after the resolved move.
4. Repeat from both 436 checkouts with no edits, deletion, a mode-only
   edit, an edit to a conflicted file and a read of an upstream edit.
   Try a dirty refresh to the still-open 438 head. Verify refused attempts
   preserve the workspace and store.
5. For the generation race start from dirty 436 against 442. Stop the
   first private refresh planner after status, publish a peer's file as
   change 443, then resume. Compare the resulting workspace with 442
   plus the peer file and local edits. Require one durable publication,
   443 objects and 886 log frames. Include the hold in wall time.
6. Keep 453 against 476 as a preflight control. In this replay both
   builds refused at the 96 MB status basis limit. Neither reached the
   planner. A planner retry cannot help that request.

The public synthetic fixtures need no Kensa data. From the repository
root after building `mochi` and `mochid`, run

```sh
python3 tools/remote/historical_refresh_test.py
python3 tools/remote/refresh_alias_test.py
python3 tools/remote/mapped_writer_test.py
python3 tools/remote/hot_refresh_test.py
bash tools/refresh_snapshots_test.sh
```

Use `--baseline` with the historical test and both 2003 binaries to
verify the old refusal. Run the alias test with temporary directories on
each filesystem type. Also run `bash tools/resolve_race_test.sh` and
`bash tools/fields_resolve_remote_test.sh` for the internal refreshes.
The snapshot comparison uses GNU cp.

## Measurements on the MBP

These are fresh mapped daemons on private case-sensitive copies. The
edits were reconstructed. The production request bodies were unavailable.
The time includes preflight and local application. Other builds were
active. The samples are too small for a reliable p95. The table gives
medians and maxima in seconds for calls that returned a reply.

| Daemon with 2003 client | Result | CLI | Status | Plan | Peak summed RSS, MiB |
| --- | --- | ---: | ---: | ---: | ---: |
| 2003 `28ac0daa03e5` | 2 refusals at 436 | 25.576 / 26.085 | 18.597 / 19.181 | 4.637 / 4.831 | 7,556 in one run |
| Candidate on 2006 `c61756750cca` | 3 successes at 442 | 7.735 / 8.873 | 1.929 / 2.228 | 3.911 / 4.433 | 2,785 / 2,792 |

In four additional fresh 2003 attempts the harness stopped the run during
status when summed RSS passed 8,500 MiB. No 2003 attempt completed the
move. The samples sum the daemon and direct children roughly every
100 ms, excluding clients. This can double-count shared pages. The
harness guard and daemon limits were unchanged. These results cannot
estimate production latency or the Linux memory limit.

All three candidate checkouts matched the independently edited 442
checkout, including file modes, links, recorded reads and mode baseline.
The only additional metadata was 20 retained recovery files. Neither arm
changed the object or log bytes.

The real peer race on 2003 ended stale after 28.458 s including a 7.758 s
hold. The candidate reached 443 in 20.686 s including a 9.395 s hold.
Peer queue time was 0 ms. Attempt two had 166,882 ms left and took
3,915 ms. All 1,830 working files matched, with reads preserved. The
peer alone published. Sampled summed RSS peaked at 7,719 and 2,645 MiB,
respectively.

One fresh replay with the rebuilt client `329591aebaf2` and candidate
daemon also reached 442 with the same oracle. It took 13.535 s including
5.571 s to the first project reply. Keep this run separate from the
released-client comparison.

With the rebuilt client, the twelve clean, dirty and adverse cases
across the two source checkouts passed. Eight advanced with the expected
files and four refused without changes. Both dirty attempts against
the still-open 438 head refused and named the conflicts. The separate
folding-volume replay reached 442 in 8.866 s. It warned about 14 paths
and matched the independent checkout on that volume. That comparison
cannot establish a lossless checkout of differently spelled directories.
No Kensa land was attempted from that checkout.
