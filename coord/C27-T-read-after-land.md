# C27-T-read-after-land

The loaded worker acknowledged a landing before publishing its new read
bundle. `stepTab` and `rowsFor` ran between those two operations. Status,
conflicts and CLI log pin `d.pub`; during that interval they could still
read the preceding generation. A long flags-table extension made the
interval visible for tens of seconds.

The worker now finishes the same tables and calls `publishPub` before
resolving the job's answer promise. A read started after the reply pins
that generation or a later one. Reads already in flight may finish on
their earlier pinned snapshot. Batchless deliveries retain the current
bundle. The mapped worker already uses the required ordering.

This changes trusted shell sequencing in `Mochid.lean`. It preserves the
existing planner, WAL operations, durable acknowledgement, tables and reply
bytes. Table preparation is now included in the landing's response time;
P2's flags-extension work remains separate.

## Evidence

Gates' retained `main1` pair on the Framework reports 1,281 checks and two
differences, `request3.out` and `request3.err`. Mapped status says change
16895 is on main. Loaded status says `change 16895 has not landed`.
The loaded journal records the acknowledged landing followed by a status
planned on generation 0.

The new regression runs entirely on a private loopback daemon and generated
one-file store. After boot it makes `.mochi-flags.tmp` a FIFO. Linux's
`wait_for_partner` wait channel confirms that the existing cache writer is
blocked after committing the new change. No daemon code or delay hook is
injected. Log still shows the preceding generation at that point.

The pristine, locally rebuilt head-1065 binary returns `change 2 landed`,
`flags: clean` while the writer remains blocked. The test fails with
`land acknowledged before publishing its read bundle`. The fixed binary
keeps the acknowledgement pending. Releasing the FIFO lets publication
finish; immediate log, raw, show, status and conflicts reads succeed without
polling or retries. A batchless refresh retains generation 1. Result:
`checks 18 mismatches 0`.

```sh
python3 tools/remote/read_after_land_test.py
# Optional immutable old ELF: --mochid /path/to/pristine/mochid
```

## Proof boundary

`Mochi.Remote.ReadAfterLand.read_after_commit` identifies the next read's
advanced generation in the existing serial specification, for an arbitrary
preceding request history. `deliver_after_commit` identifies the original
machine's post-commit snapshot. `cli_after_commit_eq` preserves the existing
reference renderer on that snapshot. Only `propext`, `Classical.choice` and
`Quot.sound` occur; there are no new assumptions or foreign primitives.

The actual `IO.Ref` publication and `IO.Promise` ordering remain trusted
shell operations. The regression checks their ordering in the linked daemon.
Existing theorem statements and specification definitions are unchanged.

## Validation

All 15 build/runtime/text/TCB/board gates pass on refreshed head 1073.
Ordinary and loaded-hot remote/retry/crash/limits tests pass with unchanged
expectations. The loaded/mapped refresh comparison reports 36 checks, zero
mismatches. `no_sorry_text.py spec` reports zero.

The statement audit against an official pristine head-1073 workspace
preserves all 8,448 existing theorem types and 173 specification definitions,
with exactly the three theorems above added and no changes in meaning.
The source comparison confirms only that new theorem module and the loaded
worker's ordering/import differ from the matching baseline.

Earlier audits against 1065 and upstream changes in the checkpoint-clone
work are retained in `C27-T-read-after-land-evidence.json`. They do not belong
to this task. Workspace status has only the seven task files and no base
conflicts. Binary provenance and the initial discarded test attempts are
also recorded in the evidence file.

Change 1078 collided with textnote's 1076 diagnostic-text edit in
`Mochid.lean`. After refreshing to 1081, the merge preserves its timestamp
comment and `metadata` phase label plus the publication fix. All 15 runtime
and repository gates pass again on that merge. The theorem module remains
byte-identical to the clean matching-1073 audit; incoming checkpoint/boot
proof additions are untouched. The resolution names F1622806 and L1078.

Resolution 1085 closed F1622806 and L1078. It acquired a stale-only flag
because P2's 1082 added `Hot.StaleUnseen` to `ResolveThin` concurrently.
After refreshing the code workspace to 1087, all 15 gates pass again and
workspace status is clean. The final L1085 acknowledgement uses a fresh
workspace created by Mochi at head, with no Lean edits or build tree. It
records this evidence without carrying the previous build's read set.
