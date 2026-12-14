# Mapped CLI reads and conflicts (C27-R-mapped-cli-conflicts)

The mapped daemon now handles `/api/cli/raw/PATH` and `/api/cli/log/N`
directly. The bodies retain the existing remote binary/text formats, which
differ from the local `showRd`/`showLogRd` action renderers. Log rendering
streams the object scan and retains merge IDs plus the requested rows.

Conflicts use pinned mapped reads and the matching kept flags rows, without
constructing an FState or replaying the landing engine. The old cold path
called the whole-state planner. A second trap queried the mapped head for
every operation ID before checking whether it was a live file. The new scan
checks live membership first and preserves numeric order without allocating
the range or all edit IDs. Empty flag tables avoid unused landing-resolution
context. The existing refresh-before-resolve hint is included.

Local loaded conflicts consume the kept rows too. Large local stores select
the mapped compact reader using the existing size policy; `--no-mapped`
selects the loaded reader. The compact reader uses the daemon's canonical
fused tables. Cache validation reads small main metadata before constructing
either reader. The mapped HTTP deadline uses an asynchronous timer: sleeping
IO tasks previously exhausted six workers and stalled the sixth tiny read
for 30 seconds.

## Equality and assumptions

All 22 added theorems use only propext, Classical.choice and Quot.sound.
`CliReadRd.reply_eq` preserves complete loaded HTTP replies, with `raw_eq`
and `logText_eq`; `logTextStreaming_eq` is unconditional, including duplicate
IDs and unusual ordering. The per-key reader is the one underlying gates's
existing `showRd_eq` and `showLogRd_eq`.

`ConflictsRd.items_eq`, `acts_eq` and `plan_eq` preserve the reference item
list, byte renderings and hint policy. `plan_batch` and `plan_server` prove
that the reply has no store batch or server actions. `conflictsFrom_eq` and
`inodeBound_eq` are unconditional. The existing assumptions are Rd.Agrees,
FState.Inv and Agent.TabOK for flag rows. `preparedReader_eq` additionally
uses load success and the existing mapped-table Written certificate;
`preparedReaderFused_eq` is unconditional. `rowsFor_eq` and
`rowsForMain_eq` retain the existing prefix/hash/main-count/nodup validation.
That validation does not prove flag provenance from arbitrary text. Absent
or stale kept tables use the original fallback. The default selector is P3's.

## Validation

`tools/remote/mapped_cli_conflicts_test.py` runs real loaded and mapped daemons
on six private stores: empty, clean, file conflict, tree conflict, dropped
edits and resolved conflicts. It compares complete raw/log HTTP responses
and real CLI stdout/stderr/exit byte for byte, including binary/empty/Unicode
paths, log limits, conflicts text/JSON/all and stale tables. It also checks
store immutability and a batch of eight completed reads for timer starvation.

* Head1220 native baseline: 48 direct HTTP mismatches across 138 checks.
* Final native candidate: 158 checks, mismatches0; no refused routes.
* Existing mapped non-empty Bob resolve regression: 27 checks, mismatches0.
* Existing read-after-land regression: 18 checks, mismatches0.
* Full/default and native builds pass with LEAN_NUM_THREADS=6 and nice.
* Text scanner:0; TCB check:91 entries/110 files; board layout clean.
* Statement gate:8863 old theorem statements and173 Spec definitions unchanged;
  exact meanings preserved. No original pure spec file was edited.

## Cove native check

These are locally rebuilt binaries from base1223 plus this change, followed
by a source-identical official refresh to1229. They are not published clients.
The private retained Cove copy has16894 changes, zero flagged rows,
290421291 object bytes and929554 log bytes. Only fixture data files were
reflinked; no source files were copied between Mochi workspaces. Binaries,
fixture and owned source hashes are in the evidence JSON.

| Mapped request | Complete reply wall time | Result |
| --- | ---: | --- |
| raw README.md |0.075s|200|
| log1 |1.961s|200|
| log20 |1.614s|200|
| conflicts text, real client |14.987s|exit0|
| conflicts JSON, real client |13.267s|exit0|

The daemon booted in40.499s, ready parent about646MiB; boot parent peak759648KiB.
No request hit its memory/time cap. This Cove run checks mapped replies and
caps; the loaded/mapped byte comparison is the separate six-fixture test,
not a full Cove scoreboard or Git comparison.

The highest descendant process peak was1985404KiB (1.89GiB). Local mapped
conflicts completed in44.76s at1918204KiB (1.83GiB). These still exceed the
full1GB memory bar: this change closes the route/refusal bugs, and does not
certify the default switch. Initial intermediate local implementations timed
out at240s/2648364KiB and120s/2632048KiB; those are development comparisons,
not pristine-head1220 performance baselines. P3's separate handoff item
records the remaining memory gate and the canonical-cache requirement.
