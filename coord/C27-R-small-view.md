# Cache candidate: standalone marking cost did not describe the daemon

The first five whole-land pairs against 1097 had median HTTP 13.93 → 11.25 s,
all five pairs winning with full bytes identical. Those compiler-uncontrolled
observations are superseded by the [uniform-compiler table](C27-R-small-five.md).

A subsequent standalone profile ranked build-read discovery at 2120/2264 ms.
A native GDB probe of that standalone program found 1783 ms CPU in
`lean_mark_mt`. The function-valued cache's view getter captured the full
`FState`; forcing the delayed result promoted that reachable state. A
projected getter and inode-only cache reduced this cold standalone phase.
The initial candidate merely moved the promotion to field preparation;
a second candidate removed the field cache's reader-valued delayed result too.

Both candidates were kernel-checked. The final candidate had twelve
unconditional equality proofs, only standard axioms, 252,894 native comparisons
with zero mismatches, 23 passing integration gates and an exact 1134 audit:
8603 existing theorem statements and 173 Spec definitions unchanged, exactly 12
new equalities and no changed meanings. It did not require sound memo contents.
The exact source was carried through **Mochi `workspace new --from`** into
`small-cache-probe` at 1134; it has not been landed or installed in production.

The same-source 1134 five-pair experiment was recorded before native compiler
provenance was controlled. These are historical binary clocks; they do not
isolate the source refinement's latency:

| Pair | Order | Control HTTP s | Candidate HTTP s | Control plan s | Candidate plan s |
|---|---|---:|---:|---:|---:|
|1|control/candidate|13.043|14.507|11.019|12.480|
|2|candidate/control|12.296|11.536|10.576|10.115|
|3|control/candidate|11.632|11.448|10.245|9.949|
|4|candidate/control|11.783|10.505|10.262|9.217|
|5|control/candidate|15.830|11.293|14.095|9.958|

Median HTTP 12.296 → 11.448 s; median planning 10.576 → 9.958 s. Four pairs win;
median paired ratios are 0.938 HTTP and 0.956 planning. Every full reply,
objects file, log and saved flags matches exactly; all ten lands are fresh,
clean copy-local 1107 with generation 0, concurrency 1 and zero replans. All
results are retained, including the slower first candidate and slow fifth
control. The earlier four-sample prototype and interrupted setup remain in
[the evidence](C27-R-small-view-evidence.json) too.

**The actual daemon trace invalidates the standalone ranking.** At its
build-read entry the state's reference counter is −7, and its environment,
snapshots, head and texts are all −1: already thread-shared. Actual old
build reads take 554 ms CPU and field preparation 60 ms, without the standalone
program's two-second state promotion. Fresh processes alone do not reproduce
the daemon's publication and sharing state. The small, variable whole-RPC
candidate result does not justify calling this its largest fixed-cost cut.

The candidate production edits were reversed in their original workspace,
with all Mochi production files verified byte-identical to the official 1134
baseline afterward. No source was copied between workspaces. Its formal and
measurement evidence remains available, but this refinement is **not installed**.

The real forked callback ranks snapshot construction/validation at 1.43 CPU s.
A second native trace splits that into snapshot 1.59 CPU s, including 546 ms in
its line fold, plus finishing and merge work. These inclusive probes are not
added together; GDB stops make traced wall unsuitable as a latency control.
The next refinement targets that actual snapshot phase. Full raw scopes,
reference-count observations, unchanged-state checks and candidate receipts
are retained in the structured evidence.
