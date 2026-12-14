# Size-dependent loaded landing cost

This test uses the immutable private production prefix through794 and the corrected
795 reconstruction (base793,450orderedreads,2590edits). The original RPC metadata
was not retained; facts, policy and header graph are absent. Its request SHA256 is
`4f0df68fd087f553ea8c74b0cafe60d5f092da44e8dc3f034a6bf2288874af91`.
The small control is ReplanCheck.capture's head794 README append,2lineinsertions.
Both make a fresh clean795; refusals and historical retries do not count.

Use `tools/diag/c27-land-gap/fixture.py` and `replay.py` for prefix/capture,
full loopback RPC, process memory and exact snapshot verification. Every arm
needs a fresh output directory. No production directory is written. Run arms
serially, with `--pool 1`, and compare journal `plan_ms` separately from boot
and full HTTP. Preserve complete replies, objects and logs. RSS is per process;
do not sum fork-shared pages. Report any host variation instead of substituting
historical production timings.

From spec/, build `env LEAN_NUM_THREADS=6 nice lake build mochi mochid landcost
replancheck`. LandCost's `whole-land-current-parts-stored` mode forces current
preparation, snapshot, report, hunks, reply and guard components. Add `deep`
before `-stored` for declaration parsing, written/used sets, statement ids and
spans. Setup loads, source804 fallback, workspace rendering and TabI build are
excluded from planner phase timing. The final legacy guard in that diagnostic
is unshared and must not be added to the actual RPC's journal headline.
The diagnostic loader is the proved-equal shared boot loader.

`deep` uses the selected cached statement implementation; compare a frozen
baseline built before the reader import. Full RPCs remain the total-time and
whole-result controls. The caller check requires the linked DeclSkipVerts
reader to call DeclLinesCached.reads; merely finding the new symbol in an ELF
is insufficient. The unmodified baseline must fail this check.

Build/run the native edge cases here with `env LEAN_NUM_THREADS=6 nice lake
build decl_lines_check` then `.lake/build/bin/decl_lines_check`. They cover
failed/empty file renderings, duplicate paths with first-success semantics,
duplicate line ids with first-wins semantics, missing ids and byte-scanner
boundaries. The kernel proofs cover all inputs, including malformed ones.

Full evidence and validation belong to coord/C27-R-land-size.md and its JSON.
