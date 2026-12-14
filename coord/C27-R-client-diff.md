# Workspace diff

`mochi diff WS` prints the workspace's edits against its numbered base.
Inside `ws/NAME`, `mochi diff` infers both the workspace and its recorded
remote. `--remote URL` and `--json` are supported. A clean text diff prints
nothing. Added and deleted empty files remain visible; binary or invalid
UTF-8 changes print a binary notice.

The paths come from the existing workspace-status comparison. Text uses
the exact `Report.hunks` renderer used by conflict reports, including its
context and explicit truncation notice. The comparison uses the workspace
base number, rather than the current main tree. For a conflicted base it
uses the same selected checkout side as workspace status.

Unchanged file bodies stay as byte arrays. `entriesA_eq` proves that the
array comparison, first-wins dictionaries and selected bytes equal the
existing `wsDiff` and list lookups, for arbitrary inputs. The finite check
also compares 5,329 pairs, including repeated paths and empty/binary bytes.
`text_hunks`, `segments_before` and `segments_after` connect the display to
the original renderer and its exact input/output lines.

The remote reads `GET /api/cli/diff-basis/N` through the existing read lane,
deadline and memory supervision. Loaded and mapped modes use the existing
proved `RefreshRd.viewFilesAnyB`; strict status dictionaries and their caches
keep their existing semantics. Loaded and mapped basis reads cap aggregate
file bytes at 128 MiB.
A client can use the older strict `basis/N` endpoint for clean bases if the
new endpoint is unavailable. No client cache or working file is treated as
the canonical baseline, and the returned base number must match the request.

Connection-at-a-time mode uses the same store process machine with a binary
reply encoder. `basisPlan_readonly` proves no batch or server writes;
`basisPlan_contents` identifies its actual response payload with the existing
checkout-side baseline. The latter uses the existing successful-load and
state-invariant premises. The loaded and mapped reader equalities use the
existing read-agreement/state-invariant contracts. All six new theorems use
only `propext`, `Classical.choice` and `Quot.sound`.

No existing pure Mochi source file, spec definition, wire constructor or
theorem statement changes. Client/server shell dispatch selects the new
operation and supplies its existing readers. The shell changes are described
in `docs/TCB.md`.

`tools/remote/workspace_diff_test.sh` fails on the pre-change binary's usage
dump. It exercises local, loaded, mapped and connection-at-a-time modes:

- changed, added and removed files, including empty files and a space in a path;
- NUL and invalid UTF-8, internal-metadata exclusion, and JSON classifications;
- a workspace at base 1 while main is already 2, with different content;
- inferred workspace/remote, concise missing-workspace usage and clean output;
- both unchanged and edited conflicted baselines;
- byte-identical store and complete workspace files before/after each read.

The compatibility checks include all 140 socket resolve checks, the 18
read-after-land freshness checks, the 20 read-hint cases, all eight automatic
landing-notice fixtures and the upgrade/installer failure suite. Final build,
hygiene results and the landing base are recorded on
`coord/tasks/C27-R-client-diff.json`.

Validation was repeated after integrating the concurrent checkpoint-clone
client update through an official refresh to 1211. Both upgrade suites and
all diff, hint, notice, resolve, freshness, build and hygiene checks passed
on that combined client; the read acknowledgment names L1210. Structured
logs and binary hashes are in `C27-R-client-diff-evidence.json`.
