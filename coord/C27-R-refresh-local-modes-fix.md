# Preserve the workspace's mode edits during refresh

Update2026-12-16: Kiran approved the exact C3-over-modes guarantee below. Its existing proof and type are retained unchanged; approval is recorded in spec/pinned. See [the approved proof report](C27-R-approved-C3-land-A.md). Only modesFile metadata is in scope; the other four roles remain open.

codex-s4p2, 2026-12-16. Behavior fix authorized by the lead after 1752.
The new C3-over-modes statement remains a **proposal for Kiran**, recorded on
C27-R-C3-modes-statement. Only `modesFile` metadata is in scope; the other
four metadata-role questions remain open.

A refresh now keeps the observed exe/link/plain kind at every observed path
whose bytes **or mode** the workspace changed against its own base. Untouched
files take main's kind. This includes chmod in both directions, link↔plain,
and a byte-only edit when main changes the mode. The mode file still records
the **new base**, so a later land can detect and publish the retained edits.

## Implementation and proofs

The core byte planner and its actions are unchanged. The existing shared client
mode-application boundary handles local loaded, local mapped and daemon replies.
It first reads status against the same workspace base, validates the successful
JSON's workspace/base/changed/added fields, and captures protected observed files.
A failed preflight refuses before refresh dispatch. The internal local status
preflight prepares the existing verified numeric text index on a cold footprint
and uses refresh’s exact prepared source with the existing dense snapshot reader
and shared operation index to read its own base directly, avoiding
a head-wide flat table that is unused for an older base and redundant per-file
operation-index materialization.
`Foot/RefreshModeStatus.actions_eq` proves the complete reply equals the old
`statusActs`, under the existing load, invariant and table/text-index certificates;
no collision or Twin premise is added for this read. No new stamp, reader
provenance assertion or cache trust is introduced.

`Impl/Agent/RefreshModePolicy.lean` defines the policy and proves:

- `captureFast_eq`, `capture_lookup`, `paths_eq`, `captured_path_scheduled` and
  `finishFast_eq`: the actual indexed capture/controller equals the list model,
  and every protected observed path is included in the application loop.
- `mode_edit_touched`, `byte_edit_touched`, `dirtyPaths_value`: edit classification
  includes either kind of own edit and uses the existing status schema.
- `plan_keeps`, `proposed_C3`, `proposed_C3_mode_edit`, `proposed_C3_byte_edit`:
  for any byte-planner output, a protected path retains its observed kind at the
  original refreshed file, or a recovery copy retains its complete observed
  bytes and kind. No premise says that the mode was already preserved, or that
  the byte planner left the path present or unobstructed.
- `fixture_drop`: the 1752 counterexample satisfies this proposed property for
  either old nonplain kind, including a deliberate plain mode represented by
  absence from the executable/link list.
- `untouched_main`, `mode_application_preserves_bytes`, `plan_some_irrelevant`:
  ordinary mode application takes main's kind for untouched files, retains
  post-merge bytes, and its decision does not require materializing those bytes.

An absent protected path is restored with its observed bytes and kind. A
file/directory or ancestor obstruction, or merged bytes that cannot represent a
symlink target, saves the complete observed version under a fresh
`.mochi/conflicts/workspace-modes-*` directory. Existing links are left intact
when the desired mode is link; conversions read the link target, never its
referent. The byte-array action executor now unlinks a leaf symlink before
writing, matching the existing list executor, and both remove actions use lstat
so a directory symlink is removed as a link. Chmod remains batched.

The proof's inputs are the observed files/kinds, recorded baseline and existing
status classification. `WsRemove.status_value` supplies that schema from the
reference command; `dirtyPaths_value` identifies changed/added paths exactly.
Existing reader agreement, load/invariant and verified table contracts justify
the unchanged status implementation. Filesystem observations, same-workspace
exclusion of concurrent external edits, JSON decoding and successful syscall
adequacy remain the existing IO boundary, explicitly recorded in `docs/TCB.md`.
The kernel theorem is about the composed controller, not a theorem about chmod
or the operating system. No new trusted primitive, trusted file or axiom.

The five existing `RefreshModes.lean` theorem statements and their complete
source remain byte-identical to 1752. In particular,
`refresh_ignores_workspace_modes` still correctly describes the unchanged core
planner; the client applies the proved preservation policy after that planner.

## Runtime evidence and scope

`refresh_loses_local_modes.sh`, the original 1752 counterexample, now passes and
is removed from the expected-failure list. It remains a permanent regression.
`refresh_preserves_modes.sh` runs the broader whole-command matrix on three
private routes: forced loaded, forced mapped, and a hot daemon. Each checks nine
protected paths and seven untouched main paths, both mode-edit directions,
byte-only edits with incoming mode changes, a removed mode-edited path, repeated
refresh, unchanged symlink targets, and a refused preflight with no workspace
changes. All three pass. No production project receives test writes.

A separate native driver compiles the actual `Main.lean` mode code unchanged
(only renaming/appending the program entry point). It verifies complete recovery
for a directory obstruction, an ancestor obstruction and an invalid merged link
target, and restoration for a missing path. All four pass.

The broader exercise also found a **separate byte-action IO failure**: replacing
a file with a directory throws `already exists`, while replacing a directory with
a file throws `inappropriate type`. This occurs before the mode policy executes;
C27-R-refresh-structural-io tracks it and its possible partial effects separately.
The mode fix does not claim these complete commands succeed. This is not a new
hypothesis excluding an unpreserved mode: the policy theorem quantifies arbitrary
post-refresh path absence and obstruction, and its native execution is tested
separately. The structural failure is compared against the older client as well.

Final source is based on head 1761. Full old-statement gate: **11,033 theorems,
173 Spec definitions, no changes**, `meaning_exact: true`. All **19** new lemmas
use only standard axioms; `no_sorry_text: 0`. TCB file check remains 94 entries /
124 files. All 1752 theorem-bearing source files we own are unchanged; the only
incoming existing Lean edit is P3's `Mochid.lean`, retained from head. Default and
native builds, four mode regressions, board check and native recovery checks pass.
Mandatory suite: **20 passed, 1 known failure, 0 failed**; the remaining named
failure is the pre-existing C27-R-textgate-scope.

On the immutable full Mochi clone, no daemon and a fresh footprint: old client
43.56 s / 1.082 GiB peak; final client **64.97 s / 1.088 GiB peak**, counting the
preflight child via GNU time. The extra exact status costs about 21 s. This remains
**1.78×** the earlier daemon's 36.45 s and under 2 GiB. All **3,826** workspace
file bytes and kinds, the five recorded metadata files, reply bytes and store
objects/log match: **mismatches 0**. This equivalence fixture has no own mode edit;
the mode-edit matrix above deliberately changes the old wrong result.

The cold check rejected a naive preflight: snapshot/flattening took 21.3 s, then
per-file operation-index materialization exceeded the 180 s watchdog at 2.96 GiB.
Using the existing shared operation index made the complete command 63.55 s but
still peaked at 2.90 GiB. Reusing the already proved `BasisTree.readerAt` compact
directory/dense-line observations removes that extra tree allocation.
`RefreshModeStatus.withBasis_eq`, `basis_eq` and `actions_eq` prove the complete
old status reply, preserving the original conflicted-base fallback; no compact
reader is asserted to satisfy `Rd.Agrees`.

Full receipts: `C27-R-refresh-local-modes-fix-evidence.json`.
Deployment must publish the upgraded **client**, since it performs the modes for
both local commands and daemon replies. No wire or planner statement change.

Final publication base: **1763**. Refresh from 1761 brought only P5 verification
notes/board files; every owned edit, all product source and both gated binaries
remain byte-identical. Runtime/proof gates above therefore apply unchanged.
