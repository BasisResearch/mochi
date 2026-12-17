# C3 over modes: the intended preservation claim is false

Update2026-12-16: the1764 behavior fix superseded the original counterexample, and Kiran has now approved its exact C3 mode-preservation guarantee. See [the approved proof report](C27-R-approved-C3-land-A.md). The historical finding below is retained; the other four metadata roles are still open.

Historical counterexample and current-behavior proofs landed in 1752. The lead
subsequently authorized the behavior repair separately; see
[C27-R-refresh-local-modes-fix.md](C27-R-refresh-local-modes-fix.md). The new C3
statement is still proposed for Kiran, and only modesFile is in the repair scope;
the other four metadata-role questions remain open.

codex-s4p2, 2026-12-16. Source baseline 1749, private stores only.

The lead's claim is: a successful refresh keeps the workspace's mode edits as well
as its bytes, at the original path or in a recovery copy. This is **false** in the
current whole client. No premise excluding local mode edits is added, and no
existing theorem statement, spec definition or planner is changed here.

## The statement and its counterexample

A necessary special case of that claim is the following. Let `B` be the old base,
`H` the head refreshed to, `W` the workspace before the command and `W'` the disk
after the complete command, including the shell's mode application. A file includes
both its bytes and its kind (`file`, `exe` or `link`). Then:

```
refresh W exits 0
W[p] = (bytes, localKind)
B[p] = H[p] = (bytes, baseKind)
localKind != baseKind
---------------------------------------------------------------
W'[p] = (bytes, localKind), or a recovery copy holds that same pair
```

This is already false when head changes only a different file. The unchanged-base
premise above isolates the bug: there is no incoming edit to this path to merge,
no rename, no conflicted tree and no conflicted file. It does not exclude the bug.
The full C3 claim implies this special case, so this refutes that claim too.

Replay, entirely on a tiny private repository:

1. Land an executable `run.sh` and `alias -> target.txt`.
2. Create workspaces `victim` and `writer` at that head.
3. In `victim`, run `chmod -x run.sh`; replace `alias` with a regular file holding
   exactly `target.txt`, the same bytes the store uses for the symlink.
4. In `writer`, change only `other.txt`, and land it cleanly.
5. Refresh `victim`.

Refresh exits 0, says `keeping its edits`, and names only `other.txt` under
`also changed`. `run.sh` is executable again and `alias` is a symlink again.
All tested bytes remain equal; both uncommitted mode edits disappear. There are
no mode recovery copies. `tools/fuzz/regress/refresh_loses_local_modes.sh` is the
permanent failing fixture, registered by bare name against
C27-R-refresh-local-mode-loss. Setup failures exit 2 and cannot count as reproduction.

The evidence JSON records local and loopback-daemon whole-command replays,
including the replies, before/after kinds, byte hashes and all five metadata files.

## Cause and the part that can be proved

`agentInput` and `agentInputB` collect `walkModes` only for land and resolve.
`refreshOn` snapshots workspace **bytes**, and each successful branch writes
`refreshMark`: the new base marker and the **new base's** mode list. The shell
then runs `applyModes` on exit 0. That reapplies every `exe` and `link` entry without
comparing the workspace's current kind to its old baseline. Its drop half compares
two baseline mode lists, which also cannot reveal the workspace's own changes.

`Impl/Agent/RefreshModes.lean` proves the handed-off helper statements:

- `refreshMark_actions`: exactly the base-marker write and base-modes write.
- `refresh_writes_modes`: the modes write is actually present.
- `refreshMark_names_exe` and `refreshMark_names_link`: each live, non-metadata
  file of the new base whose merged mode is executable/link is named in that write.
- `refresh_ignores_workspace_modes`: at **the whole reference command** `runAOn
  (.refresh ws j)`, replacing `Input.modes` with any other value leaves every action
  equal. This is hypothesis-free and proved by reflexivity.

The first four reuse `CheckoutModes` and its safe-write facts. Their assumptions
are exactly live membership, exclusion of `.mochi`, and the specified merged base
mode. They are bookkeeping facts, **not a proof of C3 preservation**. The old
`refresh_modes_is_checkout_modes` seam remains unchanged. The fifth theorem
explains why supplying modes to today's reference alone would not fix the bug.
The current-behavior theorem describes the reference actions, not the shell's
whole effect. A fix could consume modes in the planner, or retain those actions
and use a proved mode-preserving shell-side policy. It does not require the bug
to remain. The shell's chmod/symlink operations remain in the existing TCB; a kernel theorem
about the bookkeeping cannot certify those IO effects.

## Proposed decision for Kiran: no implementation or statement change yet

Keep C3's intended workspace-edit guarantee. Do not rename the base-mode helpers
to imply they prove it, and do not add `workspace mode = base mode` as a premise.
A fix should compare old baseline, observed workspace kind and new baseline.
Keep a local mode edit when main has not changed that mode; apply incoming modes
when there is no local mode edit. If both changed incompatibly, refuse without
mutating the workspace, or preserve a mode-aware recovery copy under an approved
rule. This policy and any formal statement/model extension require Kiran's approval.
Until then this change lands only proofs of current behavior, a counterexample
and the decision record.

For the five metadata files, propose the following rule, matching the existing
roles and measured refresh behavior:

| Metadata | Moves on refresh? | Proposed meaning |
| --- | --- | --- |
| `.mochi/base` | yes | New landed base. |
| `.mochi/modes` | yes | New base's mode baseline, not a report of the dirty workspace. |
| `.mochi/reads` | no | Reads accumulated since the workspace's last own landing; refresh must not erase them. |
| `.mochi/start` | no | Capture barrier established at creation or the last own landing. |
| `.mochi/created` | no | This workspace's creation barrier/identity. |

The current checkout writes all five. A normal land clears reads and may advance
start (`landReplyOf`); refresh is not such a landing. The replay uses a nonempty
read set for unchanged `run.sh`, and records it being retained. These are proposed
semantics, not an approved statement silently added to C3. In particular, keeping
`.mochi/modes` as the base baseline does not authorize overwriting dirty disk modes.

## Validation

Full statement gate against 1747: 11,033 existing theorems checked;
`statements_changed`, `spec_defs_changed`, `meaning_changed` and `approved_changed`
are empty, `meaning_exact: true`. All five new lemmas depend only on
`propext`, `Classical.choice`, `Quot.sound`. `no_sorry_text: 0`;
TCB unchanged at 94 entries / 124 files. Default build and the three existing
mode refresh regressions pass. Mandatory pre-landing suite: **18 passed,
2 still failing as expected, 0 failed**. The named failures are this C3
counterexample and the pre-existing C27-R-textgate-scope; the false preservation
claim is not hidden behind a green test. Board check: 404 items.

The workspace was refreshed to head 1751, with only board changes incoming;
all C3 edits survived byte-identically and existing product sources stayed
unchanged except the one pure-proof import. The private local and hot-daemon
replays were made from the identical mode implementation at 1749.
