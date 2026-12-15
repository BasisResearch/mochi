# C27-R-log-parity — fuzz finding 2

Local `mochi log` now uses the existing remote presentation: newest landed
changes first, 20 by default, with the same author and intent formatting.
`log -n N`, `--fresh` and `--json` work locally. JSON retains the complete
forge change response, including unlanded rows and folded dependencies;
as remotely, `-n` limits human output only. Internal merge rows stay hidden.

`Main.localLog` retains the existing mapped reader for large stores and the
checkpoint/lock-free recovery protocol for loaded reads. Checkpoint-only
clones retain their existing remote fallback. Log adds no batch or checkpoint.
The reference diagnostic `showLog` definitions and all existing statements are
unchanged; this is a shell presentation change, proved against the existing
remote output rather than against that intentionally different diagnostic.

`Mochi.Foot.LocalLog` proves:

- `rows_eq`: mapped JSON rows equal `LogF.changesF` under `Rd.Agrees`.
- `bodyRd_eq`: both local readers produce identical bytes under that contract.
- `text_eq_remote`: human bytes are the existing remote CLI log body.
- `json_eq_remote`: JSON actions are the existing forge changes actions.

Only `propext`, `Classical.choice`, `Quot.sound`; no new axioms, trusted files,
FFI, state-validity premise, or changes to the remote format.

## Regression and gates

`python3 tools/log_parity_test.py` runs both clients against ONE store while
mochid holds its lock. It tests empty and populated histories, both local
readers and both daemon readers, default/0/1/100 limits, text and JSON,
long multiline intents, author addresses, an internal merge and an unlanded
submission. It compares exit codes, stdout and stderr byte for byte and
checks that log never changes the store's objects or log. **64 comparisons,
mismatches 0.** The pre-fix client fails on populated history: oldest-first
`change 1 deps ...` versus the remote's newest-first compact table.

The existing read-hint test is updated for newly supported local log limits:
20 cases PASS. `DAEMON=1 tools/remote_test.sh`: PASS.
Default build: 674 jobs. CLI/daemon/leanfacts build: 1318 jobs.
`tools/no_sorry_text.py spec`: 0; TCB files check after refresh: 94 entries / 114 files.
Statement-control results and final head verification are recorded on the
board item. Control workspace is an official Mochi checkout of base 1318.

Final refresh: head1324, no conflicts. Lead-required full backup saved;
Main and TCB edits under `also_changed` were checked against it, all retained.
All787 existing `Mochi/**/*.lean` sources remain byte-identical to official1318.
Official statement control:9468 theorems/173 Spec definitions unchanged,
exactly4 new LocalLog theorems; `meaning_exact: true`. Final default rebuild
and CLI/daemon build1307 jobs pass at1324.
Final1324 parity regression:64 comparisons,0 mismatches; remote suite PASS;
read-hint20 cases PASS (serially, since legacy fixtures share PID-based ports).
Text gate0; TCB94/114; board325.
