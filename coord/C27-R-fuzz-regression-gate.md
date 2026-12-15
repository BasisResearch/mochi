# mochi-fleet standard gate: fuzzer regressions

Before every landing (including a resolving change), from the workspace root:

```sh
sh tools/fuzz/regress/run_all.sh
```

This is part of the mandatory gate checklist in
[mochi-fleet](../tools/skills/mochi-fleet/SKILL.md#land). It builds current
`mochi` and `mochid` with six Lean threads, then discovers and runs every
`tools/fuzz/regress/*.sh` except itself, in order, on private scratch stores.
Each script receives the two explicit freshly built binary paths. The
scripts run serially, without an inherited remote/token/automatic upgrade.
A failed build cannot fall through to old binaries. A missing script, stale
bug link, duplicate manifest entry or empty suite is an error.

`tools/fuzz/regress/known-failing.tsv` is explicit and reviewed. An expected
failure must exit1 and print `REPRODUCED:`. It reports **still failing as
expected** with the bug item. Setup failures, unlisted failures and listed
scripts that now pass all fail the gate. All scripts still run after a case
fails, so the summary reports every failure. When fixing a bug, remove its
manifest entry in the same landing; retain the script as a passing gate.
Never generate or expand the manifest automatically to hide a failure.

## Current head evidence and manifest decisions

The initial head1338 run correctly exited1 on two changes since the brief:

| Script | Observed | Manifest action |
| --- | --- | --- |
| `refresh_drops_edit_on_removed_path.sh` | passes; `B-KEEP-ME` survives | removed stale entry; now a permanent passing gate |
| `refresh_open_writes.sh` | still reproduces | known: `C27-R-refresh-refusal-writes` |
| `refresh_refusal_lands.sh` | still reproduces | known: `C27-R-refresh-refusal-writes` |
| `wsrm_discards_unlanded.sh` | newly landed regression reproduces its already-filed bug | explicitly added: `C27-R-wsrm-unlanded` |

The fourth entry is a documented decision for a confirmed, already-filed bug,
not an automatic acceptance of unknown failures. The source-head fix passing
is not evidence of production deployment: keep the lead's backup-before-refresh
safeguard until the lead confirms it is lifted.

After those manifest updates: **1 passed, 4 still failing as expected, 0 failed**.
`python3 tools/fuzz/regress_runner_test.py`:8 tests /13 fixture scenarios pass,
including XPASS, unknown failure, setup failure, failed build with stale
binaries, all-case enumeration and malformed/stale/duplicate manifests.
No Lean or production runtime source is changed by this gate addition.

## Final head1354, after priority merge fix1350/closure1352

Official refresh1354 retained all6 owned paths byte-for-byte and brought in
the completed merge fix plus the new textgate_local_vs_remote regression.
The first new run correctly failed it as UNLISTED, with both explicit
REPRODUCED diagnostics for the existing C27-R-textgate-scope item. Default
decision: list this confirmed, already-filed bug explicitly alongside wsrm;
new unlisted failures still fail. This extends the original brief to two
newly landed, already-known bugs; it does not auto-baseline failures.
