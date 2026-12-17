# Cove mirror hold and post-import audit

codex-s4p5, 2026-12-17. Addresses C27-D-cove-mirror-github-revert after the
lead's successful 19-commit incremental import. The audit changed no box files or the live Cove store,
and no GitHub push was invoked. The decision remains with the lead;
this change does not create or remove Cove's operator hold.

## Result

**The mirror would push nothing.** The exact export of current Mochi Cove main
146, including the mirror's existing `keepmodes` step, is GitHub's current `cove`
tree at `cf003311186ec40dd650a6c09d61073d4491cff6`. The script's tree comparison takes its
already-mirrored branch, updates the state stamp and creates no GitHub commit.
GitHub's branch was the same commit before and after this read-only audit.

| Check | Result |
|---|---|
| Main of copied Mochi store | 146, sole head; 292 log records |
| GitHub `cove` before and after | `cf003311186ec40dd650a6c09d61073d4491cff6` |
| Raw `mogi export` tree | `918701abfa9ccff5117112788bcb42df2b7e3b6d` |
| Mirror tree after `keepmodes` | `918701abfa9ccff5117112788bcb42df2b7e3b6d` |
| GitHub / cf003311 tree | `918701abfa9ccff5117112788bcb42df2b7e3b6d` |
| Paths compared by path, mode, object kind and blob ID | 1360 |
| Added / missing / changed paths | 0 / 0 / 0 |
| Plain / executable / symlink paths | 1,287 / 72 / 1 |
| Modes changed by fallback | 0 |
| Existing shrink guard | allowed (exit 0) |
| Export wall / maximum process RSS | 43.90 s / 4,842,196 KiB (4.62 GiB) |
| Copied Mochi objects and log after export | unchanged |

The temporary raw export commit is `b921d19eb2d8a554160e91080d58487ae0ae289f`, a root snapshot.
The mirror uses its tree for the comparison; it does not push that raw commit.
If a later export differs, the existing mirror constructs a commit with the
then-fetched GitHub tip as its parent and uses an ordinary fast-forward push.
For this audited state there is no push and GitHub history stays unchanged.

The copy's `log` SHA-256 is `5bb27de238c5b7aca37b06e07f8670226d0e68f476ecc29d9196e493d961937c`
and `objects` SHA-256 is `2def2d66668ff395249dc41dbb8a0e74cf4ddee900e3e7565d6b5506cf166858`.
The log hash also matches the previously tested private incremental-import
result. The lead supplied production evidence at
`/srv/cove-import/cove-incremental-import.json`; this audit obtained its own copy
from `https://mochi.kirancodes.me/cove` and did not read or change that box file.

## Method and retained evidence

Source/tool base: numbered Mochi revision **1839**, including itemsc's mode-table
export improvement. `mogi` built from that source, with no Lean changes in this
work. Production was copied with `mochi clone`, then all export operations ran
against that copy. A separate scratch clone fetched only GitHub's `cove` branch;
its push URL was explicitly set to a nonexistent local `PUSH-DISABLED` path.

The export and both existing policy functions were run directly, without
running the script's push arm:

```sh
# SOURCE, COPY and REPO are absolute paths to the checked source, copied
# Mochi store and scratch Git clone. REPO has fetched GitHub cove as FETCH_HEAD.
SYNC=$SOURCE/tools/site/mochid/mochi-github-sync
(cd "$COPY" && nice "$SOURCE/spec/.lake/build/bin/mogi" export "$REPO" --branch mochi-export --json)
PARENT=$(git -C "$REPO" rev-parse FETCH_HEAD)
TREE=$(git -C "$REPO" rev-parse 'mochi-export^{tree}')
TREE=$(KEEPMODES_ONLY=1 sh "$SYNC" "$REPO" "$TREE" "$PARENT")
# The scratch allow-shrink directory was absent.
SHRINK_ONLY=1 NAME=cove sh "$SYNC" "$REPO" "$TREE" "$PARENT"
```

All 1,360 entries from `git ls-tree -rz` were compared, including each mode,
object kind and blob ID, in addition to checking the complete tree hashes.
`git ls-remote origin refs/heads/cove` verified the unchanged upstream tip after
export. Maximum RSS was measured with Linux `resource.getrusage(RUSAGE_CHILDREN)`
for the isolated export invocation; it is a maximum process measurement, not
an aggregate of concurrent processes.

Local evidence directory: `.worker/p5-mirror-hold/` in the fleet workspace root:
`audit-result.json`, `export.json`, `export-time.json`, `github-at.txt`,
`git-fetch.log`, `cove-copy-before.sha256`, `cove-copy-after.sha256`, and the
copied store and scratch Git clone. The first timing wrapper could not find
`/usr/bin/time` on NixOS and did not run export; the successful measurement above
uses the standard-library wrapper instead.

## Persistent project hold

`/etc/mochid/mirror-hold/NAME` is operator policy. `install.sh` creates the
directory without removing markers; a held project's GitHub timer is disabled
and is never enabled by a deploy. Its daemon and forge remain enabled, and
other projects retain their normal mirror behavior. Sync logs the hold and
exits 0 before its export/stamp shortcut, then checks again after export,
after fetch/tree checks and just before push. A hold observed during the run
does not advance the mirrored-state stamp. A dangling marker symlink also
counts as a hold. `MOCHI_MIRROR_HOLD_DIR` selects an alternative directory for
both scripts.

The lead can create Cove's hold before installing the updated scripts:

```sh
install -d -m 755 /etc/mochid/mirror-hold
touch /etc/mochid/mirror-hold/cove
```

Removing the marker and enabling `mochi-github-sync@cove.timer` resumes that
project's mirror after the lead's decision. Regression coverage executes the
actual installer with private paths and the actual sync against local Git
fixtures: repeated deploy, project isolation, release, alternate directory,
dangling marker, no snapshot/export/stamp while held, a hold during export,
and a hold arriving during fetch of an unchanged tree.

## Landing gates

Fresh unmodified full HOST regression suite: **28 passed, one known expected
C27-R-textgate-scope failure, zero failures**. This includes the new
`mirror_hold.sh` entry (actual installer and sync regression tests).
Default `nice lake build` with six threads passed all 901 jobs.
The independent actual canonical 1839 to candidate kernel comparison reports
11,323 existing theorem statements and 173 Spec definitions, no additions or
statement/Spec/approval/meaning deltas, and `meaning_exact: true`.
All 1,076 Spec source files are byte-identical to canonical 1839; no Lean
function, logical assumption, axiom, native code or protocol was changed.
`no_sorry_text` found 0 and the TCB file gate passed (103 entries, 134 files).
The final board layout check passed. Full logs and actual kernel JSON are
retained alongside the audit evidence in `.worker/p5-mirror-hold/`.
