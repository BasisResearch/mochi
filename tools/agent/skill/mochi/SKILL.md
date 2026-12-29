---
name: mochi
description: Version control in a Mochi workspace (a directory ws/NAME holding .mochi/base; there is no git). Use for anything you would do with git there (status, diff, commit, push, log, merge), to build a Lean package from the shared cache, and when `mochi land` reports stale or conflicted.
---

# Working in a Mochi workspace

Mochi replaces git here. Do not run git: `mochi workspace status NAME` lists changed paths,
`mochi diff NAME` shows their hunks against the workspace's base (or `mochi diff` inside it),
`mochi land` is commit and push, `mochi log` and `mochi show` are log and show.

<!-- session: the hooks inject this block (NAME filled in) at the start of a session in a workspace -->
Mochi workspace `NAME` (no git: `mochi land` is commit+push, `mochi workspace status NAME` is status/diff).
- Done and tested: `mochi land --intent "<what this change does>" NAME`. Exit 0 = clean, finished.
- Exit 3 stale (a file you read changed on main): the report has the hunks. `mochi refresh NAME`, rerun tests, `mochi resolve L<c> --workspace NAME`.
- Exit 3 conflicted. First `mochi conflict claim L<c> --workspace NAME --json`. If held elsewhere, wait or work independently. If claimed, `mochi refresh NAME`, integrate all sides, rerun tests and resolve the returned IDs. Older clients lack claims.
- Act on the report; do not cat whole files, diff `.mochi/conflicts`, or land again to check. Open items: `mochi conflicts`.
<!-- /session -->

## The loop

```sh
mochi workspace new NAME --base head --remote https://STORE   # once; the workspace remembers the remote
cd ws/NAME                                   # edit, build, test here; mochi works from here too
mochi build-cache get                        # Lean package only, in its directory, before the first `lake build`
mochi land --agent ME --intent "Parse dates in ISO form" NAME
mochi workspace rm NAME                      # when the task is over and land was clean
```

## What land (and resolve) exit codes mean

For this repository's `spec/`, an integrating refresh is a publication: on
several heads it lands the merge before returning. The client and daemon now
require a joined-tree check receipt for pinned multi-head stores. Raw refresh,
head checkout, claim/release and low-level merge-heads refuse without it,
including old clients. Check the joined tree first with
`python3 tools/checked_refresh.py OLD_SPEC NAME --remote URL --out REPORT.json`,
where OLD_SPEC is an independently checked numbered baseline (1781 for the
RefreshFlat incident). Use `--baseline-change N` if that spec directory is not
inside its numbered workspace. The driver uses a read-only `--view`, builds
and checks against both OLD_SPEC and every current parent, including new
theorems on those parents. Type, Spec, approved and meaning deltas must all be
empty and exact. It sends a version-2 receipt, checked again against the exact
heads at commit; setting `MOCHI_CHECKED_HEAD` alone is insufficient. Replace
`--remote URL` with `--local` for a local store. `tools/checked_merge.py` also
supports `--command new|claim|release|merge-heads` (`--obligation ID` for notes).
Direct `merge N`, publishing `snapshot` and legacy head-based workspaces
refuse in pinned stores; use numbered agent workspaces. A failed build/check,
an older server without support, or main moving during the check refuses
without publishing the merge.
Do not replace OLD_SPEC with a failed candidate or a self-comparison. A passing
post-merge audit is evidence, not a substitute for this pre-publication gate.
After a successful refresh, rerun the implementation gates before resolve.

| exit | report says | do |
|---|---|---|
| 0 | `flags: clean` | Done. |
| 3 | `flags: stale` | `mochi refresh NAME`, rerun tests, `mochi resolve L<c> --workspace NAME`. |
| 3 | `flags: conflicted` | `mochi refresh NAME`, fix the file (below), rerun tests, `mochi resolve F<n> L<c> --workspace NAME`. |
| 5 | resolve refused; no change landed | The proposed resolution leaves an item or flag open, or its workspace has not seen every landed version. Refresh, inspect the sides, write the intended result, rerun tests, then resolve the appropriate file and landing IDs. |
| 1 | `error: ...` | Nothing changed. "base has a conflict": resolve its `F<n>` first. A network error: run the same command again (it is idempotent). |

`refresh` exit 3: your edits conflict with main, so land them as they are and resolve the
conflict. Exit 4: main has someone else's open conflict, so land as is.

## A stale landing, by example

```
$ mochi land --intent "Count words" NAME          # exit 3
change 41 landed
flags: stale
stale: change 40 (by bob) wrote util.py, which this change read without seeing it
--- util.py: changed on main since you read it (your file -> main)
@@ -3 +3 @@
-def split(s):
+def split(s, sep=None):
$ mochi refresh NAME && pytest -q && mochi resolve L41 --workspace NAME   # exit 0
```

## Coordinating a conflict

Use the landing ID as the seed. A claim covers related files and landings.
Even after you resolve successfully, check the original landing with
`mochi conflict status L42 --workspace NAME --json` for missing or uncertain work. Stay in
the claiming workspace. Use `mochi conflict status L42 --workspace NAME --json`
after interruptions. Renew the entire live claim with `mochi conflict renew L42 --workspace NAME`.
Include every independent group held by that token. Release it before handing off. If IDs change, recheck ownership, refresh and retest.
Keep the checked-refresh requirements above.

On contention (exit 6), do independent work or use
`mochi conflict wait L42 --workspace NAME --timeout 30 --json`. Timeout leaves
ownership unchanged. Claim again if free or expired. If already resolved, stop
duplicate work. Keep local edits and check the resolving change, reconciliation
and remaining IDs. Verify preserved work on main. Recover missing work and inspect
uncertain results before reporting completion. `mochi conflict inspect L42 --workspace NAME --json`
shows whether that resolution or a later landing changed your edit. An unknown ID is never success.
With an older client or server lacking coordination, arrange one resolver explicitly.

## A conflict, by example

```
$ mochi land --intent "Add IsRegex" NAME          # exit 3
change 42 landed
flags: conflicted
conflicted: lib.py
--- lib.py: conflict, your side -> change 40 (by bob)'s side
@@ -1,2 +1,2 @@
-from ._other import IsRegex
+from ._other import IsPhone
$ mochi conflict claim L42 --workspace NAME --json # continue only if claimed
$ mochi refresh NAME                               # onto main; lib.py now holds ONE side
$ mochi conflicts                  # F7 conflicted file: lib.py / L42 ... open
```

Now write `lib.py` so it does what both changes meant (here: import both names). The
report's hunks and `.mochi/conflicts/lib.py.<change>` (each side whole) are the sides; keep
every line of each side that the other did not replace, and do not paste the two texts
together. Rerun the tests, then `mochi resolve F7 L42 --workspace NAME` (exit 0).
Refresh saves the numbered sides, plus `PATH.workspace-N`
with your exact file before the command. Refresh before resolving so the resolution
sees both changes; the recovery copies stay available after refresh. A failed
resolve (exit 5) leaves the store and workspace unchanged.
If an invalid tree prevents the combined resolution, resolve its file IDs first,
refresh onto that repair, then resolve the remaining landing IDs.

## Rules

- The report already carries the changed lines and both sides. Act on it. Do not re-read whole
  files or `.mochi/`, and do not land again to see the flags.
- Never edit `.mochi/`. Never retry a conflicted landing by hand: resolve it.
- `mochi conflicts` lists open items and exits 0 on success. Use `--all` for history.
- An open stale review alone does not block main. For automation use `--json` and test item `open` and `kind`. A file conflict has kind `file`. Never poll the exit code or grep intents.
- Before you stop, land your work: `mochi workspace status NAME` should say no edits.
