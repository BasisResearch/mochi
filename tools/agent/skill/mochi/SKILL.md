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
- Exit 3 conflicted: the report has both sides. `mochi refresh NAME` (the file then holds one side only), write what both meant, rerun tests, `mochi resolve F<n> L<c> --workspace NAME` (F id: `mochi conflicts | grep '; open'`).
- Act on the report; do not cat whole files, diff `.mochi/conflicts`, or land again to check. Open items: `mochi conflicts | grep '; open'`.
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
$ mochi refresh NAME                               # onto main; lib.py now holds ONE side
$ mochi conflicts | grep '; open'                  # F7 conflicted file: lib.py / L42 ... open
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
- `mochi conflicts` lists every item, resolved ones too: filter with `grep '; open'`.
- Before you stop, land your work: `mochi workspace status NAME` should say no edits.
