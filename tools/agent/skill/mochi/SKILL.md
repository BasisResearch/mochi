---
name: mochi
description: Version control in a Mochi workspace (a directory ws/NAME holding .mochi/base; there is no git). Use for anything you would do with git there (status, diff, commit, push, log, merge), to build a Lean package from the shared cache, and when `mochi land` reports stale or conflicted.
---

# Working in a Mochi workspace

Mochi replaces git here. Do not run git: `mochi workspace status NAME` lists changed paths,
`mochi diff NAME` shows their hunks against the workspace's base (or `mochi diff` inside it),
`mochi land` is commit and push, `mochi log` and `mochi show` are log and show.

<!-- session: the hooks inject this block (NAME filled in) at the start of a session in a workspace -->
Mochi workspace `NAME`. Use `mochi workspace status NAME` and `mochi diff NAME`.
- After tests pass, run `mochi land --intent "<what this change does>" NAME`. Only a confirmed landing is done.
- On refusal, keep your edits and inspect `mochi proposal show ID`. For a stale base run `mochi refresh NAME`, review the result and retest.
- If the outcome is unknown, check main and workspace status before resubmitting.
- For an existing open conflict, claim the group with `mochi conflict claim L<c> --workspace NAME --json` before editing.
<!-- /session -->

## The loop

```sh
mochi workspace new NAME --base head --remote https://STORE   # once; the workspace remembers the remote
cd ws/NAME                                   # edit, build, test here; mochi works from here too
mochi build-cache get                        # Lean package only, in its directory, before the first `lake build`
mochi land --agent ME --intent "Parse dates in ISO form" NAME
mochi workspace rm NAME                      # when the task is over and land was clean
```

## Checked submissions

Main has one checked head. A refused submission stays private. Keep the workspace.
Inspect the evidence with `mochi proposal show ID`. Read the submitted bytes with
`mochi proposal file ID PATH`. A proposal ID cannot resolve a public conflict.

If the base has moved, run `mochi refresh NAME`, reconcile the edits, and rerun the tests.
Review `mochi diff NAME` before submitting again. If the connection broke, check
`mochi log` and `mochi workspace status NAME` to find out whether the change landed.
Never resubmit just to check.

## Coordinating a conflict

Use the landing ID as the seed. A claim covers related files and landings.
Even after you resolve successfully, check the original landing with
`mochi conflict status L42 --workspace NAME --json` for missing or uncertain work. Stay in
the claiming workspace. Use `mochi conflict status L42 --workspace NAME --json`
after interruptions. Renew the entire live claim with `mochi conflict renew L42 --workspace NAME`.
Include every independent group held by that token. Release it before handing off. If IDs change, recheck ownership, refresh and retest.

On contention (exit 6), do independent work or use
`mochi conflict wait L42 --workspace NAME --timeout 30 --json`. Timeout leaves
ownership unchanged. Claim again if free or expired. If already resolved, stop
duplicate work. Keep local edits and check the resolving change, reconciliation
and remaining IDs. Verify preserved work on main. Recover missing work and inspect
uncertain results before reporting completion. `mochi conflict inspect L42 --workspace NAME --json`
shows whether that resolution or a later landing changed your edit. An unknown ID is never success.

For an open group, refresh the claiming workspace, integrate the sides and rerun
the tests. Resolve only the IDs in the claim, for example
`mochi resolve F7 L42 --workspace NAME`. If refused, keep the edits and inspect
the current group before trying again. Never infer closure from a failed poll.

## Rules

- The report already carries the changed lines and both sides. Act on it. Do not re-read whole
  files or `.mochi/`, and do not land again to see the flags.
- Never edit `.mochi/`. Never retry a conflicted landing by hand: resolve it.
- `mochi conflicts` lists open items and exits 0 on success. Use `--all` for history.
- An open stale review alone does not block main. For automation use `--json` and test item `open` and `kind`. A file conflict has kind `file`. Never poll the exit code or grep intents.
- After a successful landing, verify that `mochi workspace status NAME` shows no edits.
