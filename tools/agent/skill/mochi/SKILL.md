---
name: mochi
description: Land, refresh and resolve work in a Mochi workspace (a directory ws/NAME with .mochi/base). Use when landing changes with mochi, or when a landing reports stale or conflicted.
---

# Working in a Mochi workspace

Your directory is `ws/NAME` of a Mochi store; run `mochi` from the store root (the directory holding `ws/`). Landing never blocks.

1. **Land:** `mochi land --intent "<what>" NAME`. Exit 0 means clean and you are done.
2. **Exit 3, stale only** (a file you read changed on main): the report shows the changed hunks. Do not re-read whole files.
   `mochi refresh NAME` puts main into your workspace and keeps your edits. Rerun your tests, then run `mochi resolve L<change> --workspace NAME`.
3. **Exit 3, conflicted:** the report shows, for each conflicted file, the hunks from your side to each other side. Edit the file in your workspace so it keeps both sides, rerun the tests, and run `mochi resolve F<n> L<change> --workspace NAME` (the `F` ids come from `mochi conflicts`).
4. `mochi resolve` exit 5 means something is still open; `mochi conflicts` says what.

`--json` gives one JSON object per command: `changed` and `sides` carry the hunks.
