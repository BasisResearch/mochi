# Moving Mochi to a new Lean (C29)

Mochi's spec is pinned in `spec/lean-toolchain` (today `leanprover/lean4:v4.34.1`). The
spec has no Lake dependencies (`lake-manifest.json` lists none), so moving the pin is one
landing: the new `lean-toolchain` plus whatever source fixes the new Lean needs.

## Check a toolchain without moving the pin

```
elan toolchain install leanprover/lean4:vX.Y.Z      # once per machine (~3 GB, shared by every workspace)
tools/lean_versions_check.sh                         # the pin, and $MOCHI_LEAN_NEXT if set
tools/lean_versions_check.sh leanprover/lean4:vX.Y.Z # any toolchain
```

For each toolchain it builds a copy-on-write scratch copy of `spec/` (no disk for the
sources), with every `lean_exe`. Then it runs `impl_check` and fails on any `sorry`. It
prints the first errors and the number of deprecation warnings, and keeps the logs. It
never downloads a toolchain (unless `MOCHI_LEAN_INSTALL=1`), and it refuses to build with
less than 20 GB free (`MOCHI_MIN_FREE_GB`).

## The nightly check on the box

`mochi-lean-versions@mochi.timer` (installed by `tools/site/mochid/install-lean-versions.sh`,
which every deploy runs) checks main's head every night at about 03:17 as user `mochi`. It
builds with the pin and with each toolchain listed in `/etc/mochid/lean-versions`; on the first
install that list is the newest Lean elan has on the box (v4.37.0-rc1 today). To follow a new
release candidate, edit that file and rerun the install script, which copies the toolchain into
`/opt/mochi-lean`. Every run is logged in `/var/www/mochi/lean-versions/mochi.json`, with the
logs of the last run in `/var/lib/mochi/lean-versions/last`. When the outcome changes, the
board shows it as item C29-LV: state "decide" on a failure, "done" on the first pass after
one. It runs nightly rather than per landing (the lead's decision C29-D1): two cold builds
take about five minutes.

## The recipe (one landing)

From a fresh workspace, `mochi workspace new bump-lean --base head`:

1. `tools/lean_versions_check.sh <new>`. If it passes, go to 3.
2. Fix what breaks, keeping the code building on the old pin as well, so the fixes can
   land before the bump if they are large. Run the check for both toolchains until both
   pass. Rules as always: no theorem statement in `spec/` changes (`mochi land` flags it),
   no `sorry`, no new axioms.
3. `echo <new> > spec/lean-toolchain`. In `spec/`, run
   `lake build && lake build mochi mochid impl_check leanfacts && ./.lake/build/bin/impl_check`,
   then `tools/build_cache_test.sh` and `tools/multilean_test.sh`.
4. `mochi build-cache put` (the machine's cache). Every entry is keyed by the Lean that
   built it (`@toolchain`), so the old pin's entries stay valid for workspaces still on
   it, and the new ones serve workspaces after the bump.
   Also run `tools/leanfacts_for.sh <new>`: it builds `leanfacts` with the new Lean and
   installs it as `~/.cache/mochi/leanfacts/<githash>/leanfacts`, where the statement check
   finds it for any workspace on that Lean (a `leanfacts` built by another Lean cannot read
   its `.olean` files: "incompatible header").
5. `mochi land --agent <you> --intent "Move Mochi to Lean <new>" bump-lean --remote https://mochi.kirancodes.me`.
6. Tell the lead. The server builds with its own toolchain directory
   (`/opt/mochi-lean/<toolchain>`, `tools/site/mochid/mochi-statement-check`), so the box
   needs the new toolchain there before its next statement check. That check exits 4 on a
   toolchain change and rebaselines (expected once per bump). The deploy
   (`deploy-from-mochi.sh`) builds with elan, which fetches the toolchain itself.

Tested on 2026-12-09 for v4.34.1 → v4.35.0. The one break was `String.trim`, removed in
v4.35.0: four call sites (`Mochi/Impl/Agent/Cli.lean` ×3, `Mochi/Remote/Http.lean`) and
`LandProf.lean` now use `trimAscii`, which exists in both. With that, every target builds
on both toolchains and `impl_check` passes. v4.35.0 also deprecates `if_pos`/`if_neg`/
`if_false` (warnings only). The pin stays at v4.34.1 until the lead decides to move it.

Also checked on the box for v4.37.0-rc1 (Linux, every target and `impl_check`). Two more
breaks, both fixed in a form that builds on all three toolchains:
- `Mochi/Git/Hash/Sha1/Hash/Streaming.lean`: in the proof about `updateBufferedFrom`, a
  `let` left by `rw` now stops `split`; a `dsimp only` after the `rw` removes it.
- `Mochi/Shell/LeanFacts.lean` and `FactsCheck.lean`: `env.constants.map₁` is now an
  `ImportedConsts` with no `toList`; both walk it with `.fold`.
