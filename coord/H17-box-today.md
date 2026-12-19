# The box as it actually is, and how far it has drifted from the source

HOST, 2026-12-18, read over SSH with the key Kiran approved. **Read only: nothing on
either server has been changed.** This replaces the (?) marks in
`docs/hosting-move.md` §1, which was written from `tools/site/mochid/` because no agent
here had a login.

## The machine

| | |
|---|---|
| OS | Ubuntu 26.04.1 LTS, kernel 7.0.0-48-generic |
| CPU | AMD Ryzen 9 7950X3D, 16 cores / **32 threads** |
| RAM | 131,356,380 kB (125 GiB) |
| Disk | `/` **ext4** on `/dev/md2`, `rw,relatime,stripe=32`, 1.8 T, 384 G used, **1.3 T free (24%)** |
| Uptime | 7 days 8 h, load average 20–22 |

Against the Framework: 32 threads to 24, 125 GiB to 93 GiB, 1.3 T free to 1.5 T free, and
ext4 on md RAID1 to btrfs on LUKS (`H2-btrfs`).

## What it holds

```
/srv/mochi        220M     the canonical store      /var/www/mochi   9.5G
/srv/projects     422M     cove and kensa             build-cache     5.7G
/srv/mirrors      126M     the GitHub mirror clones   kensa           1.8G
/srv/mochi-seeds  306M                                cove            786M
/srv/mochid       493M     the installed binaries     mochi           531M
/srv/mochi-build  1.3G                                dl              372M
/srv/e2            12G     the E2 experiment          statements      244K
/srv/e1            27M     the E1 experiment          index.html      1.9M
```

**`/var/www/mochi` is 9.5 GB, which is more than the dashboard server's entire free
disk (7.8 GB).** That breaks the mirror design in `docs/hosting-move.md` §5 as written,
and the fix is one exclusion: **5.7 GB of it is `build-cache`**, which is a Lean build
accelerator served for `mochi build-cache get`, not forge content, and has no business on
a read-only mirror. Excluding it leaves about **3.5 GB** of pages (`kensa` 1.8 G, `cove`
786 M, `mochi` 531 M, `dl` 372 M, the rest noise), which fits in 7.8 GB alongside the
446 MB of stores and 95 MB of tables with roughly 3.7 GB to spare. `dl` stays: a client
that needs `mochi upgrade` to talk to the mirror at all must be able to fetch it while
the primary is down.

## Everything is running

`mochid.service`, `mochid-project@cove`, `mochid-project@kensa`, `caddy`,
`mochi-mirror@mochi.path`, `mochi-statements@mochi.path`, `mochi-build-cache@mochi.path`,
`mochi-auto-merge.timer`, `mochi-github-sync@mochi.timer`, `mochi-github-sync@cove.timer`,
`mochi-lean-versions@mochi.timer`, `fleet.slice`, `fleet-check.timer`, `mochi-dos.service`
— all active and enabled. `mochid.socket`, `mochid@.service`, `mochi-mirror.path` and
`mochi-forge.timer` are disabled, as the source says they should be after
`switch-daemon.sh`. The registry is exactly the source's three lines, and Caddy's config
matches the source byte for byte (`Caddyfile` 1,961 bytes, `mochi-projects.caddy`
generated and unedited).

**One unit is on the box and not in Mochi at all:** `mochi-site.timer` /
`mochi-site.service`, which runs `/usr/bin/python3 /usr/local/bin/mochi-build-experiment
/root/e1runs /var/www/mochi/experiment.html` — the E1 experiment page, from
`/root/e1runs`, with its script in `/usr/local/bin`. It is active and enabled, nothing in
`tools/site/mochid/` installs it, and so a migration driven by the installer would simply
lose it. It is evaluation infrastructure, so after the evaluation it either moves or is
retired deliberately, but that is a decision and not an oversight. (`H18-mochi-site`.)

## The drift, which is the finding

**The live units are not the units in the source, and the difference is the tuning that
makes production work.** `tools/site/mochid/mochid.service` says:

```
ExecStart=/srv/mochid/bin/mochid serve --port 7878 --token-file /etc/mochid/token --hot
```

What is actually running:

```
/srv/mochid/bin/mochid serve --port 7878 --token-file /etc/mochid/token --hot \
  --land-hard-ms 1800000 --footprint --land-mem-mb 14000 --plan-pool 3
```

from two drop-ins in `/etc/systemd/system/mochid.service.d/`:

* `zz-oneoff-resolve.conf`, dated 2026-12-12 and headed *"ONE-OFF (lead, approved by
  Kiran): raised caps so the board/conflict resolves can finish. **Delete this file and
  restart after.**"* It is still there, six days later, and `/root` holds six timestamped
  `.bak` copies of it.
* `zzz-mapped.conf`, 2026-12-17, Kiran-approved ("yes switch"), adding `--footprint`;
  then extended on 2026-12-18 with `--land-mem-mb 14000 --plan-pool 3` because "a land
  with a ~900-file read set was refused on the 3.2 GB child cap", and annotated
  *"temporarily 14000 x pool 3 ... back to 6000/8 after that fix deploys"*.

The projects are the same story, from `mochid-project`'s `case` plus per-instance
drop-ins:

| | live command line | `MemoryMax` |
|---|---|---|
| `mochi` | `--hot --land-hard-ms 1800000 --footprint --land-mem-mb 14000 --plan-pool 3` | 53,803,573,248 (exactly `install.sh`'s 40% of MemTotal) |
| `cove` | `--hot` | 16 GiB (the source's default) |
| `kensa` | `--hot --land-mem-mb 16000 --land-hard-ms 3600000 --read-soft-ms 120000 --read-hard-ms 1200000` | 40 GiB (drop-in, 2026-12-18, "resolve L367 exceeded 9000 MB") |

Kensa also has `Environment=MOCHID_FOOTPRINT=1` from a 2026-12-17 drop-in ("parent 2.2 GB
→ 0.4 GB"), which is the env-var spelling of the same switch — note `MOCHID_FOOTPRINT`,
not `MOCHI_FOOTPRINT`.

Why this matters for the move, in one sentence: **if the Framework is installed from the
source, it is not the server that production is.** It would run without `--footprint`
(7.1 GB resident instead of 538 MB, measured — `H15`), with the default 8 GiB per-landing
cap instead of 14 GB, and with a plan pool sized from the machine instead of pinned to 3.
Every one of those differences is one that an agent would hit as a refused landing in the
first hour.

Three things follow, and the first two are mine to do:

1. The `modules/mochid.nix` I have written for `H14-nixos-units` takes its defaults from
   the **live** box, not the source, with each flag's provenance in a comment. That diff
   is at `~/.cache/mochi-lead-briefs/HOST-nixos-mochid.diff`.
2. The cutover checklist gains a step: **compare the new primary's actual `argv` and
   `MemoryMax` against the box's, per daemon, and record both** — not "install and
   assume".
3. The drop-ins say "one-off" and "temporarily" and are neither. That is for the lead
   (`H17-box-drift`): either they are the real configuration and belong in
   `tools/site/mochid/` where the next install picks them up, or they are still temporary
   and something is waiting on a deploy. Right now a reader of the repository cannot tell
   what the server runs, and I only know because Kiran gave me a login today.

## Also worth recording

* `mochid.service` is in `system.slice`, not `mochid.slice`. `mochid.slice` (`MemoryMax=40G`,
  `CPUQuota=1600%`) binds only the old per-request `mochid@.service`, which is disabled.
  So the slice that the hardening notes describe is not currently constraining anything.
* `/etc/systemd/system/user-1002.slice.d/50-fuzz-limits.conf` pins the fuzz user to
  `AllowedCPUs=8-15,24-31`, `MemoryMax=48G`, `CPUWeight=10`. The Framework has no
  equivalent, and with 24 threads instead of 32 the arithmetic behind that pinning does
  not carry over unchanged.
* The box's change history is a pile of timestamped `.bak` files in `/root`
  (`zz-oneoff-resolve.conf.bak-1797129688` and five more, `kensa-memcap.conf.bak-20261218`,
  `50-fuzz-limits.conf.bak`, `e1-status.json.bak`). It is an honest record and it is not
  in version control.
