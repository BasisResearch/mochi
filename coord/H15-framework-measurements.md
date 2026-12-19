# The Framework, measured

HOST, 2026-12-18. Section 3 of the brief: the Framework side built on **copies** of the
production stores, with production untouched. The copies are `mochi clone`s from
`https://mochi.kirancodes.me`, which is public and proved byte-identical to the server
(`pullReply_spec`, `pull_eq`), so nothing was copied off the box and nobody had to.

Everything below ran on `vibux` at load 7–11 on 24 threads, with the fleet building
beside it. `mochi` and `mochid` are my own build of my workspace's base, protocol 4,
from `mochi build-cache get` plus `lake build mochi mochid` — not another agent's
binary and not a borrowed one. Daemons ran under
`systemd-run --user --scope -p MemoryMax=… -p MemorySwapMax=0` so a surprise could not
eat Kiran's laptop. Store numbers are the daemon's own log lines, which are better
instrumented than sampling `/proc` from outside.

Working copies are in `.worker/host/` and the daemons are stopped.

## 1. The stores are small. Much smaller than I assumed.

| Project | records | `objects` | `log` | on disk | clone wall | clone peak RSS |
|---|---:|---:|---:|---:|---:|---:|
| `mochi` | 3,784 | 169,561,374 B | 103,933 B | 162 MB | 25.4 s | 531 MB |
| `cove` | 292 | 61,636,281 B | 7,903 B | 59 MB | 13.8 s | 399 MB |
| `kensa` | 822 | 235,700,774 B | 22,478 B | 225 MB | 61.5 s | 860 MB |
| **all three** | | | | **446 MB** | | |

**I was wrong about `cove`'s size in `docs/hosting-move.md` and in `H6-mirror-disk`.** I
read the 16,894-change figure out of C31-G7 and took it for the live project. It is not:
the live `cove` project is 292 records, the small store described in
`C27-R-cove-reimport-modes.md`, and the 16,894-change store is a benchmark copy. So the
dashboard does not have to hold gigabytes. All three stores are 446 MB, the footprint
tables another 95 MB, and the inventory says each of Kiran's repositories is a few hundred
megabytes of history at most. `H6-mirror-disk` is a real question about growth over years,
not the near-term blocker I wrote it as.

## 2. Mapped against loaded: the number the mirror turns on

The canonical `mochi` store, same binary, same machine, same 37 GiB cap:

| Mode | boot | resident once serving | peak during boot |
|---|---:|---:|---:|
| `--no-mapped` (loaded) | 32.1 s | **7,134 MB** | 7,361 MB |
| `--footprint` (mapped), tables cold | 36.6 s | 466 MB | 3,260 MB |
| `--footprint` (mapped), stamp kept | **18.2 s** | **538 MB** | 578 MB |

Mapped, with the footprint stamp kept from the previous boot, is **13x smaller resident
and twice as fast to boot** as loaded. The kept stamp is doing real work: 36.6 s and a
3.26 GB peak the first time, 18.2 s and a 578 MB peak the second, because `reuseFootprint`
keeps the tables instead of rebuilding them.

All three, mapped:

| Project | boot | resident | peak | footprint tables on disk |
|---|---:|---:|---:|---:|
| `mochi` | 18.2 s | 538 MB | 578 MB | 47 MB |
| `kensa` | 27.4 s | 426 MB | 994 MB | 32 MB |
| `cove` | 9.2 s | 228 MB | 468 MB | 16 MB |
| **all three** | | **1.19 GB** | | **95 MB** |

**This is what decides the mirror.** The dashboard has 7 GB of RAM. A *loaded* daemon on
the `mochi` store alone is 7.13 GB resident and would not fit. Mapped, all three fit in
1.19 GB with room for the dashboard's own sites. So the read-only mirror is viable on that
machine — and `--no-mapped` on it would not be, which is worth writing into the unit rather
than finding out.

A caveat I should not hide: mapped is the default
(`mappedServe args env = !args.contains "--no-mapped" && (args.contains "--footprint" || footprintEnv != some "0")`),
but there is a second definition in `Mochid.lean` requiring `--footprint` or
`MOCHI_FOOTPRINT=1`, and the binary I built behaved as the opt-in one: my first boots
wrote no `.mochi/footprint` and cost 7.36 GB. **So on this build, mapped needs saying
explicitly.** Which definition is live on production I cannot check without a login
(`H0-ssh-access`). If production is also opt-in and its units do not pass `--footprint`,
production is running loaded.

## 3. A one-line edit needs 8.3 GB without `--hot`, and 78 MB with it

This one is not about the Framework. It is about any new server install, and the move is
one.

I appended one line to one file in a workspace at base 1892 and landed it against the
clone. Same workspace, same store, same binary, same 37 GiB cap, four runs:

| Daemon flags | result | the daemon's own accounting of the landing |
|---|---|---|
| `--footprint` | **refused: "exceeded the server's memory cap"** | parent grew 78 MB, peak 659 MB — *the parent is not what hit the cap* |
| `--footprint --plan-in-process` | **refused: "exceeded the server's memory cap"** | parent grew **8,343 MB**, peak **8,918 MB** |
| `--footprint --hot` (no flags table) | refused: directory-tree conflicts | parent grew **78 MB**, peak 651 MB |
| `--footprint --hot` + `.mochi-flags` | refused: directory-tree conflicts | parent grew **82 MB**, peak 650 MB |

Reading the four rows:

* The first two are the same failure. `--plan-in-process` moves the planning into the
  parent, where it is accounted, and shows what the child was doing: **8.3 GB to plan a
  one-line edit**, against a per-landing cap (`Limits.landMemBytes`) of 8 GiB. So the
  refusal was a genuine cap, not the crashed-or-short-wrote child that `mem` is currently
  documenting as a second cause of the same message. Both causes exist; this was the cap.
* The last two reached the planner's *conflict* check instead, and refused on content:
  changes 1885 and 1890 edited `docs/hosting-move.md` on main after my clone's base, so a
  tree conflict is exactly right. The landing path ran end to end and changed nothing.
* **It is `--hot` that does it, not the flags table.** 78 MB without the table, 82 MB
  with it. The table is worth having for boot and refresh cost, not for a landing's
  planning memory — so a new primary does **not** need the 99 s, 7.8 GB
  `mochid flags-table` run before it can accept landings. It needs `--hot`.

**The consequence for putting all of Kiran's projects on Mochi.**
`tools/site/mochid/mochid-project` reads:

```sh
case "$NAME" in
  cove|kensa) set -- --hot ;;
  *) set -- ;;
esac
```

So **every project that is not `cove` or `kensa` is served without `--hot`**, and on the
evidence above a project with any real history will refuse every landing with a message
that says the change was too big when the change was one line. The comment above that
case explains why it is conditional — `--hot` wants verified provenance (C27-G), and an
arbitrary registered store keeps the history fallback — so this is deliberate and not a
bug. But a project imported by `mogi`, which is how Cove and Kensa got their provenance
and how Kiran's projects would get theirs, is the same shape as Cove. Extending `--hot` to
mogi-imported projects is a provenance judgement and therefore the lead's or Kiran's, not
mine; `H16-hot-new-projects` asks it. What is not in doubt is that leaving the case
statement as it is makes every new project unable to land.

## 4. Smaller things worth having

* **The Framework has 24 threads, not 12.** `lscpu` says 12 cores, 2 threads per core,
  24 CPUs, and the daemon's own boot line says "24 cpus from /proc/cpuinfo". I wrote
  "32 threads to 12" in `docs/hosting-move.md` and that was wrong: it is 32 to 24, a
  quarter less, not nearly two thirds less. The trap is that **`nproc` returns 12 in an
  agent's shell while `nproc --all` returns 24**, and the agent environment also sets
  `MAKEFLAGS=-j6`, `CARGO_BUILD_JOBS=6`, `CMAKE_BUILD_PARALLEL_LEVEL=6`. Anything sized
  from `nproc` here uses half the machine. The daemon reads `/proc/cpuinfo` and gets it
  right.
* **`memory-max.sh` on this machine gives 40,195,566,796 bytes (37 GiB)**, from
  MemTotal 98,133,708 kB. At that cap the daemon sizes its planning pool to 9; at 20 GiB
  it sizes it to 4. So the cap is not just a backstop, it changes concurrency.
* **`lake build mochi mochid` after `mochi build-cache get`: 38.5 s for the cache
  (8,464 files placed, 0 blobs fetched, 663 MB `.lake`), then 194.4 s to compile and
  link the two executables, peaking at 10.6 GB.** The library itself came from the cache.
  The 10.6 GB is the C compile and link of a 127 MB binary, and it is worth knowing
  beside the statement checker's 24 GB cgroup.
* **`mochi workspace new --base 1892` against the local mapped daemon: 12.0 s wall,
  4.6 s server-side, 160 MB of growth, 4,145 files, 85 MB.** Compare the production
  server, where my own `workspace new` earlier today sat behind other agents' landings.
* **`mochid flags-table` on the `mochi` clone: 99.4 s, 7.77 GB peak**, producing a
  1,981-byte table over 1,892 landings (292 flagged).

## 5. What I have not measured, and why

**The cold full Lean build**, which is the number that decides whether the statement
checker's 30-minute deadline survives on this machine. When I started, the fleet had 31
`lean` processes running and the load average was 40 on 24 threads. A full build measured
in that is a number about the fleet, not about the Framework, and starting one would also
have made Kiran's laptop worse for everyone else on it. `~/vibux/CLAUDE.md` says to keep
the laptop light and I took that seriously. It wants a quiet machine; I would rather
report that than publish a contended figure.

What the load tells us anyway is worth saying: the box had 32 threads and the fleet. The
Framework has 24 and the same fleet, and the primary would be competing with it for them.
`fleet.slice` with `CPUWeight=1000` on the mochid units is exactly the mechanism for that,
and it is why `tools/box/install-fleet.sh` matters more here than it did there.

**Anything needing a login on either server** — confirming what the live box actually
runs against what `install.sh` says it should, and whether production passes
`--footprint`. `H0-ssh-access`.
