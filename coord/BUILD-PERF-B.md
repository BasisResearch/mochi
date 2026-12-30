# Worker measurements on 2252

All times are seconds. The table shows cold / warm. Each cold run used
a fresh source tree, empty build directories and empty store layers. Warm
used the same tree and layers. Every warm run dispatched zero jobs.
"Before" and "after" refer to the placement change described below.

| Graph | Modules | One worker | Two before | Two after | AWS modules before / after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mochi | 959 | 276.332 / 3.751 | 926.611 / 3.820 | 324.260 / 3.368 | 10 / 3 |
| Core | 71 | 94.055 / 0.698 | 207.536 / 1.164 | 125.539 / 0.922 | 3 / 1 |
| Kensa | 677 | 380.400 / 6.796 | 649.508 / 5.249 | 339.249 / 4.373 | 9 / 3 |
| CLI | 735 | 561.706 / 5.056 | — | — | — |
| x64 | 354 | 175.644 / 2.200 | — | — | — |
| A64 | 379 | 164.031 / 2.214 | — | — | — |

The final two-host run was slower on Mochi and Core. On Kensa the
two-host run finished 41.151 s earlier, but vibux load rose from 4.92 to
12.86 during the one-host repeat. AWS built only three Kensa modules.
The fleet speed target remains unproven.

## What changed

Each worker runs one native Lake process per immutable generation. The
coordinator sends only missing source and dependency records. The worker
checks every dependency key and digest, installs a missing bundle once,
and keeps the verified copy until close. The compiler returns before Lake
finishes its trace. Only a matching positive Lake reply releases the bundle
for verification and publication by the coordinator. Process loss invalidates
outstanding replies and retires that worker for the build. A disconnect
leaves a private tree that the worker reaps after 30 minutes of inactivity.
The [model report](BUILD-SESSION-B.md) gives the checked invariants.

Giving a slow device a free slot made it take jobs with large import sets.
Mochi.Shell.LocalLandRead alone had 522 dependencies. AWS spent 220.73 s
fetching and 20.56 s compiling it. The new ranking estimates the cost of a
missing import with the smallest observed round trip per bundle after
subtracting worker time. It estimates a wait for a full worker from its mean
compile time divided by slots. Among eligible devices it minimizes transfer
plus wait, breaking ties by availability, load and action key. These estimates
use this build's observations only. The store protocol and resource checks
are unchanged.

Mochi's AWS fetch total fell from 632.206 s to 0.704 s, Core's from 25.449 s
to 1.249 s, and Kensa's from 299.705 s to 2.940 s. The AWS session still
took 61.638 s to start for the second Mochi run. Native startup is paid
once per device even if the scheduler only uses it for a few modules.
A slower device can still take an early critical module before feedback
is available. Workload, timing of callbacks and host load differed between
runs. These measurements do not establish a general scaling factor.

## Scope

* The scheduler and store ran on vibux. The benchmark called the same
  driver.build_package and scheduler.run as mochi build, including graph
  discovery, Lake replay, native linking, verification and store publication.
  Wall time excludes copying fixtures, provisioning, outer CLI startup
  and the additional offline digest comparison.
* No deployment. The harness supplied the endpoint list and fixed slot
  budgets. One device was one worker service with six slots on vibux.
  Two used those same six and one nice 19 slot on aws-dev by permission.
  The production load rule offered zero slots on AWS at load 140–168
  for 32 CPUs. Both temporary devices retained actual AC, disk and
  memory checks in the two-host harness. Discovery and capacity came
  from fixtures for the one-host bench.py runs.
* Both endpoints were real Linux machines with identical compiler fingerprints.
  The measurement harness forwarded service messages and read-only store
  requests over two mosshi-run binary pipes through the Mac. The temporary
  authority on vibux was accessible only on loopback. A dedicated transport
  carried one AWS call at a time and used one capacity report per graph.
  The transfer times include that relay. They do not estimate direct network
  bandwidth or Dango discovery overhead.
* The Kensa snapshot came from the AWS contracts workspace based on 658.
  Staged pinned packages and sibling sources only. Restored 25 symlink targets
  in the private x64 and A64 fixtures after checking all 25 against m12-check.
  Supplied Cli and ELFSage under kensa-ship from the identical manifest revisions.
  No live checkout changed. Targets were spec defaults, lean-core defaults,
  lean Kensa, lean-cli defaults, lean-x64 Kensa x64dec and lean-a64 Kensa.
* The initial one-worker runs were Mochi 359.475 / 3.729, Core 120.482 /
  0.759, Kensa 420.806 / 5.357. Clean Lake using the pinned compiler inputs
  and six threads took 403.956 s for Mochi and 101.462 s for Core. Other
  build jobs pushed vibux load above 20 during the Mochi reference. All
  959 and 71 canonical bundles respectively matched those references. Both
  fleet runs matched every bundle in those one-worker runs and all 677
  bundles of the initial full Kensa run. No clean Lake comparison for the
  other Kensa graphs is claimed.

## Aggregate phase seconds

Sum across cold module records, including concurrent work. These columns
do not add to wall time. Queue includes scheduler wait, fetch includes
staging inputs, start includes native session preparation, and compile
runs from submission to Lake completion. Stage encodes the private result.
Install writes it at the coordinator. Verify and publish are the driver's
measurements. RPC transport outside the worker is reported separately.

| Graph | Queue | Pack | Fetch | Start | Wait for startup | Compile | Stage | Install | Verify | Publish |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Mochi solo | 2232.288 | 1.558 | 8.826 | 3.672 | 12.749 | 1237.759 | 15.210 | 5.142 | 6.009 | 32.885 |
| Mochi before | 1838.611 | 1.881 | 640.844 | 67.036 | 13.551 | 1450.880 | 16.241 | 5.348 | 5.266 | 33.683 |
| Mochi after | 1154.550 | 1.226 | 8.778 | 65.383 | 13.110 | 1237.552 | 14.827 | 4.907 | 5.299 | 32.052 |
| Core solo | 62.843 | 0.105 | 2.436 | 1.103 | 0.166 | 227.016 | 2.279 | 0.752 | 0.332 | 4.096 |
| Core before | 50.224 | 0.237 | 28.537 | 43.529 | 0.167 | 365.974 | 2.923 | 0.972 | 0.441 | 5.394 |
| Core after | 66.921 | 0.114 | 4.412 | 19.154 | 0.201 | 233.861 | 2.149 | 0.684 | 0.307 | 3.812 |
| Kensa solo | 3054.230 | 1.858 | 11.515 | 1.576 | 2.237 | 1459.899 | 15.677 | 6.166 | 5.302 | 29.041 |
| Kensa before | 3250.543 | 2.853 | 313.188 | 40.630 | 2.197 | 1990.937 | 17.012 | 7.315 | 5.038 | 34.681 |
| Kensa after | 2435.793 | 2.055 | 13.078 | 11.087 | 2.172 | 1358.769 | 14.318 | 5.662 | 4.158 | 27.397 |
| CLI solo | 5393.846 | 1.761 | 10.586 | 1.461 | 0.432 | 2627.141 | 20.799 | 7.413 | 6.052 | 37.073 |
| x64 solo | 961.082 | 0.691 | 9.399 | 1.559 | 0.410 | 714.330 | 9.064 | 3.319 | 1.909 | 16.361 |
| A64 solo | 968.701 | 0.793 | 15.138 | 2.660 | 0.408 | 689.608 | 10.614 | 3.739 | 2.510 | 17.831 |

Aggregate AWS RPC time outside the worker was 14.795 s / 1.027 s on Mochi,
5.261 s / 0.249 s on Core, and 22.085 s / 2.781 s on Kensa, before / after.
A worker's store reads through the Mac are counted under fetch. Per-module
timings are emitted by tools/build/bench.py as ROW records. Production
placement uses its own live observations and needs no timing command.

All three repeated one-worker runs matched both two-host runs on all
canonical module bundle digests. The CLI and architecture-specific jobs
were individual cold runs. The CLI run preceded the placement change.
Single-worker runs do not compare worker costs.

# Build performance at 2249

## Worker reuse protocol, checked before implementation

[Memo](../tools/build/dispatch/Memo.tla) models two readers of one key
and a third requesting another. A private incomplete fill cannot enter the
memo. A completed fill can evict a resident reference while another reader
uses its immutable copy. Work lost before verification cannot replace the
slot. No lock is held across an operation that can block. Reads, fills and
evictions leave the visible publication map unchanged in Dispatch.

TLC 52a6ba2, one thread, OpenJDK 17.0.20.1. Memo.cfg generated 1,193 states,
442 distinct, depth 9. Verified and eventual termination passed with deadlock
checking and weak fairness of Step. Replacing the key comparison with a test
for any populated slot violated Verified at depth 4.

[Veil](../tools/build/dispatch/Memo.lean) checked exactReads on 4.35.0
without axioms. For arbitrary keys and values, verified insertions and removal
of any subset preserve agreement with evaluation. A held reference remains
valid after eviction. Check with lake env lean Memo.lean in the isolated
Veil package described in BUILD-B.md. Determinism, complete keying and correct
validation of new entries are premises. The models do not establish those
properties of Lake, Python or user code.

## Reproducible scheduler runs

With the source memo, explicit -j1 and package-relative compiler inputs,
both schedules matched every normalized file of the clean single-Lake
reference across 959 modules. The coordinator and workers used independent
local caches and one ephemeral HTTP authority. The test replaced capacity,
discovery and the wire, and left production services alone. It used six
total slots on one shared vibux host. The 1-minute load average at the
end of each run was 4.86 and 10.38 respectively, with a sample of 23.11
during the second run. Compare against the original direct 333.569 s and
the two single-Lake canonical runs of 360.983 and 260.580 s. Both cold
runs missed parity. Neither measures a second device.

| Elapsed seconds | One service × 6 | Two services × 3 |
| --- | ---: | ---: |
| Cold wall | 494.443 | 846.490 |
| Warm wall, zero dispatches | 3.438 | 3.505 |
| Modules per service | 959 | 469 and 490 |
| Queue sum | 4119.328 | 7200.966 |
| Pack sum | 12.725 | 21.340 |
| Fetch sum | 460.770 | 998.678 |
| Lake sum | 1898.245 | 3196.188 |
| Stage sum | 15.250 | 22.995 |
| Install sum | 6.304 | 11.535 |
| Verify sum | 20.130 | 38.123 |
| Publish sum | 33.839 | 61.805 |

A further two-service run after the linker changes below also matched
all 959 normalized bundles. It took 537.902 s cold and 3.432 s warm,
with 457 and 502 modules per service and zero warm dispatches. One-minute
load went from 4.58 to 6.01. Aggregate elapsed seconds were 4301.299
queue, 13.146 pack, 626.050 fetch, 1955.052 Lake, 15.773 stage, 6.638
install, 21.072 verification and 34.955 publish. The measured spread
across two-service runs is large. Neither meets the cold target.

The paired driver added explicit native library dependencies,
toolchain relocation and relative linker paths. The precompiled plugin
test passed on macOS, vibux and aws-dev. The real two-service import
fixture passed cold and warm with Lean 4.29.1, 4.34.0, 4.35.0 and 4.37.1.

## Cold dispatch, 29 December

See [shared measurements](BUILD-PERF.md) for A's store and driver.
The 1589.94 s figure includes A's first store prototype. On the same
2249 checkout as B's runs, direct Lake 4.34.1 took 333.569 s cold
(959 modules, LEAN_NUM_THREADS=6, absent .lake). All vibux tests used
a shared host. Neither elapsed ratios nor worker counts below measure
cross-device scaling. No worker was deployed.

| 15-module control | Cold wall s | Warm wall s | Sum of Lake calls s |
| --- | ---: | ---: | ---: |
| Original two single-slot services | 44.370 | 2.707 | 68.080 |
| Same services, compiled config seeded in each scratch tree | 15.469 | 2.563 | 19.485 |
| Direct Lake, independent clean trees | 9.022 and 9.543 | | |

The control targets were +Mochi.Fields.Tests, +Mochi.Git.Hash.Sha1.SHA1.Core,
+Mochi.Shell.Retry and +Mochi.BuildInfo. The seed experiment isolates
configuration reuse. The implemented worker keeps its own verified bytes,
so its first requests still pay for configuration.

For the process split, an isolated LAKE_OVERRIDE_LEAN toolchain recorded
start and end times around the original lean executable. The same 15
modules and one thread, compiled configuration in both trees, gave

| Lake invocations | Wall s | Lean compile calls | Sum compile s | Lean version probe s |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 27.057 | 15 | 24.496 | 0.185 |
| 15 | 51.900 | 15 | 29.168 | 1.943 |

After subtracting compiler and probe time, 2.376 s and 20.789 s remain
respectively. This includes graph construction, replay, hashing, process
startup and scheduling. No direct comparison with the earlier control
is warranted across different host loads.

The first full 2249 run used one six-slot service, a 256 MiB import memo
and A's batched reserve. Cold 1049.901 s, warm 10.031 s, 959 and zero
worker calls. Of 227544 dependency entries, 66508 called Store.fetch.
Those calls took 430.790 s of 2375.005 aggregate input seconds. Aggregate
Lake time was 2573.491 s. Materializing private input trees is expensive
even after a memo hit. For 200 modules, 2131 files and 245915478 bytes,
median materialization across three trials took 0.2835 s via driver.install
and 0.1094 s via exclusive creation in an empty private directory.

The worker now fills a bounded immutable memo with verified bytes, limited
to one quarter of its layer budget and at most 1 GiB for imports, with
32 MiB for configuration. Store misses use one reserve for the missing
closure. Local creation is exclusive before the compiler starts. Visible
output installation and publication stay with the coordinator. Only its
store credential can publish. Ready jobs are ordered by remaining path
length and then input order.

The worker's Unix socket also lost bursts. With 32 concurrent clients and
1024 short request/reply messages, Python 3.13 backlog 5 completed 47 and
returned EAGAIN on 977. Backlog 128 completed 1024. This is a distinct
listener from the authority HTTP port fixed in 2248. Neither listener
retries an ambiguous command.

## Coverage

The 24 scheduler, worker-input and integration tests include an external
path package, a locked subdirectory, an escaping path, memo eviction,
real native objects and an unavailable toolchain. Kensa CLI pins
leanprover/lean4:nightly-2026-09-21. Elan installs it under lean4-nightly.
Workers ask Elan to resolve the requested pin offline before checking the
installed set and A's toolchain digest. On aws-dev, all five package pins
matched the coordinator's exact toolchain fingerprint.

Run from tools/build with A's matching driver, store and bench.

```sh
python3 -B -m unittest test_scheduler test_worker_inputs test_dispatch_store
```

## Worker checks

The same 15-module control on the current paired driver and worker, two
one-slot services starting with empty caches, took 27.865 s cold and
1.177 s warm. The compiled configuration is built once per service unless
concurrent misses overlap. Sum of Lake calls 40.151 s, fetch including
probe 4.163 s, stage 0.174 s, install 0.104 s, coordinator verification
0.103 s and publication 0.872 s. Ready/slot waits summed to 87.209 s.
The 24 tests passed on the Air in 20.978 s and on vibux in 12.411 s.

AWS scratch based on Kensa 658, real compilation using two one-slot
services, simulated discovery and wire. Sources stayed on aws-dev. The
CLI and x64 package pins used nightly-2026-09-21. RV64 used 4.34.0.
Each target was +Batteries.Data.List.Perm, a locked external dependency.

| Root | Modules | Cold s | Warm s | Warm dispatches |
| --- | ---: | ---: | ---: | ---: |
| lean-cli | 7 | 61.481 | 1.639 | 0 |
| lean-x64 | 7 | 64.146 | 1.415 | 0 |
| lean | 12 | 176.675 | 8.422 | 0 |

These are subset tests. The CLI and x64 check exercises Elan's nightly
normalization. A's external package preflight and replay are separate
from worker compilation.

## Remaining cost

A ready miss must currently return the complete Lake trace and sidecars
to the coordinator. It therefore runs Lake in each private module tree.
The process split above used the pinned toolchain's LAKE_OVERRIDE_LEAN and
a temporary LEAN_SYSROOT solely to measure the compiler calls. The next
interface to test with A would keep one Lake process responsible for traces
and dispatch only prepared compiler requests. It must account for traces
being written after the compiler exits, and for native compilation and
linking. The paired driver now normalizes filenames. It still starts Lake for each module and leaves installed toolchains unchanged.

## Matched workloads and determinism

2249 on vibux, 959 modules and six total slots, intermediate revision
before stabilizing compiler inputs. Each cell below is a sum of
per-module elapsed seconds except the wall rows. Queue includes waiting
for a scheduler thread and for an available slot. These spans overlap.
Stage times encode and validate the return bundle. The wire is simulated.
Publish measures upload and validation by the store. No one-way network
transfer latency was measured.

| Phase | One service × 6 | Two services × 3 |
| --- | ---: | ---: |
| Cold wall | 885.488 | 770.709 |
| Warm wall | 3.722 | 4.280 |
| Modules per service | 959 | 480 and 479 |
| Ready and slot queue | 10233.339 | 5464.228 |
| Pack | 249.615 | 305.897 |
| Probe and fetch | 1015.335 | 1173.233 |
| Lake including compiler | 3177.866 | 2165.313 |
| Stage | 26.730 | 23.196 |
| Install | 16.089 | 11.602 |
| Verify | 26.104 | 24.898 |
| Publish | 92.417 | 60.736 |

Warm dispatch count was zero in both runs. Both cold builds failed the
byte equality gate. Comparing them to each other gave 267 differing oleans
and 859 differing traces. The bytes of Mochi.Git.Object.olean contained
the absolute temporary source filename. Compiling with the coordinator's
logical filename through stdin removed all but five olean differences
against direct Lake. These still affected 256 downstream input hashes.
The five modules were Hot.SnapshotMemo and Remote.TreeGate, ResolveAtomic,
ResolveSeen and ResolveReplyEffect under Mochi.

At fixed inputs and output paths, LEAN_NUM_THREADS=1 still produced
three distinct hashes in three trials for each of TreeGate, ResolveAtomic
and ResolveSeen. Explicit lean -j1 produced one hash per module across
three trials each for all five modules. Two independent clean single Lake
invocations with package-relative source names and -j1 took 360.983 and
260.580 seconds. All 959 normalized bundles matched, including setup,
traces and every binary byte. The comparison uses driver.output, never
rewrites a binary and does not compare to the unmodified absolute names.

The coordinator now uses the same verified immutable memo for encoded
sources and configuration. It holds up to 32 MiB per scheduler invocation.
Source lookup uses root, name and source digest. Configuration lookup uses
root and the driver's configuration digest. With six packing threads and
every tenth module in graph order, 96 requests contained 22497 dependency
records and 391642748 base64 bytes. Three passes with fresh caches took
11.596, 9.892 and 7.809 seconds before reuse and 0.733, 0.685 and 0.658
seconds afterwards. The retained entries used 10930432 bytes by memo
accounting. This measures packing only.

## Kensa compilation on aws-dev

The paired driver and workers with the linker adjustments built all
71 lean-core modules cold on two one-slot services in 673.071 s. They
matched every normalized file from a clean single Lake invocation using
the same compiler settings, 581.993 s cold. Warm took 1.840 s with zero
dispatches and 3.070 s through single Lake. Workers handled 33 and 38
actions. Aggregate elapsed seconds were 5150.059 queue, 0.089 pack,
50.490 fetch, 1112.921 Lake, 6.013 stage, 1.511 install, 1.231 verification
and 10.805 publish. TestRun and TestBufSeg alone took 332.706 and 176.696
seconds inside Lake. Load averages near 160 on 32 CPUs make timing
comparisons noisy. No full cold distributed timings for the other four
packages are available.

An earlier 71-module lean-core graph from Kensa 658 ran from clean trees on the
same shared host. These runs preceded source path normalization. They
differed from plain Lake on 11 oleans and 63 traces. They do not pass
the determinism gate. Both runs had zero warm dispatches.

| Phase | Plain Lake | One service × 2 | Two services × 1 |
| --- | ---: | ---: | ---: |
| Cold wall | 738.484 | 1031.520 | 815.380 |
| Warm wall | 0.830 | 2.013 | 1.972 |
| Modules per service | | 71 | 30 and 41 |
| Queue | | 6935.504 | 5453.794 |
| Pack | | 1.892 | 1.100 |
| Fetch | | 78.073 | 60.729 |
| Lake | | 1692.447 | 1360.334 |
| Stage | | 10.597 | 6.878 |
| Install | | 2.862 | 1.742 |
| Verify | | 1.213 | 1.142 |
| Publish | | 16.262 | 8.785 |

On the other four package graphs a separate test seeded actions from
the host's compiled reference. Real requests built selected modules with
the entire dependency closure on isolated workers. The times include
seeding, final replay and checks. They are **not cold build times**.

| Package | Worker targets | Largest closure | Seeded wall s | Warm s |
| --- | --- | ---: | ---: | ---: |
| lean-cli | Main:o | 734 | 148.104 | 16.333 |
| lean-x64 | Kraken.X64.OmniSemantics and Kensa.X64.Iris | 302 | 131.337 | 11.251 |
| lean-a64 | Arm64.Trusted.Spec.AsciiNum:o and Kensa.A64.Iris | 300 | 153.923 | 6.456 |
| lean | Kensa.Iris.RV | 670 | 146.977 | 11.113 |

Each warm run dispatched zero actions. Main and Kensa.Iris.RV matched
the reference bundle. The x64 and A64 Iris binaries matched but their
setup and trace differed. The earlier x64 reference still named the
external Kraken checkout. The A64 reference lacked the AsciiNum native
object and the worker built it. The RV measurement used the diagnostic
source inventory experiment. A previous RV attempt against an incomplete
reference aborted in decode. Replays require a complete, stable reference.

A64 originally failed on missing Arm64.Trusted.Pure.Align and syscall
sources. The native plugin needs 41 more modules than Lean's transitive
imports. Supplying package sources in a scratch experiment allowed the
build but it took 512.822 s including seeding. A's linkOnly descriptors
put these modules into the scheduled graph. The 300-dependency request
above used that interface. The worker retains the full descriptor and
relocates both toolchain and package paths with driver.localize.

The four-module precompiled-library test exposed absolute linker paths.
On macOS otool -D showed an absolute install name and on vibux readelf
showed the temporary sysroot in RUNPATH. With the paired driver using a
relative sysroot and a Darwin install name under @rpath, the test passed
on both systems including coordinator replay and zero warm dispatches.

## Single Lake process experiment and publication boundary

The 15-module process measurement motivates running a single parent Lake
process for the graph. An up-to-date LEAN_NUM_THREADS=1 invocation on a
complete tree still took a median of 0.633 s for Fields.Tests, 0.663 s
for Hot.LiveConflicts and 1.010 s for Mochi with --rehash. Removing that
flag in an isolated control took 0.558, 0.569 and 0.782 s respectively.
The worker retains full hashing. Changing this flag would still leave
per-action startup and graph costs.

A compiler adapter cannot wait for the trace that Lake writes after
its child exits. [Handoff](../tools/build/dispatch/Handoff.tla) refines
Dispatch with a private compiler result followed by a complete staged
bundle. The compiler may return a private result without publishing.
Only the parent can stage it with the trace and publish. A late result
after loss cannot commit. No compiler interception is enabled by this
model. A still owns the trace and store interface.

TLC 52a6ba2 checked Handoff.cfg with one reliable worker. It generated
12476 states, 5009 distinct, depth 33. With Reliable = {} it generated
135143 states, 46649 distinct, depth 34. Both passed deadlock, trace
ordering, exclusive ownership, dependency closure, complete publication,
no lost update, progress and no starvation. Survival is conditional on a
reliable worker. Making Return require a staged trace deadlocked at depth 2.
The separate [Veil refinement](../tools/build/dispatch/Handoff.lean)
preserves Dispatch.Sound and requires each staged pair to have returned,
for arbitrary graphs. It uses the existing proof of preserves. The check
reports propext, Classical.choice and Quot.sound. Run beside Dispatch.olean
in the isolated Veil package with LEAN_PATH="$PWD" lake env lean Handoff.lean.
This models publication order, not Lake process scheduling or native
object availability. Those still require a driver design with A.


## Per-module process timing

Single-slot service, same 15 targets, worker-local compiler timing probe.
Start covers preparation of the pinned environment and time inside Lake
before the compiler. It includes graph evaluation, version probes and any
config compilation. End covers Lake after the compiler exits. This probe
records the process boundary and adds its own overhead. It cannot isolate
the exact duration of in-process Lake elaboration. The first job had an
empty config directory. The next 14 received compiled Lake config files.
Total start 24.610 s, Lean 22.163 s and end 2.083 s. Version probes within
start accounted for 1.582 s. Reused median start was 1.333 s. Cold wall
was 69.977 s and warm 1.600 s, with zero warm dispatches.

| Module under Mochi | Config | Start s | Lean s | End s | Probe s |
| --- | --- | ---: | ---: | ---: | ---: |
| Git.Hash.Sha1.Lean.UInt | fresh | 6.0502 | 0.6157 | 0.2749 | 0.0876 |
| Fields.Basic | reused | 1.4007 | 0.8692 | 0.1121 | 0.0943 |
| Git.Hash.Sha1.Hex | reused | 1.4569 | 2.9521 | 0.1485 | 0.1823 |
| Fields.Lemmas | reused | 1.4065 | 2.3758 | 0.1044 | 0.1225 |
| Git.Hash.Sha1.ByteVector | reused | 1.3068 | 1.5654 | 0.1238 | 0.1025 |
| Git.Hash.Sha1.SHA1.Constants | reused | 1.7008 | 0.8408 | 0.1018 | 0.1329 |
| Git.Hash.Sha1.SHA1.Padding | reused | 1.7368 | 0.762 | 0.1098 | 0.1093 |
| Git.Hash.Sha1.Lean.UIntFast | reused | 1.3358 | 0.7493 | 0.1072 | 0.1329 |
| Git.Hash.Sha1.SHA1.Primitives | reused | 1.2303 | 0.4811 | 0.1068 | 0.1242 |
| Fields.Main | reused | 0.9205 | 1.8249 | 0.15 | 0.0833 |
| Git.Hash.Sha1.Hash.Streaming | reused | 1.3306 | 4.2546 | 0.1023 | 0.0942 |
| BuildInfo | reused | 1.2809 | 0.6461 | 0.2074 | 0.1108 |
| Shell.Retry | reused | 1.4295 | 0.8179 | 0.1327 | 0.0849 |
| Fields.Tests | reused | 1.2853 | 1.5342 | 0.1564 | 0.0735 |
| Git.Hash.Sha1.SHA1.Core | reused | 0.7381 | 1.8736 | 0.1446 | 0.0466 |

A private CLI test ran the binary built from 2249 with the paired
driver and worker. Dango status and the endpoint transport were fixtures.
The first workspace called probe and built Trial once. The second
workspace restored it without worker discovery. The compiled CLI also
completed the workspace publication, refresh and removal checks. No Dango
target, hook or daemon was registered or replaced.
