# Mochi build measurements

A owns this file and the driver, store and benchmark. B supplies worker,
transfer and scheduler measurements in BUILD-PERF-B.md.

## Integrated worker results on 2252

Cold / warm wall seconds. The two-host runs used six slots on vibux and
one explicitly reserved nice 19 slot on saturated aws-dev. Production
admission would have refused that device. No deployment. Every warm run
dispatched zero jobs. The [worker report](BUILD-PERF-B.md) gives per-phase
totals, transport details, canonical comparisons and limitations.

| Graph | Modules | One worker | Two before | Two after | AWS modules before / after |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mochi | 959 | 276.332 / 3.751 | 926.611 / 3.820 | 324.260 / 3.368 | 10 / 3 |
| Core | 71 | 94.055 / 0.698 | 207.536 / 1.164 | 125.539 / 0.922 | 3 / 1 |
| Kensa | 677 | 380.400 / 6.796 | 649.508 / 5.249 | 339.249 / 4.373 | 9 / 3 |
| CLI | 735 | 561.706 / 5.056 | — | — | — |
| x64 | 354 | 175.644 / 2.200 | — | — | — |
| A64 | 379 | 164.031 / 2.214 | — | — | — |

Input locality reduced the two-host Mochi fetch total from 640.844 s to
8.778 s. The final single-worker run beat the forced two-host run on both
Mochi and Core. Keep activation blocked pending healthy-host scaling data.

## Persistent worker session contract

A supplies driver.session_command(root, options) returning (argv, env).
B starts that command with cwd=root and pipes stdin and stdout. Ship
Session.lean beside driver.py. One process and one private tree belong
to one immutable build snapshot on one worker. Reuse a loaded workspace
across all its requests. Do not replace a module, source or import while
the session is alive. A different toolchain, configuration, source map
or dependency digest needs a new session. B owns staging and lifetime.

The protocol is newline-delimited UTF-8. Send JSON [id, targets] with a
unique unsigned integer id and a nonempty list of Lake target strings.
A ready line is `MOCHI_LAKE ready`. Completion lines are
`MOCHI_LAKE ok ID` or `MOCHI_LAKE failed ID`. Other output is diagnostic.
Completions may be out of order. Drain diagnostics while sending work.
Send EOF to close. Treat process loss as loss of every outstanding private
attempt. Reject duplicate or unknown ids. Only acknowledge a build after
Lake completes the facet, including the trace. The coordinator still checks
the complete result and owns publication. Do not run Lake per module.

### Handoff to B

The Dango zipapp includes the driver resource. Call session_command
once for the worker generation. It prepares a native entry point using
the pinned lean and leanc, so include that preparation in startup time.
Keep stderr draining. Each worker sets LEAN_NUM_THREADS according to
its slots. Each Lean compiler still receives -j1. One Lake Workspace
and one runFetchM retain the loaded configuration and Lake job table.
Only one reader mutates the table. Completion tasks serialize replies.
A failed request reports failure before EOF. Close and discard a failed
generation. The coordinator can publish only a checked, current attempt.

Materialize the pinned package configs before launch. Install missing
imports and their sources before submitting each new target. Reuse
existing files only for matching keys and digests. Synchronize that
installation with other requests. Do not replay worker config files into
a running session. On full cache hits there is no session startup.

### Model checked before implementation

Session.tla explores two workers, two independent modules, their join,
at most one worker loss and late replies. With weak fairness TLC generated
15,821 states, 6,461 distinct, to depth 28. It found no deadlock,
incomplete reply, missing import, stale publication, lost update or
starvation. Every run closed. Allowing reply at compiler return before
the trace violated Complete at depth four. This is a finite check.
The Veil transition system in tools/build/proof/Session.lean refines
Mochi.BuildCache.Sound.Reach. Its keySound theorem gives equality to
building the key under the same producer and digest assumptions.
The refinement assumes an immutable generation and checked publication.
It does not verify the worker implementation.

### Process boundary on the 15-module probe

Vibux, change 2249 sources, Lean 4.34.1, one slot, B's 15 modules
in dependency order. Each run began with no .lake. A wrapper timed the
actual Lean subprocess on both runs. All 15 normalized bundles matched.
The direct run retained compiled config across invocations. The session
paid 2.183 s for preparation and 3.994 s to reach ready, once. The
first direct invocation took 3.102 s to reach the compiler.
The later median fell from 0.500 s to 0.038 s. The host was shared
with a separate clean build. The comparison excludes transport and store.

| Execution | Wall s | Sum before Lean s | Lean s | Sum after Lean s |
| --- | ---: | ---: | ---: | ---: |
| Lake per module | 21.178 | 10.098 | 9.570 | 1.457 |
| One session | 16.416 | 0.560 | 9.411 | 0.100 |

Wall includes setup and shutdown. The session columns exclude one-time
setup. Version probes within the direct pre-compile time took 0.646 s.
There were no probes in the session request intervals.

On macOS the same source built TOML and Lean DSL packages on Lean
4.29.1, 4.34.1 and 4.37.1. On vibux the sandbox zipapp built both
formats on 4.34.1 and 4.37.1 using private Nix-compatible launchers.
Each test requested leanArts and then a native object with stdin open.
The native entry point initializes Lake as LakeMain does. Interpreting
the script crashed during DSL initialization on 4.29.1.

### Single-worker compiler comparison

Vibux, six slots. Submit one target per module after its imports complete,
prioritizing the longest remaining path. Keep at most six requests in flight.
The session timer starts before session_command and ends at process exit.
Each root starts without .lake. Compare every file returned by driver.output
against the same sources built by one clean Lake invocation with the same
path adapter, -j1 Lean compiler and LEAN_NUM_THREADS=6. Planning is measured
separately. These tests stage all sources up front. They exclude transfer,
store, scheduler and final coordinator replay.

| Sources | Targets | Plan s | Session ready s | Session total s | Clean Lake s | Bundles differing |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mochi 2249, Lean 4.34.1 | 959 | 3.576 | 4.618 | 264.344 | 298.590 | 0 |
| Kensa Core 658, Lean 4.34.0 | 71 | 0.464 | 3.507 | 109.386 | 97.301 | 0 |

Mochi's median module latency was 0.882 s. A preliminary interpreted
session took 356.458 s on a busier host and also matched all 959 bundles.
One-minute load at completion was 11.53 for that run, 8.15 for the clean
reference and 8.19 for the native session. Only the native entry point ships.
Kensa Core took 12.4% longer in the session. Load at completion was 5.91
for the session and 4.97 for the clean reference. Direct warm Lake took
0.214 s. These single runs do not establish an end-to-end speedup.
The other Kensa packages still need full worker runs. Keep activation
blocked until B replaces per-action Lake startup and measures the complete
path, including warm hits and two real workers.

## Joint interface

Store.reserve(keys, owner) returns a map of pins acquired atomically by
the authority. Set reserved=that_map on fetch calls for this batch. A
single fetch also uses reserve. Collect the unique closure once per job.
The coordinator uses Store.digests(config, owner) to read only key hashes.
Each action has its descriptor and store set before worker.build. The
records map holds every dependency needed for worker transfer.

A adds driver.layout(root) to enumerate allowed sources and their build
directories. B must keep package-relative paths, including .lake/packages
and declared sibling roots. Use driver.layout(root).config_files() for
config inputs, driver.layout(root).build(desc) for output roots. The
descriptor has package = relative directory of the Lake package producing
the module ('.' for the current one). Keys include config file paths and
content. Short fixture packages need no special handling. Use
driver.lake_args(root) before build on workers to select locked dependencies
without access to the network. The driver handles queries and final linking.

## Direct baseline

Vibux, Mochi spec 2238, Lean 4.34.1, 958 modules, 12 CPUs available
according to nproc, shared host. Plain Lake from an absent .lake took
302.156 seconds. Replay took 0.562 seconds. The earlier 1589.94 second
measurement included the initial store prototype. Its load was different.
The 6548.41 second run on two one-slot services on the same machine
included real compilation and store I/O. Discovery and wire were simulated.

## Protocol

The batched reserve operation pins the intersection of requested and
committed keys atomically. It projects to the same retain step in the
Veil proof. TLC checked 164917 generated states, 8100 distinct, depth 17.
KeySound, NoLostPin, NoStarvation, Collect and deadlock checks passed
before changing the transaction. Build 2248 set the listener backlog to
128. The prior setting of five lost 2 of 1024 requests at concurrency 32.
After the change three 1024-request trials completed without loss.

## Store profile before changes

The same 958-module plain build supplied verified outputs for an isolated
HTTP store. Two complete warm builds with the scheduler took 23.08 and
34.74 seconds. Lake graph queries and translation took 4.27 and 3.98
seconds. Both sent 958 pin requests. Reading outputs for final verification
took 5.98 and 12.36 seconds. Recompressing them took another 5.47 and 10.95
seconds. These last two phases ran serially after Lake. Pin calls summed
to 22.47 and 20.28 seconds across callback threads. Do not add concurrent
durations to wall time.

## Worker profile

B measured change 2249 on vibux. Plain Lake took 333.569 s. A single
service with six slots took 1049.901 s cold and 10.031 s warm. All 959
actions ran cold. No actions ran warm. These were shared-host runs, not
a matched load comparison. This misses the cold target.

| Cold stage | median s/module | p95 s/module | sum s |
|---|---:|---:|---:|
| Queue for a slot | 0.949 | 92.894 | 13718.806 |
| Pack inputs | 0.141 | 0.456 | 162.842 |
| Toolchain probe | 0.132 | 0.311 | 153.270 |
| Fetch and prepare inputs | 2.120 | 6.405 | 2375.005 |
| Lake including compile | 1.837 | 6.294 | 2573.491 |
| Stage output | 0.020 | 0.057 | 24.905 |
| Install | 0.010 | 0.054 | 14.834 |
| Coordinator verification | 0.00063 | 0.00185 | 0.988 |
| Publish to authority and local cache | 0.055 | 0.197 | 75.499 |

B's full.log had 227544 dependency entries and 66508 store fetches.
Those fetch calls accounted for 430.79 s of input preparation. Rebuilding
private trees and processing their inputs cost more than downloading
artifacts. Upload to the store includes validation at both layers. Queue
time overlaps worker execution. Worker transport was in-process.

For a fresh isolated profile, run
`python3 tools/build/bench.py --workers 1 --slots 6 spec` in a disposable
workspace. Every ROW records one action. The current queue includes the
time from readiness to callback start as well as slot acquisition. RPC and
dispatch include nested times. Neither should be added to their components.

B's five-run median in seconds was 0.0026 for true, 0.0652 for lake
--version, 0.0677 for lean --version and 0.544 for an up-to-date Lake
module. A's two single-module runs took 8.345 and 5.856 s with fresh
configuration and 1.182 and 0.906 s with the compiled configuration reused.
B's 15-module control used two one-slot services. Total time inside Lake
went from 68.08 to 19.485 s with config reuse. Wall time fell from
44.370 to 15.469 s. Direct builds of the same targets took 9.022 and
9.543 s wall time. In a separate single-threaded trace with the config
already compiled, one invocation took 27.057 s including 24.496 s in
Lean. Fifteen invocations took 51.900 s including 29.168 s in Lean.
The Lean version probes alone rose from 0.185 to 1.943 s. Repeated Lake
work is still a blocker for cold parity.

## Changes and replay

The driver reserves candidate keys in one transaction and reuses the
descriptors of the dependency-closed pinned subset. It reads the verified
archive manifest and compares the actual workspace file set and bytes.
A stale file or a missing member forces reinstall. Final Lake replay checks
inputs again and the driver compares output hashes. Graph reuse requires
the same source inventory and content, options, targets and toolchain.
Adding or editing a module invalidates that memo.

On 2238, 958 resident hits took 5.886 and 5.018 s, then 4.055 and 3.089 s. Each run sent one
index, one pin and one release. There were zero worker calls. An earlier
iteration measured 4.25 s, then 12.42 s under load with file-set checks.
The schema 2 repeat took 9.859 and 4.832 s with the original direct output
fixture. These measurements do not establish near-instant replay.

## External packages

The coordinator reads the locked package directories, projects declared
path dependencies into private output roots and gives Lake an override file.
Workers need no checkout of those dependencies. Lake still reads each
package configuration. The coordinator must have the source checkouts,
including pinned .lake/packages. No command in this test fetched from Git.
The sibling Kensa libraries and packages stayed on aws-dev.

The private test used a working tree based at Kensa 658. A fresh Mochi
checkout returned HTTP 401. The fixture contained source and configuration,
with source links materialized and the locked dependencies staged locally.
The AWS host was shared, with observed load averages above 150 on 32 CPUs.
The timings below are elapsed seconds. A full store replay packs each
action's source and external inputs, returns Lake's already compiled files
through the worker output decoder, verifies and publishes, then exercises
the scheduler against that authority with a new machine cache and again
with resident files. The replay test does not measure distributed compilation.


| Package | Modules | Direct cold | Direct warm | Empty machine cache | Resident |
| --- | ---: | ---: | ---: | ---: | ---: |
| lean-core | 71 | 569.025 | 0.699 | 5.719 | 3.441 |
| lean Kensa | 677 | 1141.065 | 2.709 | 35.469 | 17.457 |
| lean-a64 Kensa, initial graph | 338 | 543.504 | 1.068 | 42.404 | 12.081 |
| lean-x64 Kensa x64dec | 354 | 720.561 | 0.448 | 36.504 | 15.053 |
| lean-cli including native kensa | 735 | 1408.313 | 1.537 | 63.162 | 16.308 |

Two private worker services on the same host also compiled
+Arm64.Trusted.Spec.AsciiNum:leanArts on 4.35.0 in 26.622 s cold and
1.786 s warm for two modules. On the CLI nightly the seven native jobs
for +Batteries.Data.List.Perm:o took 83.875 and 3.362 s. After the
source path fix that sample took 106.015 and 3.304 s. Both used five
slots per service, simulated discovery and wire, real Lake and a loopback
authority. The five full replays used the earlier driver during development.
B tested Main:o with all 734 CLI imports already built.

B handoff for path independence. In worker.lake call
`env = dict(driver.lake_env(root), LEAN_NUM_THREADS="1")` once for
each private attempt. Keep the Lake arguments unchanged. The driver
ensures Lean sees package-relative source names before serialization.

The initial AArch64 replay omitted shared-library members outside the
Lean import closure. A stricter inventory check exposed an extra c.o
during final Lake replay. Lake's precompileImports and library modules
queries resolved 50 Arm64 modules instead of nine. Kensa.A64 now carries
41 additional shared-library inputs. These affect the key, while Lean's
setup file lists only its actual imports. The plugin path for the pinned
toolchain is relocated when installing setup files. A worker restores
that path with driver.localize(root, data, prefix). After this change and
explicit -j1 the two-module and seven-module worker checks took respectively
13.677 and 96.755 s cold, 2.365 and 1.667 s warm.

A clean AArch64 reference compiled through the filename adapter in
667.937 s. The corrected 379-action graph took 20.121 s with an empty
machine cache and 6.851 s resident. The first worker comparison differed
on the diagnostic command path in Kensa.A64.trace. Recompiling that
target with the relative sysroot and canonical command paths gave an
exact match on every returned file, including the trace. The consumer
worker fetched 67 inputs, including 41 shared-library members outside
the Lean closure. The 68-action slice took 8.078 s to restore and
3.143 s resident. No five-package distributed cold time is claimed.

## One service after worker changes

B's next run at 2249, one six-slot worker, took 885.488 s cold and
3.722 s warm. This was 2.65 times the 333.569 s direct Lake time. Fetch
fell from 2375.005 to 1015.335 aggregate seconds. Aggregate Lake time
rose to 3177.866 s. These runs preceded the portable source fix.

| Cold stage | median s/module | p95 s/module | sum s |
| --- | ---: | ---: | ---: |
| Queue from readiness | 1.028 | 61.299 | 10233.339 |
| Pack | 0.211 | 0.664 | 249.615 |
| Input fetch and preparation | 0.896 | 2.251 | 1015.335 |
| Compile via Lake | 2.453 | 7.290 | 3177.866 |
| Stage | 0.019 | 0.089 | 26.730 |
| Install | 0.010 | 0.061 | 16.089 |
| Verify and hash | 0.019 | 0.069 | 26.104 |
| Publish | 0.078 | 0.226 | 92.417 |

The first, middle and last rows sorted by closure size illustrate the
critical-path scheduling policy. Times are in seconds.

| Module | Imports | Queue | Fetch | Compile | Stage | Verify | Publish |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Mochi.BuildCache.Sound | 0 | 220.024 | 0.187 | 1.727 | 0.048 | 0.009 | 0.094 |
| Mochi.Hot.RefreshH | 212 | 0.084 | 1.115 | 2.012 | 0.056 | 0.023 | 0.080 |
| Mochi | 946 | 0.0001 | 1.837 | 1.217 | 0.006 | 0.005 | 0.032 |

## Two services after worker changes

B split six slots between two services on the same host, which took
480 and 479 jobs. Cold was 770.709 s and warm 4.280 s with zero worker
calls. This still cost 2.31 times direct Lake. It does not demonstrate
multi-device scaling. Store publication and coordinator verification
accounted for 85.634 aggregate seconds. Input preparation and compilation
accounted for 3338.546. The current per-module Lake startup and dependency
materialization still block deployment.

| Cold stage | median s/module | p95 s/module | sum s |
| --- | ---: | ---: | ---: |
| Queue from readiness | 0.611 | 34.458 | 5464.228 |
| Pack | 0.121 | 1.357 | 305.897 |
| Input fetch and preparation | 0.532 | 5.265 | 1173.233 |
| Compile via Lake | 1.623 | 5.394 | 2165.313 |
| Stage | 0.018 | 0.062 | 23.196 |
| Install | 0.008 | 0.036 | 11.602 |
| Verify and hash | 0.014 | 0.091 | 24.898 |
| Publish | 0.049 | 0.160 | 60.736 |

## Source path reproducibility

Plain and dispatched builds at 2249 differed on 859 traces. Of those,
592 differed only in inputs and depHash. Another 261 had different inputs
and olean bytes. Six had the same recorded inputs and different oleans.
Mochi.Git.Object.olean contained the full absolute filename, including
the randomly generated worker directory. Eight repeat builds at the same
path with one or six Lean threads gave one digest.

Schema 2 separates the earlier keys. Lake's LAKE_OVERRIDE_LEAN mechanism
lets an attempt pass the relative source name to the pinned compiler.
The compiler generates the binary once. The driver normalizes toolchain
paths only in the diagnostic command lines in the trace. Native object
bundles for Mochi.Git.Object and Mochi.Impl.ListEqTR matched across
different-length roots with one and six threads. Direct Lake replay
left them unchanged. test_portable.py also asks Lean to persist its input
file name, then compares complete bundles across directories.


Relative filenames alone left five differing oleans and 444 differing
traces across two clean 958-module builds. LEAN_NUM_THREADS=1 alone
did not stabilize parallel elaboration. Passing -j1 to Lean for each
module produced a single olean digest per module over six runs each of
TreeGate, ResolveAtomic, SnapshotMemo, ResolveSeen and ResolveReplyEffect.
B compared all 959 module bundles from two clean Lake runs at 2249 with
relative filenames and -j1. All matched. The runs took 360.983 and
260.580 s. These isolate compiler reproducibility, without the scheduler.

Even with identical objects, the Nix compiler wrapper placed a temporary
toolchain directory in the Linux shared library RUNPATH. The worker and
coordinator now give Lake a relative sysroot. The two-root Nix probe
then produced identical shared library bytes. The macOS linker records
the absolute output name by default. The driver sets the library install
name to @rpath and the library basename. Toolchain identity includes the
compiler argument adapters. The operating system and machine architecture
remain separate action inputs.

The four-module shared-library dispatch and replay passed on Linux
and macOS. The macOS run used two single-slot test services and took
20.819 s cold and 2.761 s warm. The three loopback tests needed local
listener permission. No production listeners were used.

## Repeat with B's input packing changes

At 2249, a further six-slot single-service run of 959 actions took
494.443 s cold and 3.438 s warm with no warm dispatch. Total worker
seconds were 12.725 packing, 460.770 fetching, 1898.245 compiling,
15.250 staging and 6.304 installing. The coordinator spent 20.130 s
verifying and 33.839 s publishing. Median queue time was 0.440 s and
p95 was 28.232 s. The run still took 1.48 times the original direct
Lake baseline. Shared-host load varied. See B's measurements for
subsequent scheduler runs. Neither cold parity nor a fleet speedup has
been established. Leave activation blocked.

## B's reproducibility and worker measurements

All three 959-module scheduled runs in the following comparison matched
every normalized bundle from clean Lake with package-relative source
names and explicit lean -j1. The two reference builds took 360.983 and
260.580 s. The original unmodified Lake baseline was 333.569 s. Both
services in each two-service test ran on vibux with six total slots,
independent caches and a shared HTTP authority. Discovery, capacity and
the wire were simulated. One-minute load at completion ranged from 4.86
to 10.38. These are shared-host measurements. No fleet deployment or
speedup is established.

| Schedule | Cold s | Warm s | Cold calls per service | Warm calls |
| --- | ---: | ---: | --- | ---: |
| One × 6, as above | 494.443 | 3.438 | 959 | 0 |
| Two × 3 | 846.490 | 3.505 | 469 and 490 | 0 |
| Two × 3 with linker fixes | 537.902 | 3.432 | 457 and 502 | 0 |

Final two-service aggregate elapsed seconds were 4301.299 queue,
13.146 pack, 626.050 fetch, 1955.052 Lake, 15.773 stage, 6.638 install,
21.072 verification and 34.955 publish. Waits and work overlap. A
separate 15-module compiler probe spent 6.050 s before its first
compiler invocation and a median 1.333 s with compiled config reused.

On aws-dev the paired driver and two one-slot services built all 71
Kensa Core actions from empty caches. Cold took 673.071 s and warm
1.840 s with zero dispatches. Clean single Lake with the same compiler
settings took 581.993 and 3.070 s. Every normalized file matched. The
other four Kensa graphs have replay and selected real worker coverage.
Full distributed cold times for them remain unmeasured.

[Worker results and protocol checks](BUILD-PERF-B.md) include transfer
profiles and a checked model for returning compiler results before
Lake writes traces. The integrated worker now keeps one native
session per generation. See the measurements above.
