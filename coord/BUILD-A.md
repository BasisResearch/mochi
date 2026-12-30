# Store and Lake validation

## Protocol

The authoritative record is a partial map from action key to the digest of
a complete bundle. Upload buffers are private. Every transaction either
publishes and pins, returns verified content under a pin, removes some of
one owner's pins or collects unpinned keys. Failed writes cannot change the
visible digest. Closure hashes refer to the outputs actually consumed.

TLC on vibux with the Nix OpenJDK 17 runtime and tla2tools.jar checked
[Store.tla](../tools/build/Store.tla) before implementation. The first
model generated 8,605 states, 900 distinct, depth 12. Selective release
generated 14,005, 900 distinct, depth 12. The final model explicitly includes
interrupted, misdirected and corrupt transfers. It generated 126,037 states,
8,100 distinct, depth 17, with no errors. Two writers and two keys suffice
to exercise a contested key, two independent writes and a shared pin.
Removing the transfer check violates KeySound in three states by committing
a partial upload. This negative control was run outside the workspace.

KeySound covers committed and observed outputs. NoLostPin covers every
owner. Deadlock checking is enabled. Under weak fairness for Finish and
GC, each pending request finishes or aborts and continuously eligible
garbage is eventually collected. No assumption forces a lost worker to
return an artifact. GC in the model represents pressure above budget.
The SQLite transaction and worker authentication are implementation
assumptions. TLC does not verify either.

The [Lean observation](../spec/Mochi/BuildCache/Sound.lean) is global. Every
successful fetch from a reachable state agrees with execution at that key.
[Veil](../tools/build/proof/Protocol.lean) proves the relational transition
system refines this reachability predicate. The substrate is Veil
c9e0439e03bba55397980be338b44bcf860fc591 on 4.36.0 in an isolated package.
The observation compiled with both 4.34.1 and 4.37.1. Axiom inspection
reported propext and Quot.sound. See [proof design](../abstractions/ROUND-build.md)
for assumptions and the composition argument.

## Reproduction

Run TLC outside the checkout to keep its state files separate. Copy
Store.tla and Store.cfg there, then run the first command. For Veil, copy
tools/build/proof into a fresh scratch package outside the checkout. Set
ROOT to the absolute path of the checkout and run the remaining commands
inside the scratch package. Mochi itself has no Veil dependency.

```sh
java -Xmx512m -cp "$TLC_JAR" tlc2.TLC -workers 2 Store
lake update
lake build Veil.Core.Tools.ModelChecker.TransitionSystem
mkdir -p Mochi/BuildCache
lean --root="$ROOT/spec" -o Mochi/BuildCache/Sound.olean "$ROOT/spec/Mochi/BuildCache/Sound.lean"
LEAN_PATH=$PWD lake env lean Protocol.lean
```

## Sandbox checks

Run in tools/build. The fleet and benchmark tests require B's modules on
the Python import path. The hook profile is a test fixture. It is exercised
with synthetic hook events using separate temporary HOME and CODEX_HOME.
Separate client checks on the Mac used Claude Code 2.1.358 and Codex 0.180.0,
disposable profiles, a stub Lake and a loopback API fixture. Both denied
lake build and lake env lean, then produced one Stop reminder. Codex skipped
the untrusted profile on the first run. The positive test used invocation-only
trust for the two reviewed commands. During deployment the lead must review
and trust the exact definitions in /hooks. No live profiles were modified.

```sh
python3 test_store.py
python3 test_driver.py leanprover/lean4:v4.34.1 leanprover/lean4:v4.37.1
python3 test_fleet.py leanprover/lean4:v4.34.1
python3 hooks/test_guard.py
python3 test_authority.py ../../spec/.lake/build/bin/mochid
python3 test_cli.py ../../spec/.lake/build/bin/mochi leanprover/lean4:v4.34.1
```

The [Claude Code](https://code.claude.com/docs/en/hooks) and
[Codex](https://developers.openai.com/codex/hooks/) command events accept
explicit PreToolUse denial. Stop checks shell calls recorded in the
session transcript and asks once for a Mochi invocation after a direct
Lake attempt. This guard checks recognizable shell commands. Opaque scripts,
computed commands and transcript format changes can escape static detection.
A later Mochi invocation clears the reminder without attesting build success.

## Measurements on vibux, 2026-12-29

Times are elapsed seconds including graph work, compilation, validation,
transfer and local installation. A cold run used empty private stores and
a fresh output directory. Warm reused both layers with a fresh output tree.
Hosts were shared with other builds. These runs do not measure cross-device
transport or queueing on a deployed fleet.

| Package and change | Driver tested | Cold | Warm | Restored |
| --- | --- | ---: | ---: | ---: |
| Mochi spec 2238, Lean 4.34.1 | Initial Lake batch | 1589.94 | 73.64 | 958/958 |
| Kensa lean-core 658, Lean 4.34.0 | Initial Lake batch | 613.38 | 12.16 | 71/71 |
| Mochi spec 2238, Lean 4.34.1 | Per-module scheduler | 6548.41 | 28.14, 31.90 | 958/958 |
| Kensa lean-core 658, Lean 4.34.0 | Per-module scheduler | 698.75 | 9.54 | 71/71 |

The initial batch measured the store around one Lake invocation before the
per-module dispatcher replaced that prototype. The dispatcher measurements
used two private B worker services on vibux, real Lake builds and an ephemeral
HTTP store. Discovery, capacity and the wire were simulated. Mochi issued 958 cold requests
and Kensa issued 71. Successful warm runs issued zero jobs. Kensa's slowest observed module in
the batch was TestRun at 400 s. Do not infer a fleet speedup from these runs.
The Kensa backends and CLI need checkouts outside the workspace. Only
lean-core was measured. bench.py drives the scheduler in a private workspace.

The first scheduled Mochi warm run failed during a pin request. The discarded
sandbox database was repopulated from the completed cold output tree. All
958 outputs went through the same descriptor construction, validation,
publication and final Lake replay. That setup time is excluded from the two
warm measurements. Both runs used the normal scheduler with the listener
change below. This was a slower cold build than the initial batch. In a
separate one-thread check, building +Mochi.BuildInfo:leanArts with a fresh
Lake configuration took 8.345 and 5.856 seconds. With an existing .lake/config
it took 1.182 and 0.906 seconds. Workers start with fresh configurations.

With 32 simultaneous callbacks and Python 3.13's listen backlog of five,
2 of 1024 pin requests reset. Increasing the backlog to 128 passed three
1024-request trials. This tunes admission capacity only. The checked store
transitions, byte verification and network failure semantics are unchanged.
No retry was added. The burst is part of test_store.py.

The isolated store tests cover a disconnected upload, missing sidecars,
archive corruption, conflicting publications, read-only access, pin retention
across packages and concurrent commits. The CLI test verifies actual requests
on new, refresh, land and removal. Direct worker tests exercise sibling
srcDir and native object output. An undeclared import in a worker setup was rejected before publication.
A changed importer rebuilt exactly itself
and the dependent root. The same test store separated 4.34.1 and 4.37.1.
A three-module library also replayed on 4.29.1.

## Limits before activation

Only use hermetic actions. Lake configuration and macros may read files or
environment outside the action. A private snapshot currently transfers
declared module sources, Lake configuration and files under c/. Packages
that need additional external material, custom targets or dependencies
under .lake/packages still need packaging support and parity tests. The
wire assumes trusted workers. Logs and binary data can contain workspace
paths. Different bytes for one key are an error. Test peak disk usage before
activation. A warm checkout still materializes its Lake outputs on disk.
The profile is an activation boundary pending lead approval. No legacy
operation is retried when a build, store or worker fails.
