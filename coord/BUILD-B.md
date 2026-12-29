# Build B at 2237

The scheduler consumes A’s ordered graph. A decides validity and pins inputs
inside execute. Placement starts only at worker.build. A cache hit needs no
slot. Only the coordinator can pass a completed result to A for publication.
An expired attempt can leave private bytes. It has no right to publish.

## Protocol checked before implementation

[Dispatch](../tools/build/dispatch/Dispatch.tla) models the diamond 1 → {2,3}
→ 4. Each key has at most one current attempt. A worker slot has at most one
live assignment. Losing an attempt revokes its (key, slot) for the build.
A delayed complete upload may arrive. Publication requires the current
owner and a complete upload. A worker error can terminate the invocation
without publishing. The model explores loss, reassignment and exhaustion.
It abstracts a slot as available until it fails. It assumes A’s atomic store,
complete validation, immutable inputs, deterministic actions and a single
coordinator. No storage or compiler implementation is proved here.

TLC 52a6ba2, OpenJDK 17.0.18, one worker, default deadlock checking.

| Configuration | Generated | Distinct | Depth |
| --- | ---: | ---: | ---: |
| single | 20 | 18 | 13 |
| survivor | 3579 | 1647 | 25 |
| loss | 29275 | 10831 | 26 |

All passed. Exclusive leases, dependency closure, complete unrevoked
publication and no lost update are safety properties. With weak fairness
of progress and finite attempts, every ready key completes or the build
fails explicitly. One compatible reliable slot suffices for success.
Deleting the owner test in Publish violated Complete in five states
(assign 2, upload, lose 2, publish). The store’s pin, GC and publication
internals are A’s separate obligation.

[Lean](../tools/build/dispatch/Dispatch.lean) projects away capacity and
allows even unsolicited staging. Each step preserves the visible map on its
old domain. Every visible entry has a complete unrevoked upload and every
dependency visible. [Veil](../tools/build/dispatch/Verify.lean) lifts this
one law to all reachable states for any graph. Core checked on 4.34.1,
Veil v4.35.0 in an isolated 4.35.0 package. Axioms of publication were
propext, Classical.choice and Quot.sound. This is a model proof. Python
and transport require separate conformance tests.

Run from tools/build/dispatch with TLC_JAR set. Keep the proof package in
scratch so checkout and prefetch do not discover an extra Lean pin.

```sh
for c in single survivor loss; do
  java -cp "$TLC_JAR" tlc2.TLC -workers 1 -config "$c.cfg" Dispatch.tla || exit 1
done
scratch=$(mktemp -d)
cp Dispatch.lean Verify.lean "$scratch/"
cd "$scratch"
printf 'leanprover/lean4:v4.35.0\n' >lean-toolchain
cat >lakefile.toml <<'EOF'
name = "schedulerProof"
[[require]]
name = "veil"
git = "https://github.com/verse-lab/veil"
rev = "317b2a995170521ddc561ed9f64289c5d545be45"
EOF
lake update
lake build Veil.Core.Tools.Synthesizer.Soundness
lake env lean -o Dispatch.olean Dispatch.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean Verify.lean'
```

## Design evidence

* [Build systems à la carte](https://doi.org/10.1145/3236774), §4.
  Separate scheduling from rebuilding. Both run within one invocation.
  Lake 4.34.1 Module.lean builds leanArts before dependent facets.
* [MapReduce](https://www.usenix.org/legacy/publications/library/proceedings/osdi04/tech/full_papers/dean/dean_html/),
  §3.3. Ignore obsolete attempts and keep their outputs private.
* [Monads on higher monoidal categories](https://doi.org/10.1007/s10485-017-9497-8),
  §1.4, PDF p. 4. The useful local law is that independent actions on
  disjoint immutable keys commute. Parallel composition joins disjoint
  output maps. Sequential composition requires visible inputs. Sharing a
  writable Lake root violates disjointness. No general interchange theorem
  is assumed.

## Implementation and evidence

Run `python3 -B -m unittest test_scheduler test_dispatch_store` from tools/build
with A’s driver and store present. Python 3.11 or later is required. The tests
check a parallel diamond, a 70-key queue on one slot, loss after staging,
a delayed reply, partial messages, build failure and resource admission.
The integration case uses A’s Lake graph, real native objects, a sibling
source directory, two worker objects and independent caches backed by a
temporary authority. It controls discovery and placement. A warm replay
must restore both modules without even probing workers.

On aws-dev the first comparison found a 1397-byte trace versus 1394 bytes
in the reference. The package path length affected Lake’s JSON wrapping.
A canonicalized trace and setup JSON. The same byte comparison passed on
the Air, vibux and aws-dev. The final 19-test run on the Air took 9.546 s on 4.34.1, 9.332 s on
4.35.0 and 8.264 s on 4.37.1. On 4.34.1 the same tests took 22.514 s
on vibux and 42.369 s on aws-dev. These times include fixture setup,
reference builds and teardown. They do not measure fleet speed.
Live Dango discovery returned zero targets on 29 December. No worker deployment
or cold fleet timings. Linux x86_64 4.34.1 fingerprints differ on vibux
(bf8039d2) and aws-dev (97af23c5). The installed 4.34.0 on vibux failed
its loader check. Mixing these toolchains would violate the action key.

## Dango handoff

No change to a manifest, service, hook or default is authorized here.
After approval Dango owns the executable, service definition and updates.
Package from tools/build with `python3 dango/package.py OUTPUT ABSOLUTE_TARGET_PYTHON`.
The target interpreter must exist on that platform. On NixOS use the full
store path for Dango to realize and pin. Two packages made from the same
inputs compared equal. A temporary Unix echo socket passed a 65536-character
round trip through the packaged rpc command.

* Package mochi-build-worker probes version and expects mochi-build-worker 1.
  Target the account’s .local/bin/mochi-build-worker. Use a canary and
  restart on update. Deploy the matching unit under dango/ as Dango data.
  The unit needs the account's Elan PATH and MOCHI_BUILD_PROFILE. The JSON
  profile uses A’s url, token file path, cache and budget plus scratch on the
  volume being measured. Use the Dango secret mechanism for credentials.
* Only active managed targets with a recent report (90 seconds), matching
  release digest, healthy service and current process can receive probes.
  One device is the same protocol with one target. Remote calls use
  mosshi-run binary pipes to the same Unix socket client. The coordinator
  needs Dango status access and Mosshi routes. Neither tested Linux account
  had ~/.local/bin/mosshi-run. No alternate transport is configured.
* Default admission reserves 2 GiB memory and 2 GiB scratch per task,
  keeps 2 GiB RAM and the larger of 8 GiB or 5% disk free, and leaves one
  CPU on multicore hosts. Workers recheck local conditions before fetching
  dependencies. Loss of AC or disk headroom aborts running Lake processes.
  Messages are bounded at 128 MiB. All participating accounts, toolchains
  and Lake configurations must be trusted. Private directories isolate
  writes between attempts. They do not sandbox arbitrary code.
