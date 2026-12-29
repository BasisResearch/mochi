# Mochi build interface v1

A owns the key, Lake replay, artifact validation and store. B owns placement,
worker isolation, scheduling and transport. C owns profiling. No deployment
until approved. Development workspace on vibux in ~/build-a-astra/ws/build-a-astra.

## Scheduler boundary

Python 3 module tools/build/scheduler.py exports run(actions, execute).
actions is a list of dicts in topological order, with id (package-relative
source path), deps (list of ids), target (Lake target), root (absolute package
directory), toolchain (SHA-256 identity), platform (string). For each ready action
call execute(action, worker) exactly once, after successful deps. Worker provides
worker.build(root, targets, options) running Lake against the supplied snapshot,
returning only after its outputs are installed or raising on failure. targets
and options are lists of strings. Parallel callbacks must isolate writes.
Propagate errors. No alternate path on worker or store failure. A resolves hits
and computes final keys inside execute after dependency outputs exist.
A batched callback may receive a topologically ordered list as its first argument.
Do not allocate workers for hits if placement can be deferred to worker.build.

## Identity and transport

SHA-256 of canonical UTF-8 JSON (sorted object keys, compact separators,
ensure_ascii=True, no floats). Descriptor fields v (1), source (path),
sha256 (file), deps (ordered pairs of dependency key and digest of its output
manifest), toolchain (digest covering lean-toolchain, resolved Lean and Lake),
config (digest covering Lake files, manifest, native inputs and package options),
options (ordered strings) and platform. Recursion includes the import closure.
Treat keys as opaque. Output paths are relative to .lake/build. Preserve
Lake traces, sidecars and split artifacts together. Lake checks its own traces.
Never trust a sidecar as evidence of byte integrity across machines.

A supplies Store.fetch(key, workspace) returning a validated path-to-bytes map
or None for absence, and Store.publish(descriptor, files, workspace) returning
the key. Workspace identities are machine and checkout specific. The same
transaction pins a hit or publication. Evict only unpinned entries. Immutable
publication follows verification. A partial upload cannot serve a hit.
Single authority on vibux. Local storage memoizes checked bytes. Independently
trusted workers and reproducible actions are explicit assumptions.

## Protocol gate

Before implementing concurrency, check atomic publish, fetch, pin and GC with
TLC and report the result. Use Veil for inductive safety and a global Lean
refinement for key soundness. Distinguish hash integrity from provenance.

## B handoff

Use B's transfer.py for input capture and staged returns. A calls
worker.build(str(root), ["+" + module + ":leanArts"], options) on a miss
with action["store"], action["key"] and action["descriptor"] populated.
deps in a descriptor are ordered triples [module,key,digest] for the closure.
The digest covers the compressed manifest and bytes. records[key] is
(descriptor, digest). driver.toolchain(root) and platform.system() + "-" +
platform.machine() are authoritative. The coordinator validates returned
files before publication. Lake query supplies :modules, :lean and :transImports.
Lake's final target invocation handles linking. For native work B should accept
the descriptor's facet ("leanArts" or "o") and support sibling source roots
in a private workspace, e.g. Kensa lean-core uses ../Kensa and ../lean-x64.
Never allow .. above the private workspace.

## Integrated v1

A verified the graph before dispatch on Mochi 2237. Lake reported 958 modules.
All edges point to earlier modules and all source paths are unique. There is
no dependency scanner. Requests for the default libraries come from the
evaluated Lake configuration via translate-config, then JSON query resolves
module roots and paths. Query and the final build use the same options.
For Kensa Core 658, every one of the 71 observed setup files agreed with the
queried source path and import closure. Native requests carry facet o.
Dependency records are sorted by module name. The descriptor contains v,
module, source, sha256, deps, toolchain, config, env, options, platform and
facet. The digest in each dependency triple hashes the whole transferred
bundle, including its manifest. The key excludes the current action's outputs.

On an index hit the authority pins and supplies the expected digest. A local
copy is eligible only under that digest. Missing bytes flow from the same
authority. Network errors abort this build. Clients check the archive boundary,
per-file SHA-256, module-relative paths, mandatory artifacts and agreement with
Lake's trace sidecars. Normalizing package paths and JSON whitespace in
.trace and .setup.json makes transport insensitive to the worker directory
length. Never rewrite binary outputs. Lake remains the authority for replay.
In particular, Lake's depHash and .hash files are useful for checking replay,
but a copied .hash file cannot attest the adjacent bytes.

## Service and activation

mochid build-store runs the authority on loopback. Route through the approved
authenticated Mochi HTTPS service on vibux only after review. A managed
MOCHI_BUILD_PROFILE names an absolute JSON file beside the trusted driver and
store. Production needs B's scheduler and worker bundle. No file from a
newly checked out workspace supplies driver code. No live routing, installation,
profile change or service start is part of this landing.

| Profile | Required fields |
| --- | --- |
| Authority | database, budget in bytes, port, token and reader file paths |
| Coordinator | url, token file path, cache database path, budget in bytes |
| Worker | url, read-only token file path, cache, budget and scratch directory |

Use distinct random secrets of at least 32 characters. Only the coordinator
can publish. SQLite commits a verified complete entry and its pin in one write
transaction. A competing producer with different bytes is rejected. Readers
see a snapshot. Deleting an unpinned entry reclaims its entire bundle.
After a successful build retain just that package's selected keys. Workspace
removal releases the checkout's pins across all packages. Pins take precedence
over the payload budget. SQLite metadata and transient journal space are extra.
An orphaned workspace needs release, e.g. after deletion outside Mochi.

Workspace new, refresh and land prefetch after the writer lock is released.
They populate the machine layer without evaluating a checked-out lakefile.
Build performs its full checks independently. A prefetch error is reported
without changing a completed landing's verdict. Activation refuses legacy
build-cache commands. The predeployment client is still needed by the live
fill service until its coordinated cutover.
