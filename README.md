<p align="center"><img width="30%" src="assets/mochi-logo.svg" alt="Mochi logo" /></p>
<h1 align="center">Mochi: Verified Version Control for Agents</h1>

Version control systems are the foundation of collaborative software development. As coding agents take on more of that development, a single repository can have many agents editing it in parallel, each landing its changes into the shared main branch without waiting for a reviewer. Merging concurrent changes correctly is difficult to design, and even more difficult to verify.

Mochi is a version control system designed for this workload and verified in Lean. Its merges are proved to keep every edit, either applied or recorded as a conflict. When a change lands on files that another change has modified since the agent read them, Mochi flags the landing as stale. After a crash, Mochi's store recovers every write it reported as complete. The implementation is Lean code proved to refine Mochi's specification. The parts that remain unverified, a shell that performs file and process input and output and makes a few small decisions, are listed in [`docs/TCB.md`](docs/TCB.md).

Install the client: `curl -fsSL https://mochi.kirancodes.me/dl/install.sh | sh`. It installs to `~/.local/bin/mochi` on Linux or macOS; if the published binary cannot run, the native fallback needs Lean (`lake`) and a C compiler.

## What is proved

Every theorem below is checked by Lean's kernel with only the standard axioms (`propext`, `Quot.sound`, `Classical.choice`), and with no `sorry`. Each was brute-force tested in Python before it was proved (the testers are in `tools/`), except the SHA proofs, which come from [lean4-hash](https://github.com/pure-algebra/lean4-hash).

| Property | Theorem | Where |
|---|---|---|
| Line merges are exactly Pijul's graphs ("graggles"): clean iff no deletion conflict and every serial explanation gives the same file | `graggle_iff_spec` | `spec/Mochi/Lines` |
| Applying changes in any causal order gives the same graph, and the latest change can be undone exactly | `commute`, `unrecord` | `spec/Mochi/Lines/Incremental.lean` |
| Files, directories, renames and moves, with Pijul's name conflicts | `tree_iff_spec` | `spec/Mochi/Tree` |
| Merge is a pushout (Mimram and Di Giusto), and stored snapshots equal the specification's content | `union_isPushout`, `head_eq_content` | `spec/Mochi/Store` |
| A change that is not flagged stale ran on the state it read; landing costs the change, not the history | `serializable`, `land_cost` | `spec/Mochi/Spec`, `spec/Mochi/Impl` |
| After any crash and recovery, every acknowledged write survives, and recoveries agree, on ext4 and on macOS | `t10`, `t10_stable` | `spec/Mochi/Crash`, `spec/Mochi/Swap` |
| Git round trip: exporting an imported tree gives back git's hash and objects; SHA-1 and SHA-256 equal FIPS 180-4 | `put_get`, `sha1_spec`, `sha256_spec` | `spec/Mochi/Git` |
| The search index is a function of the log, so any agent can recompute it | `index_eq_f_log` | `spec/Mochi/Search` |

The fast executable paths (byte arrays, hash maps, checkpoints) each have a refinement theorem back to the reference implementation. The properties above therefore hold for the binary you run, assuming the shell listed in `docs/TCB.md`, the Lean compiler and its runtime.

## Building

Mochi needs Lean (via [elan](https://github.com/leanprover/elan)) and a C compiler. The toolchain is pinned in `spec/lean-toolchain`.

```
cd spec
lake build              # every definition and proof
lake build mochi mogi   # the two binaries
```

The binaries land in `spec/.lake/build/bin/`. A full build takes about three minutes on a 16-core machine. [`docs/linux.md`](docs/linux.md) has a scripted build for a fresh Ubuntu machine.

The compiled mmap proof gate runs with `bash machine/kraken/check.sh`, using its own
pinned Lean toolchain and vendored Kraken model. It checks the completed machine
proofs, their axioms, and the compiler output against Lean byte constants and
objdump. From `spec/`, `lake script run kraken-check` runs the gate against
`.lake/build/bin/mochid`. Pass an ELF path to that script to check a different
linked artifact. Current coverage and assumptions are in `machine/kraken/README.md` and `docs/TCB.md`.

Keep repositories on ext4 (Linux) or APFS (macOS). The crash proofs assume those file systems' `fsync` behaviour, and a tmpfs does not provide it.

## Using it

Each agent works in its own workspace and lands into `main` when it is done. A landing is never refused. Concurrent landings take turns on a short per-command lock, which is released before the agent's next turn.

```
mochi init
mochi workspace new alice --base head
# ... alice edits ws/alice ...
mochi diff alice                           # hunks against alice's base, without changing files
mochi land --intent "add parser" alice      # lands, and reports stale and conflict flags
mochi conflicts --json                      # open conflicts and flagged landings
mochi resolve L5 --workspace bob            # a resolver hands back a fix
```

These agent commands are non-interactive, take `--json`, and have stable exit codes. Landings, conflicts, flags and resolutions are appended to `.mochi/events.jsonl`. [`docs/agent-workflow.md`](docs/agent-workflow.md) has the full reference.

`mogi` moves history between git and Mochi:

```
mogi import --history --mochi path/to/git-repo   # git history into a Mochi repository
mogi export path/to/git-repo --branch main      # Mochi's main as a git commit
```

`mochi search` answers questions about declarations and history: which change and agent wrote a line and with what stated intent, what a proof depends on, and which `sorry`s are still open. `mochi forge` is Mochi's query interface for tools and dashboards, and returns changes, files, conflicts, blame, a directory's entries, a path's history, what one change edited, and search, as JSON. `tools/forge_site.py` turns those answers into a static forge site — a project list and a GitHub-style page per project — which is what [mochi.kirancodes.me](https://mochi.kirancodes.me) serves.

## Project structure

```
.
|-- spec/            Lean: specification, implementation and proofs
|   |-- Mochi/
|   |-- c/           the C shim for fsync and truncate
|   `-- lakefile.lean
|-- docs/            design, plans, proof plans, trusted base
|-- tools/           brute-force testers, sweeps, experiment harness
|-- viewer/          static forge viewer (one page, every view a forge answer)
|-- assets/          logo, and its line-art version for the forge header
`-- coord/           the project board (one file per item, `coord/tasks/<ID>.json`) and its dashboard
```

| Directory | Description |
|---|---|
| `Spec` | the top-level meaning: a repository is a set of changes, and `main` is a log updated by compare-and-swap |
| `Lines`, `Tree` | merge for text files and for the directory tree, proved equal to serial specifications |
| `Store` | snapshots, pushouts and the store refinement |
| `Impl` | the executable core: object store, change log, landing engine, the `mochi` CLI and its fast paths |
| `Crash`, `Swap` | the file system model with crashes and failing system calls, and the recovery protocols |
| `Git` | `mogi`: git objects, SHA-1/SHA-256, import and export |
| `Search`, `Forge` | the search index and the forge's typed queries |
| `Shell` | read-set capture hooks |

## Status

Mochi is a research prototype. The core, the landing engine, crash recovery, git interop, search and the forge's queries are proved. Next up:

- merges that ignore which proof of a lemma two agents found;
- read sets at the level of Lean declarations;
- Lean facts (statements, dependencies, axioms) taken from Lean's elaborator inside Mochi;
- proofs about the compiled binaries themselves, for x86 and Arm.

We are also measuring whether Mochi helps agents in practice. [`docs/experiment-plan.md`](docs/experiment-plan.md) has the preregistered experiment against git and jj, and live progress is at [mochi.kirancodes.me](https://mochi.kirancodes.me).

## Licence

Apache-2.0. The SHA implementations under `spec/Mochi/Git/Hash` are adapted from other projects under their own licences; see the `NOTICE` there.
