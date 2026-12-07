<p align="center"><img width="30%" src="assets/mochi-logo.svg" alt="Mochi logo" /></p>
<h1 align="center">Mochi: Verified Version Control for Agents</h1>

Version control systems sit at the centre of every software project. Coding agents now use them at a scale they were never designed for, with dozens of agents editing one repository in parallel and landing changes every few minutes. Merging this work safely is difficult to get right, and even more difficult to check when nobody reads the merges.

Mochi is a version control system for this setting, implemented and verified in Lean. Its merges never silently drop an edit, its landings flag any change built on code that has since moved, and its store recovers every acknowledged write after a crash. Each of these guarantees is a theorem about the code that runs. The executable is the verified Lean code itself, and the only unverified part is a thin layer of file input and output, listed in [`docs/TCB.md`](docs/TCB.md).

## What is proved

Every theorem below is checked by Lean's kernel with only the standard axioms (`propext`, `Quot.sound`, `Classical.choice`), and with no `sorry`. Each was brute-force tested in Python before it was proved; the testers are in `tools/`.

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

The fast executable paths (byte arrays, hash maps, checkpoints) each come with a refinement theorem back to the reference implementation, so every property above holds for the binary you run, up to the shell in `docs/TCB.md`, the Lean compiler and its runtime.

## Building

Mochi needs Lean (via [elan](https://github.com/leanprover/elan)) and a C compiler. The toolchain is pinned in `spec/lean-toolchain`.

```
cd spec
lake build              # every definition and proof
lake build mochi mogi   # the two binaries
```

The binaries land in `spec/.lake/build/bin/`. A full build takes about three minutes on a 16-core machine. [`docs/linux.md`](docs/linux.md) has a scripted build for a fresh Ubuntu machine.

Keep repositories on ext4 (Linux) or APFS (macOS). The crash proofs assume those file systems' `fsync` behaviour, and a tmpfs does not provide it.

## Using it

Each agent gets its own workspace and lands into `main` when it is done. Landing never blocks, and no lock is held across an agent's turn.

```
mochi init
mochi workspace new alice --base head
# ... alice edits ws/alice ...
mochi land --intent "add parser" alice      # never blocks; reports stale and conflict flags
mochi conflicts --json                      # open conflicts and flagged landings
mochi resolve L5 --workspace bob            # a resolver hands back a fix
```

Every command is non-interactive, takes `--json`, and has stable exit codes. Landings, conflicts, flags and resolutions are appended to `.mochi/events.jsonl`. [`docs/agent-workflow.md`](docs/agent-workflow.md) has the full reference.

`mogi` moves history between git and Mochi:

```
mogi import path/to/git-repo --history      # git history into Mochi
mogi export path/to/git-repo --branch main  # Mochi's main as a git commit
```

`mochi search` answers questions about code rather than files: who wrote a line and from which prompt, what a proof depends on, and which `sorry`s are still open. `mochi forge` answers the same questions as JSON for tools and dashboards.

## Project structure

```
.
|-- spec/            Lean: specification, implementation and proofs
|   |-- Mochi/
|   |-- c/           the C shim for fsync and rename
|   `-- lakefile.lean
|-- docs/            design, plans, proof plans, trusted base
|-- tools/           brute-force testers, sweeps, experiment harness
|-- viewer/          static forge viewer
`-- coord/           the project board and its dashboard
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
