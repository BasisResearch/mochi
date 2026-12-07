# Mochi: a verified source-control monorepo for agents

Status: design draft v3, 2026-11-15. The name is Mochi (chosen 2026-11-15): soft and squishy, because merges never break. Reference checkouts are in `refs/`: `gdm-cv` (DeepMind's code-verification), `con-agua`, `kraken` and `perennial`.

v3 changes:

- Every shipped binary is verified, not just a kernel or a store server.
- The forge is self-hosted, and the GitHub export is unverified.
- The Mac runs native Mach-O binaries, with no VM.
- Crash semantics follow Perennial's crashfs.
- New section 2b: proof-aware version control for Lean.

## 1. Goals, in priority order

The order comes from what Anthropic's Scion post found matters at 30k merges a day ([post](https://www.anthropic.com/research/redesigning-source-control)), then what agents need that humans don't. The PL merge-theory properties come after that. They still matter, but they were designed for humans reading conflict markers.

| # | Goal | Where it comes from |
| --- | --- | --- |
| G1 | **Immutable, content-addressed data.** Any cache anywhere is correct without invalidation or coordination. | Scion |
| G2 | **Cost scales with the change, not the repo.** Commit, rebase, merge, checkout and blame cost O(size of change), up to a log factor. | Scion |
| G3 | **One linearization point.** Main is the only shared mutable state, and landings that touch disjoint data never wait on each other. | Scion ("global state is a looming scaling problem") |
| G4 | **Never silently wrong.** A landed change is the change the agent made, applied to a state it was told about. No lost edits, and no stale reads that go unflagged. | Scion's unstated assumption, and your "silent faults" |
| G5 | **Merges never block.** A conflict is data that gets committed and handed to a resolver, and landing order doesn't matter. | Agents, plus patch theory |
| G6 | **Durable and crash-safe.** An acknowledged write survives a crash at any moment. | Storage |
| G7 | **Derived data is a function of the log.** Blame, history and indexes can be recomputed anywhere and checked. | Scion |
| G8 | **Proof aware.** For Lean projects, main never silently loses a theorem, gains an axiom or `sorry`, or weakens a pinned statement (§2b). | You |
| G9 | **The binary is covered by the proof.** Every binary we ship is verified as machine code on x86-64 Linux, AArch64 Linux and AArch64 macOS, running natively. | You |

## 2. Better than jj

jj is the right user model for agents: the working copy is a commit, conflicts are stored in commits, and an operation log makes everything undoable. What it lacks for agents at scale:

1. **jj has no read sets. We treat a change as a transaction.** An agent's change records what it *read* (files opened, symbols resolved, build-graph inputs), not just what it wrote. Landing does optimistic concurrency control: a change whose read set was overwritten since its base is flagged as *stale* even when the text merges cleanly. This is the "silent fault" a textual merge can't see, the A-renamed-a-function-B-calls case. Theorem G4b: everything on main is equivalent to some serial order of the landed changes, each run on a state that agrees with what it read. That is conflict serializability, the standard database notion. Read sets come for free from the agent's tool log and the FUSE layer (section 6), which sees every `open`.
2. **jj's merge has no proved laws. Ours is proved order-independent and lossless.** jj's conflict algebra (A + B − C) is neat, but the per-file content merge is diff3-like and nothing about it is proved. We prove that the landing order is irrelevant (T2) and that no edit is silently lost (T4).
3. **jj's op log is a local DAG; ours is linearized on the server.** Concurrent jj processes create divergent op heads that get merged after the fact. Ours is one log with one CAS, so there are no "divergent changes".
4. **jj doesn't track provenance; every change carries its own.** Agent id, model, prompt or transcript hash, and the tool calls behind each hunk. Resolution changes record which side they dropped (T5). `blame` can answer "which agent and which instruction produced this line".
5. **jj stops at text. We add footprints before work starts.** An agent declares the paths or symbols it intends to touch. The server predicts conflicts against live workspaces and can suggest splitting work. This is advisory only, so agents never block.
6. **jj sees files. Our merge is structured.** Lean, Rust and Python get Grove-style AST patches, which keep merges parsable (T6), and data files get type-specific merges.
7. **jj runs no checks. Our gate is built in.** Main only advances to states that pass the gate, and the speculative batched queue is proved equivalent to the sequential one (T9).
8. **jj trusts its binary. The core is verified.**

## 2b. Proof aware, for any file kind

Mochi stores arbitrary files. Each **file kind** is a plugin that supplies three things:

1. A patch theory, used for merge. Opaque bytes are the default.
2. An optional *fact extractor*, which computes facts about a tree as derived data (G7), so anyone can recompute and check them.
3. Gate predicates over those facts.

Lean is the first rich kind. Others follow the same interface, for example the tangnano evidence ledger (`docs/ledger/claims.csv`).

### What Mochi knows about a Lean project

- **Facts per declaration, keyed by the hash of the elaborated declaration** rather than its text: its statement (type) hash, its value hash, the declarations it uses, the axioms it depends on (`#print axioms`), and whether it contains `sorryAx`.
- **These come from `lean4export` output, checked by an independent kernel.** con-agua is ideal here: it is the Lean checker verified at x86 in Kraken, built with the same L toolchain Mochi uses. A gate verdict "this theorem is kernel-checked" then rests on a verified binary, not on Lake's word. con-leche and con-ron give diversity.
- **Lake integration:** build outputs (`.olean`, `.ilean`, traces) are derived data addressed by their input hashes. They are built once on vibux and shared by every agent workspace, which is a proper version of Mathlib's `cache get` for the whole monorepo. `lean-toolchain` and `lake-manifest.json` get typed merges, so a toolchain bump is one structured change.

### Extra properties for Lean (P1–P6)

| # | Property |
| --- | --- |
| P1 Statement pinning | A theorem marked *pinned* cannot change its elaborated statement unless the forge records an approval from you. This stops agents weakening a spec to make a proof go through. Pinned statements are the comparator's challenge file, as in GDM's and con-agua's workflow. |
| P2 Axiom conservation | Main's set of (theorem, axioms) only shrinks or stays the same, unless an approved change says otherwise. No silent `sorryAx`, `native_decide` (`Lean.ofReduceBool`) or new `axiom`. |
| P3 No silent loss | A theorem proved on main stays proved, or its removal is an explicit, recorded change. This is T4 at declaration granularity. |
| P4 Proof-irrelevant merge | Two changes that prove the *same pinned statement* differently do not conflict. Both proofs are kernel-checked, and Prop is proof-irrelevant, so the merge keeps either. Conflicts in definitions and statements still matter. Agents racing on the same `sorry` never block one another. |
| P5 Precise read sets | A declaration's read set is the set of declarations its elaborated proof *uses*, including unfoldings. S1 then runs at declaration granularity for free: a change to a definition marks exactly the proofs that depend on it as stale, and only those are rechecked (C1). |
| P6 Obligations as data | A change may land with `sorry`s. Each one is a tracked obligation (statement hash plus context) that the forge queues for prover agents, just like conflicts. Landing the proof closes the obligation. P2 guarantees it can't reach a pinned theorem silently. |

Prior art for declaration-level content addressing: the Unison language (code addressed by the hash of its AST). Mochi differs in addressing the elaborated, kernel-checked declaration, not the syntax tree.

## 3. Theorems

**Agent-first tier (prove these first):**

| # | Statement sketch |
| --- | --- |
| T7 Integrity / G1 | `get (put o) = o`. Objects are immutable. For any cache `c` that only holds values fetched by hash, `c h = some o → store h = some o`. |
| T8 Linearizable main / G3 | Main is a single register updated only by CAS, and its history is a linearizable log. |
| C1 Cost / G2 | Every API operation does at most `k·(|Δ| + depth)·log n` store accesses, counted in the semantics. Cost is part of the spec, as in the tangnano decision to put timing in the core semantics. |
| T4 Conservation / G4a | Every atom inserted or deleted on either side is either applied in the merge or inside a conflict. |
| S1 Serializability / G4b | Main's history is conflict-equivalent to a serial order, each change's read set is consistent with its base, and violations land as `stale` and never silently. |
| T1, T2 Totality and order independence / G5 | Merge is a total pushout with conflicts as values, and every landing order gives isomorphic results. |
| T10 Crash safety / G6 | Argosy-style recovery refinement: after a crash at any point and recovery, the state is a prefix of the acknowledged operations that contains every acknowledged write. |
| D1 Derived determinism / G7 | `derived = f(log)`, so anyone can recompute it and check it. |

**Second tier:** T3 disjoint changes commute, T5 resolution provenance, T6 parsability, T9 gated main and queue refinement, T11 undo, T13 semantic gate, and the proof-aware P1–P6 (§2b). The lens laws for the GitHub mirror (old T12) are now tests, because mogit is unverified.

The PL literature this rests on is unchanged from v1. Mimram & Di Giusto give merge as a pushout with graggles. Mori ASE'25 gives universality (T4). Sousa OOPSLA'18 gives semantic conflict freedom. Grove POPL'25 covers structured merge. Kaki OOPSLA'19 and Soundarapandian PLDI'22 cover MRDTs. Ramsey & Csirmaz give the filesystem algebra, Foster et al. give lenses, and Argosy gives recovery refinement. What changes for agents: S1 and C1 are new and come first, and conflicts no longer need to be readable by a human, only by a resolver agent.

## 4. What is verified: every binary we ship

Every binary is verified as a whole, not just a kernel inside it:

- `mochid`: the server, including the forge.
- `mochi`: the CLI.
- `mochi-fuse`: the workspace filesystem.

Each theorem is about the ELF or Mach-O as built, the way GDM's `ElfCorrect` is. The trusted base per binary is the ISA semantics, the OS model (the syscall model on Linux, libSystem contracts on macOS, see §7), the loader model, the Lean kernel and the theorem statements.

What this rests on, from `refs/`:

- **GDM's `arm64-semantics`**: static-ELF process loading and 31 Linux syscalls, each audited against linux-7.3 and differentially tested against qemu. It also has verified musl (`mallocng`, the memory and string functions), Rust `std::io`/`std::fs` blocks and hashbrown. Specs are separation logic quantified over every linker placement. Calls to external functions are *hooks* with contracts, which is how we handle libSystem on the Mac.
- **The 90-syscall RISC-V Lean Linux process model**: the Lean port of Theorem Labs' Rocq `rocq-linux-process-semantics`, as `yihuang/` and `mmsqe/lean-linux-process-semantics`. Its syscall specs are a second source to cross-check ours. Oath Technologies (Mike Dodds) is doing agent containment "down to Linux kernel isolation primitives", but I could not find a public Oath syscall model. **Ask Mike** whether their Linux semantics is shareable; it would be the natural source for the syscalls we add.

**Not verified, by choice:** **mogit**, the git porcelain (command `mogi`; 模擬 means "imitation"), a separate client that mirrors projects to GitHub and lets plain git tools clone them (`mogi clone`, `mogi push`, `mogi import`). A bug there can only produce a wrong mirror, never touch the store. The lens laws become tests.

**Networking:** the verified binaries speak a plain framed protocol over TCP on the tailnet, and WireGuard (tailscaled) provides encryption, so there is no TLS in the verified code. We add `socket`, `bind`, `listen`, `accept4`, `recvfrom`, `sendto` and `shutdown` to the syscall model. Event loops use `ppoll`, which is already modelled. Each binary is single-threaded, matching the semantics' scope.

### Crash semantics (G6, T10)

- **The structure comes from Perennial's crashfs** (`refs/perennial`, Perennial ported to Lean on iris-lean). crashfs is an `ExtSemantics` with a step relation and a `crash` relation, plus `goose_crash_adequacy`: a program proved with ordinary WP specs is safe over any number of crashes and restarts. We reuse that pattern: a crash relation on the OS model plus a crash-adequacy theorem. Recovery proofs then stay ordinary WP proofs over the binary.
- **The model can't be crashfs's.** crashfs is explicitly "a toy, not a sound model of a Linux filesystem": whole-file atomic durable writes, and crashes that change nothing. Ours separates each file into *durable* and *volatile* bytes:
  - `write` changes only volatile bytes.
  - `fsync(fd)` makes that file durable.
  - `rename` is atomic but durable only after `fsync` on the directory.
  - A crash nondeterministically keeps any prefix-consistent mix of each file's unsynced writes.

  That follows the ext4 `data=ordered` and btrfs models in Bornholt et al.'s Ferrite (ASPLOS'16) and FSCQ. On macOS, `fsync` is *not* a durability barrier: only `fcntl(F_FULLFSYNC)` is, and the model says so.
- The store is a WAL. Append records with checksums, `fsync`, then CAS main in the log. Recovery scans to the last valid record. This is the standard shape, and the crash-adequacy proof is about recovery.

### Hashing

- HACL\* is verified in F\*, not Lean, and GDM *hooked* (assumed) their crypto.
- Both ISA semantics model the SHA instructions (`sha256h`/`sha1c` in GDM's, `sha256rnds2` in Kraken), and LNSym already proved AWS-LC SHA-512 AArch64 in Lean.
- **Plan:** a Lean FIPS 180-4 spec, with SHA-256 written in L and proved through the backends. Mochi's object hash is SHA-256. The unverified mogit computes SHA-1 for git, so no SHA-1 proof is needed.

### Syscalls to add on Linux

These follow GDM's process (audit against linux-7.3, then qemu-differential tests): `fsync`, `fdatasync`, `renameat2`, `unlinkat`, `mkdirat`, `getdents64`, `pwrite64`, `ftruncate`, the socket calls above, and the `/dev/fuse` read/write protocol for `mochi-fuse`.

## 5. Code generation: L as the IR, three verified targets

con-agua already has:

- **L**: first-order, 64-bit words, fixed arrays, structured control flow, no pointers and no allocation. Its semantics is an executable Lean function that `vcgen` steps through.
- **`compile_correct`**: L → Kraken x64, a forward simulation proved *once* for every well-formed program, and used for an 1,800-function program in con-agua.

The proof stack becomes:

```
Lean spec (§3)                               theorems T*, S1, C1
   ⇑ refinement, per function (con-agua's three-layer method)
L programs: mochid, mochi, mochi-fuse
   ⇓ compile_correct     (exists)  x86-64 Linux ELF       Kraken x64      → vibux
   ⇓ compile_correct_a64 (NEW)     AArch64 Linux ELF      GDM semantics   → Linux arm64, Asahi
   ⇓ compile_correct_mac (NEW)     AArch64 Mach-O, Apple ABI, libSystem hooks → macOS
```

The one program proof is reused by every backend. Our fork of L adds:

1. A `syscall`/`extern` statement. Each backend gives it meaning: Linux syscall models for ELF, libSystem hook contracts for Mach-O.
2. AArch64 code generation with an Apple ABI variant: x18 is reserved, variadic arguments go on the stack, and calls go through stubs into `libSystem.dylib`.
3. Arena-style persistent structures. con-agua's handles and tiers already fit the object index and WAL.

Because the backends are placement-generic (Kraken verifies above the assembler; GDM quantifies over linker placements), the linker is trusted only for what `check-asm`-style disassembly comparison can't cover.

## 6. Agents, workspaces, and the forge

- **Server.** One `mochid` on vibux, the always-on hub that vibux-sync already uses. Clients connect over Tailscale.
- **Workspace = change.** Writes are auto-snapshotted. On Linux, `mochi-fuse` serves `/mochi/main`, `/mochi/ws/<name>` and `/mochi/@<change>`, and records every `open` into the change's *read set*, which feeds S1.
- **Landing.** The server rebases (always succeeds), runs the S1 check and the gate, then CASes main. Conflicted or stale changes land as data for a resolver agent.
- **The forge is part of `mochid`.** It is a self-hosted, native code-review surface, our Antique: changes, stacks, conflicts, stale flags, provenance per hunk, op-log history, gate results, and agent discussion. It is served as HTTP over the tailnet by the verified binary. The browser UI is untrusted and only renders. Every state change goes through the same verified API, so a review approval is a typed fact the gate can require ("approved by Kiran or by a reviewer agent with a passing check"). Scion's Antique supports semantic constraints on approvals in the same way.
- **GitHub** is a one-way, unverified mirror per project, for publishing only.
- **First users:** the vibux-sync trees (org, `.emacs.d`, skills).

## 7. Bare metal on the Mac (no VM)

The Mac runs native AArch64 Mach-O binaries. What that requires:

- **The OS boundary is libSystem, not syscalls.** macOS has no stable syscall ABI, and static linking is not supported; every binary calls into `libSystem.dylib`. So the Mac theorem is stated against *contracts* for the libSystem functions we call (`open`, `read`, `write`, `fcntl(F_FULLFSYNC)`, `rename`, `kqueue`/`poll`, sockets), written as GDM-style hooks. XNU and libSystem are trusted, just as Linux is trusted on vibux. To validate the contracts, we differentially test them on the Mac against the Linux model, flagging places where they deliberately differ.
- **A Mach-O loader model** (new trusted code, the counterpart of GDM's ELF `Process/`). It covers segments, chained fixups, and dyld binding of our libSystem imports. It is kept small because we import nothing else.
- **Filesystem.** macFUSE needs a kext, and FSKit wants an app extension. Workspaces on the Mac are therefore *materialized* as APFS `clonefile` copies (copy-on-write, instant). Read sets come from the agent's tool log, plus a verified `mochi` wrapper that agents use for file access, instead of FUSE.
- **Alternative: Asahi Linux** on M1/M2 Macs runs the Linux arm64 ELF bare metal with GDM's semantics unchanged. That doesn't help a Mac that needs to stay on macOS.

## 8. Milestones

| M | Deliverable | Exit test |
| --- | --- | --- |
| M0 | Lean spec: objects, store, CAS log, cost model, read sets, line-graggle merge, OS/crash model interface; T7, T8, C1, S1, T1, T2, T4 proved | `lake build`; statement file reviewed by you and pinned for the comparator |
| M1 | Executable spec as a reference server + CLI + FUSE (unverified), forge UI v0, mogit, Lean fact extractor (lean4export + con-agua) with P1–P3 gates | Differential tests against git, jj and pijul on replayed history; S1 catches seeded rename/call races; 50 agent workspaces |
| M2 | Import all repos; agents and the vibux-sync trees on mochi; shared Lake build cache; P4–P6 | Round trip of every repo through mogit |
| M3 | Fork L (`extern`, arenas); `mochid`/`mochi`/`mochi-fuse` written in L, refining the M1 spec | L↔spec refinement for every function |
| M4 | x86-64: `compile_correct` + Kraken; Linux syscall additions; Ferrite-style crash model + Perennial-style crash adequacy; T10 | Proved `mochid` on vibux, then crash-injection runs agreeing with the model |
| M5 | `compile_correct_a64` against GDM semantics | The same binaries proved for Linux arm64 |
| M6 | Mach-O loader model, libSystem contracts, `compile_correct_mac` | Proved `mochi` and `mochid` running natively on the Mac |
| M7 | SHA-256 in L, structured merge (T6), semantic gate (T13) | |

M0–M2 give a usable system tested against the spec. M3–M6 are the agent proof campaign, with one vibux termling per track and a handoff doc each, as in tangnano.

## 9. Open decisions

1. **L fork** (recommended) or Rust per-binary proofs. Rust has no x86 or Mach-O route today.
2. **Read-set granularity for S1:** files first, symbols later.
3. **Server on vibux** (recommended).
4. **Scope of "all projects"**, including Basis repos; this decides whether the core needs per-directory ACLs.
5. **Oath:** ask Mike Dodds whether their Linux semantics is available, so we can align our added syscalls with it.
