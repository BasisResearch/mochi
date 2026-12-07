# M1: implementation built from the spec (Kiran, 2026-11-28)

Scope as Kiran clarified it. There is **no unverified implementation**. Every executable piece is Lean code proved to refine the spec, and the binary proofs (L → Kraken x86 / GDM AArch64) follow later on the same code.

1. **Core implementation.**
   - Object store and WAL.
   - Incremental graggles (`Lines.Incr`) and trees.
   - Landing, with its stale and conflict flags.
   - Each module is executable Lean with a refinement theorem to `Spec/` (`Store/Snapshot.lean` is the template).
2. **mogi, verified.** This reverses the 2026-11-15 decision that the git exporter would be unverified.
   - git object encoding/decoding and import of git history into Mochi changes.
   - Export as a lens: GetPut/PutGet proved, not tested.
   - SHA-1 and SHA-256 against a Lean FIPS 180-4 spec.
3. **Import** of every repo in `~/Documents/code` (and vibux, aws-dev), with a theorem that an imported history's view at every commit equals git's tree at that commit.
4. **Forge UI optimised for agents.** API first; the UI is a client.
   - Changes, conflicts, stale flags, per-hunk provenance, obligations (`sorry`s) and proof facts as typed queries.
5. **Code search beyond the filesystem.** Search over the change graph and derived facts, not paths:
   - declarations and their uses;
   - which change, agent or prompt produced a line;
   - what a proof depends on;
   - what changed between two states of a declaration.

   Index = derived data (G7), so `index = f(log)` is a theorem and any agent can recompute and check it.

Order: 1, then 2 and 3 together, then 4 and 5.

## Round 1 tasks (one termling and worktree each)

Rules for every task:
- The rules in `proof-plan-lines.md` apply: brute force first, no `sorry`, `axiom` or `native_decide`, never weaken a statement silently.
- Every executable function is either the spec itself or proved equal or refining to it.
- **I/O is not yet verifiable.** There is no syscall or crash model until M4/T10. Keep the shell that reads and writes files and sockets as thin as possible, list every function in it in `docs/TCB.md`, and give it no logic. That shell is the only unverified code, and it is temporary: the L/syscall work replaces it. Anything with logic (encoding, parsing, merging, flags, indexes) lives in the proved core.

- **m1-core (`spec/Mochi/Impl/`).**
  - The content-addressed object store and the changeset log as pure data structures (`Hash → Obj` map, append-only log, byte encodings with `decode ∘ encode = id`).
  - The snapshot store over Track 1's incremental `G`. Re-prove `head_eq_content` for it, and state G2 cost inside the store.
  - Trees as a Level A `Kind` with `Merge`, so whole repositories (trees plus line files) refine `Repo.content`.
  - A `lean_exe mochi` with `init`, `snapshot <dir>`, `log`, `show` and `merge`, built over the proved core with the thin I/O shell.
- **m1-land (`spec/Mochi/Impl/Landing.lean`).**
  - The executable landing engine: CAS main, stale detection (S1) recorded as `Flag` data in the log, conflict flags, the op log with undo (T11), and gates.
  - Prove it refines `Spec/Landing.lean`. Prove the P2 and P3 invariants (axiom conservation, no silent loss) like `pinned_invariant`.
- **m1-mogi (`spec/Mochi/Git/`).**
  - git object encoding and decoding (blob, tree, commit, tag; loose-object zlib framing can stay in the shell), with round-trip theorems.
  - A Lean spec of FIPS 180-4 for SHA-1 and SHA-256, plus a fast executable implementation proved equal to it, checked against the NIST test vectors.
  - The git tree → Mochi tree mapping, and a theorem that importing a commit gives a Mochi tree whose export is that commit's tree (the PutGet half of the lens).
  - A `lean_exe mogi` with `mogi import <git-dir>`.
