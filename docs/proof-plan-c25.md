# Proof plan C25: stale flags and merges per declaration

C25's done-when: two agents proving different lemmas in one Lean file land
without conflict, and stale flags are per declaration, proved. This builds on
C14 P5 (`docs/proof-plan-c14.md`), which already computes a declaration read
set and reports `decl_stale` beside the path-level flags.

## Where it stands (measured on the 2026-12-09 client)

In a file with `theorem t … sorry` directly followed by `theorem u … sorry`:

| scenario | today |
|---|---|
| a proves `t`, b proves `u`, no `--read` | both clean, but b exits 3: `decl_stale` names `D.u` |
| the same with `--read D.lean` | b is `stale` on `D.lean` and `decl_stale` on `D.u` |
| c and d each add a new lemma just before `end D` | d is `conflicted` on `D.lean` |

So there are three gaps:

1. **`decl_stale` is too coarse at a declaration's edge.** a's edit of `t`
   inserts its new line with `u`'s first line as the down anchor, and
   `touched` counts every anchor, so `u` looks touched. An insert anchored
   *below* on a block's first line, or *above* on its last, lands outside the
   block.
2. **The `stale` flag is per path.** Reading a Lean file makes every landing
   that touched any line of it a stale witness.
3. **New declarations at the same place conflict.** Two inserts after the same
   line are unordered in the graggle, so the file is not clean, although
   either order is a correct Lean file when the two blocks are whole
   declarations that don't use each other.

## Steps

All of the spec, the statements, the proofs and the brute-force checks go in
new files (`spec/Mochi/Decl/`, `tools/decl_*_check.py`). Nothing on the
landing path changes until the engine side is agreed with mochid2 (C25-E),
because C27-M's flags table stores the flags `land` computes.

### P1. Tight edges (gap 1)

**Proved:** `declS1Edge : DeclS1Edge` (`spec/Mochi/Decl/Edge.lean`, standard
axioms only), and `declS1Span_of_edge`: `DeclS1Span` follows from it. Brute
force first (`tools/decl_edge_check.py`, 8 seeds × 100k histories): 0
failures in 1,323,164 untouched cases, 433,443 of which the span rule
rejects. The widened mutants fail 39,529 times (any anchor on either end) and
25,350 times (the wrong side of each end). The proof is `declS1Span`'s, with
`ds_invE` (an insert anchored above on `b` would close a cycle through `b`)
and `alive_H_del` (no zombie on `main`, so the line's own live edge keeps it
alive). What is left for `land` (P2): the same statement over `spanIn` and
the footprint keys.


- `touchedFor a b o`: the span atoms an op touches, as `opAtoms`, except that
  an insert whose down anchor is `a` (the block's first line) or whose up
  anchor is `b` (its last) does not count that anchor.
- `DeclS1Edge`: `DeclS1Span` with this weaker hypothesis. The conclusion is
  the same (`SameBlock`).
- Brute force first: extend `tools/decl_span_check.py` (the generator that
  found the `DeclS1` counterexample) to `tools/decl_edge_check.py`, and count
  the extra cases it accepts, so it is evidence and not vacuous. The check
  must fail if either exception is widened, for example to any anchor on
  `a`.
- Proof: through `declS1Span`'s route (`ds_inv`). The new case is an unseen
  line `n` with `n ⇝ a` (or `b ⇝ n`). It is not between `a` and `b`, because
  the graph is acyclic.

### P2. The stale flag per declaration (gap 2)

- Spec `StaleD S M c`: some landed change unseen by `c` wrote a path `c` read
  that is not a Lean file the provider parses, or `DeclStale` over the
  declaration read set (with P1's edges).
- Through the engine, unchanged: a footprint registry with both path keys and
  edge-tagged atom keys (`("del", x)`, `("up", x)`, `("dn", x)`). A reader of
  span `Y` with ends `a`, `b` reads all three keys of every atom in `Y`,
  except `("dn", a)` and `("up", b)`. Statement `declFlagsD_ok`: the engine's
  flags are `FlagsOK`, and stale iff `StaleD` (as `declFlags_ok`).
- Statements:
  - `staleD_le`: `StaleD → Stale`. It never flags more than today.
  - `staleD_sound`: not `StaleD` → every read non-Lean path has the same
    content on `main` as in `c`'s view (the existing S1), and every read
    declaration is the same block on `main` (`land_decl_same_block` with P1).
- Brute force: `tools/decl_staleD_check.py` over random stores of Lean-shaped
  files, checking both statements against a reference that re-reads `main`.

### P3. New declarations at the same place (gap 3)

- Spec `DeclOrderable`: a file's graggle is not clean only because of
  unordered inserted blocks at one place, each block is one or more whole
  top-level declarations of its author's view, their names are distinct, and
  no block uses a name another defines.
- The merge: order the blocks by landing order, the order a serial landing
  would produce.
- Statements:
  - `declOrder_eq`: the merged file equals the file obtained by landing the
    changes one after another, each rebased on the last.
  - `declOrder_decls`: each declaration has its writer's text, and nothing
    else changes.
- Engine: as with C14 P4 (`p4Rebase`), it happens before the landing. When
  the workspace's inserts fall at a place where `main` has gained orderable
  declarations since the base, `land` re-anchors them after `main`'s blocks
  in the snapshot, so the landing is clean and no file is re-created. This is
  on the landing path, so it waits for C25-E.
- Brute force first: `tools/decl_order_check.py`, with random files of
  declarations and 2–5 agents adding or proving lemmas. `main` must always be
  clean and the declarations must be the union of the agents' declarations.
  The check must fail when two blocks share a name or one uses another.

### P4. Wiring (after C25-E)

- `land` and `resolve` take the stale flag from `declFlagsD` (P2) and run the
  P3 rebase.
- `reportData_spec` is not changed: the engine still sees a change and its
  reads, now with footprint keys. The new theorems are stated beside it.
- The end-to-end check, `tools/agent_workflow_test.sh`, gains the three
  scenarios above. Expected: all clean, exit 0, while the C14 P5 scenario
  (b proves a theorem about `foo`, which a changed) stays `decl-stale`.

## Order

P1 (check, statement, proof), then P2, then P3, each in new files and landed
as it is proved. P4 goes after C25-E is agreed. C15c's (b1) follows C25 if the
lead keeps that order.
