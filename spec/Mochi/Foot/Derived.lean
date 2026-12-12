import Mochi.Foot.DerivedRead

/-!
# C27-S4-P2: opRd_eq, ancRd_eq and snapRd_eq

The public reads are in `Mochi.Foot`; their implementation and replay proof
are split into DerivedOps, DerivedSnap and DerivedRead. No existing store
operation or statement is changed.

Shared metadata, built once from compact changes in store order:
* `opTable`: one owner hint per nonempty change, store order, and prepared ops
  of the largest single change (bounds repeated reads of the initial import).
  A failed owner hint falls back to the store order; no monotonic-id premise.
  For many ids from one object, `prepareOpTable obj O c` prepares only that
  object; `prepareOpTable_eq` proves every read remains the original read.
* `ancIndex`: only the persistent change-ancestor sets, folded by `ancStep`.
* `depIndex obj O.order`: dependency lists, with objects discarded as read.

`snapRd obj writers main O A D` is the `Rd.snap` field. Its equations assume
successful load, the final `FState.Inv`, agreeing object/writer/main reads,
and the three metadata builder equations. Ancestors are indexed by CHANGE id.
No invariant of intermediate replay states is assumed (`frozen_load`).

For several snapshots at one key, share `snapMapIndexed ... p`, then look up
the needed change ids. It builds only that key's op cache and graph history;
tree expansion builds a small tree-id index once. `snapMapIndexed_eq`,
`snapMapFast_eq`, `cachedOp_eq` and `snapMapRead_eq` justify these caches against
the reference replay. The reader never constructs the store-wide line env.
-/
