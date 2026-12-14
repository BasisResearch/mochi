import Mochi.Foot.CompactDisk

/-!
# C31-G7-ready: the mapped reader's disk reads, built once

`compactDiskData` binds the disk reads, shadows that name while it packs the op
table, and then writes `(diskReadsFrom D get).op` to stamp the packed index --
building the reads a **second** time. `diskReadsFrom` is not cheap: it runs
`opTableScan`, `ancIndexScan`, `depIndex` and `hashSet` over the whole store, so
on the Cove copy the second call is another four whole-store scans, inside the
window between the reader being constructed and the daemon listening.

`compactDiskDataOnce` keeps the first reader's op table for the stamp. It is the
same value (`compactDiskDataOnce_eq`, by `rfl`: the shadowed call is the same
closed term), and the `@[csimp]` below makes compiled code use it everywhere, so
no caller changes and `compactDiskData_eq`'s statement is untouched.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

/-- `compactDiskData` with the disk reads built once. -/
@[noinline] def compactDiskDataOnce (D : RdTables) : CompactDiskData :=
  let get := changeAtMS D.objects D.index
  let R := diskReadsFrom D get
  let order := R.storeOrder.toList
  let keys := makeKeys get order
  let index := makePacked get order R.nextId
  let stamp := packedStamp R.op index
  let R := {R with op := packedOp R.op index}
  ⟨compactHeadTagged R (readKeysCache get keys) stamp, keys, index.rows.size⟩

theorem compactDiskDataOnce_eq : @compactDiskDataOnce = @compactDiskData := by
  funext D
  rfl

/-- Compile `compactDiskData` with the reader built once. -/
@[csimp] theorem compactDiskData_eq_once : @compactDiskData = @compactDiskDataOnce :=
  compactDiskDataOnce_eq.symm

#print axioms compactDiskDataOnce_eq
#print axioms compactDiskData_eq_once

end Mochi.Foot
