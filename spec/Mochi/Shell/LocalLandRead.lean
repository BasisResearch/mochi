import Mochi.Shell.FootRead
import Mochi.Foot.CompactDisk
import Mochi.Foot.SnapshotKeys
import Mochi.Foot.IndexedPlan
import Mochi.Foot.ReaderIxFuse

/-! Build the same compact reader with one fused pass over the change metadata.
The local client shares it between cold-table construction and land planning. -/
namespace Mochi.Foot.LocalLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Disk

@[noinline] def fusedData (D : RdTables) (tm : Option Mmap) : PreparedCompact :=
  let get := changeAtMS D.objects D.index
  let tabs := fuseTabs get D.small.storeOrder.toList D.small.nextId
  let deps := depIndex get tabs.op.order
  preparedRunDataWith D tm tabs.op tabs.anc deps tabs.keyCache tabs.cols

theorem fusedData_eq (D : RdTables) (tm : Option Mmap) :
    fusedData D tm = preparedCompactData D tm := by
  dsimp only [fusedData]
  rw [preparedRunDataWith_eq D tm
    (fuseTabs_op _ _ D.small.nextId) (fuseTabs_anc _ _ D.small.nextId) rfl
    (fuseTabs_keys _ _ D.small.nextId) (fuseTabs_cols _ _ D.small.nextId)]
  exact preparedRunData_eq D tm

theorem compactStore_eq {D : RdTables} {tm : Option Mmap} {ob lb : ByteArray}
    {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (hD : D.Written ob lb) (hT : TextIndexWritten D tm) :
    preparedCompact D tm = clientStoreTexts D tm := by
  rw [preparedCompact_eq hl I hD, preparedStoreText_eq, preparedStoreCached_eq,
    preparedStore_eq hl I hD hT, clientStoreTexts_eq D tm hT]
  rfl

#print axioms fusedData_eq
#print axioms compactStore_eq
end Mochi.Foot.LocalLand
