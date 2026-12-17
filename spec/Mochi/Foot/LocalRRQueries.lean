import Mochi.Foot.LocalLandQueries
import Mochi.Foot.TreeQuerySnapshots
import Mochi.Foot.LocalLandDeps
import Mochi.Foot.TreeQueryRecent
import Mochi.Foot.ColdKeysTasks
import Mochi.Foot.TreeQueryDenseLines

/-! Shared preparation for P7's local refresh/resolve consumers. The exact
source remains available for admission and the existing agreement contracts;
the query reader retains compact tree pasts. P7 owns the cold-prefix scan. -/
namespace Mochi.Foot.LocalRRQueries
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

@[noinline] def prepare (D : RdTables) (tm : Option Mmap) : LocalLandQueries.Prepared :=
  let data := LocalLand.fusedData D tm
  ⟨{data.store with reads := TreeQueryReader.known data.store.reads},data.keys,
    TreeQuerySnapshots.reader data.keys data.store.reads⟩

theorem prepare_eq (D : RdTables) (tm : Option Mmap) :
    prepare D tm = LocalLandQueries.prepare D tm := by
  simp only [prepare,LocalLandQueries.prepare,TreeQuerySnapshots.reader_eq_raw]

theorem keys_valid (D : RdTables) (tm : Option Mmap) :
    (prepare D tm).keys.Valid (prepare D tm).source.reads :=
  LocalLand.fused_keys_valid D tm

theorem source_agrees {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) :
    (prepare D tm).source.Agrees st := by
  rw [prepare_eq]
  exact LocalLandQueries.source_agrees hl I hD hT

theorem queries_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) :
    (prepare D tm).queries =
      TreeReadMap.reader (TreePastSafe.retain (TreePastIndex.index (LocalLand.fusedData D tm).store.reads))
        (prepare D tm).source.reads := by
  rw [prepare_eq]
  exact LocalLandQueries.queries_eq hl I hD hT

#print axioms prepare_eq
#print axioms keys_valid
#print axioms source_agrees
#print axioms queries_eq
end Mochi.Foot.LocalRRQueries
