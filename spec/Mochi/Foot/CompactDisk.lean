import Mochi.Foot.CompactHead
import Mochi.Foot.PackedOps
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

structure CompactDiskData where
  reads : Rd
  keys : KeyCache
  opCount : Nat

/-- Only grouped op IDs, tree edits and one exact op index survive this scan. -/
@[noinline] def compactDiskData (D : RdTables) : CompactDiskData :=
  let get := changeAtMS D.objects D.index
  let R := diskReadsFrom D get
  let order := R.storeOrder.toList
  let keys := makeKeys get order
  let index := makePacked get order R.nextId
  let R := {R with op := packedOp R.op index}
  ⟨compactHeadTagged R (readKeysCache get keys) (packedStamp (diskReadsFrom D get).op index),keys,index.rows.size⟩

theorem compactDiskData_eq {D : RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb) :
    (compactDiskData D).reads = cachedDiskReads D := by
  let get := changeAtMS D.objects D.index
  let R := diskReadsFrom D get
  have hR : R.Agrees st := by
    rw [show R = rdDiskAll D from diskReadsFrom_eq D]
    exact rdDiskAll_agrees hl I hD
  have H : ∀ co ∈ (D.small.storeOrder.toList.flatMap fun c => (get c).toList.flatMap objOps),
      R.op co.id = some co := by
    intro co hc
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨o,ho,hc⟩ := List.mem_flatMap.1 hc
    have ho' : get c = some o := by simpa using ho
    have ho'' : st.changes[c]? = some o := (hR.obj c).symm.trans ho'
    exact (hR.op co.id).trans (objOps_reg I ho'' co hc)
  change compactHeadTagged {R with op := packedOp R.op (makePacked get D.small.storeOrder.toList R.nextId)}
    (readKeysCache get (makeKeys get D.small.storeOrder.toList))
    (packedStamp R.op (makePacked get D.small.storeOrder.toList R.nextId)) = _
  rw [compactHeadTagged_eq _ _ _ (funext (packedStamp_eq _ _))]
  rw [packedOp_eq _ _ _ _ H,readKeysCache_eq]
  change compactHeadReader R (fun i => (R.obj i).map changeKeys) = _
  rw [compactHeadReader_eq hl I hR]
  exact (diskReadsFrom_eq D).trans (cachedDiskReads_eq D).symm

structure PreparedCompact where
  store : StoreRd
  keys : KeyCache
  opCount : Nat

@[noinline] def preparedCompactData (D : RdTables) (textIndex : Option Mmap) : PreparedCompact :=
  let data := compactDiskData D
  let R := data.reads
  let R := match textIndex with
    | none => R
    | some tm =>
      let sorted := ownerSorted D.owners
      {R with text := mappedTextSorted D tm R.text sorted}
  ⟨⟨tipRead R,rawObjectRd D⟩,data.keys,data.opCount⟩

def preparedCompact (D : RdTables) (textIndex : Option Mmap) : StoreRd :=
  (preparedCompactData D textIndex).store

theorem preparedCompact_eq {D : RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb) (textIndex) :
    preparedCompact D textIndex = preparedStoreText D textIndex := by
  simp only [preparedCompact,preparedCompactData,preparedStoreText,compactDiskData_eq hl I hD]
  rfl

#print axioms compactDiskData_eq
#print axioms preparedCompact_eq
end Mochi.Foot

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Disk

theorem preparedCompact_keys (D : RdTables) (textIndex) :
    (preparedCompactData D textIndex).keys =
      makeKeys (changeAtMS D.objects D.index) D.small.storeOrder.toList := rfl

theorem preparedCompact_obj (D : RdTables) (textIndex) :
    (preparedCompact D textIndex).reads.obj = changeAtMS D.objects D.index := by
  unfold preparedCompact preparedCompactData
  cases textIndex <;> rfl
end Mochi.Foot
