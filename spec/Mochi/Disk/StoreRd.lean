import Mochi.Disk.RdDisk
import Mochi.Foot.StoreRd

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- Only owner hints and order: compact objects are released after each read. -/
def opTableScan (get : Nat → Option CObj) (order : List Nat) : OpTable :=
  ⟨(order.filterMap fun i => (get i).bind fun o => o.edits.head?.map fun e => (e.id,o.id)).toArray,
    order.filterMap fun i => (get i).map (·.id), {}⟩

/-- The initial object's operation cache is deliberately omitted. -/
theorem opTableScan_eq (get : Nat → Option CObj) (order : List Nat) :
    opTableScan get order = uncachedOps (opTable (order.filterMap get)) := by
  simp only [opTableScan, uncachedOps, opTable, List.filterMap_filterMap, List.map_filterMap]

/-- Persistent ancestor sets are accumulated without retaining decoded objects. -/
def ancIndexScan (get : Nat → Option CObj) (order : List Nat) : Std.HashMap Nat NSet :=
  order.foldl (fun a i => match get i with | some o => ancStep a o | none => a) {}

theorem ancIndexScan_eq (get : Nat → Option CObj) (order : List Nat) :
    ancIndexScan get order = ancIndex (order.filterMap get) := by
  unfold ancIndexScan ancIndex
  rw [List.foldl_filterMap]
  apply congrArg (fun f => order.foldl f ({} : Std.HashMap Nat NSet))
  funext a i
  cases get i <;> rfl

#print axioms opTableScan_eq
#print axioms ancIndexScan_eq
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- The raw object read includes frames without a submit record. -/
def rawObjectRd (D : RdTables) (h : Cli.Hash) : Option ByteArray :=
  (D.locs.find? (·.1 == h)).map fun x => D.objects.slice x.2.1 x.2.2

theorem rawObjectRd_eq {D : RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (hD : D.Written ob lb) (h : Cli.Hash) :
    rawObjectRd D h = st.objs.get h := by
  have hL := hl
  rw [loadB_eq] at hL
  obtain ⟨ps,rs,hf,hp,_,_⟩ := FState.load_ok hL
  change ps.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} = some st.objs at hp
  have hg := get_foldl_put ps {} st.objs hp h
  rw [get_empty, Option.none_or] at hg
  have ho := (LOK_base ob).find h
  rw [hf] at ho
  rw [← ho, Option.map_map] at hg
  simp only [Function.comp_def, slice, toByteArray_toList] at hg
  simpa only [rawObjectRd, Mmap.slice, hD.objects, hD.locs] using hg.symm

/-- The mapped read bundle ready for the daemon's snapshot. -/
def storeRdDisk (D : RdTables) (op : Nat → Option COp) (anc : Nat → Option NSet)
    (snap : ChangeId → Path → FRC) : StoreRd :=
  ⟨rdDisk D op anc snap, rawObjectRd D⟩

theorem storeRdDisk_agrees {D : RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb)
    (op : Nat → Option COp) (anc : Nat → Option NSet) (snap : ChangeId → Path → FRC)
    (hop : ∀ x, op x = st.env.ops[x]?) (hanc : ∀ x, anc x = st.env.anc[x]?)
    (hsnap : ∀ i ∈ st.main.toList, ∀ p, snap i p = st.snapAt i p) :
    (storeRdDisk D op anc snap).Agrees st :=
  ⟨rdDisk_agrees hl I hD op anc snap hop hanc hsnap, rawObjectRd_eq hl hD⟩

#print axioms rawObjectRd_eq
#print axioms storeRdDisk_agrees
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- P1's mapped fields and P2's derived line/snapshot reads, with small
metadata built in scans that release each decoded object. -/
def rdDiskAll (D : RdTables) : Rd :=
  let get := changeAtMS D.objects D.index
  let order := D.small.storeOrder.toList
  let writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells
    D.objects D.index (order.drop D.base)
  let O := opTableScan get order
  let A := ancIndexScan get order
  let deps := depIndex get O.order
  rdDisk D (opRd get O) (ancRd get writers A) (snapRd get writers D.small.main O A deps)

/-- The assembled reader needs only the existing table certificate, load,
and invariant premises of P1 and P2. -/
theorem rdDiskAll_agrees {D : RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb) :
    (rdDiskAll D).Agrees st := by
  let get := changeAtMS D.objects D.index
  let order := D.small.storeOrder.toList
  let writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells
    D.objects D.index (order.drop D.base)
  let O := opTableScan get order
  let A := ancIndexScan get order
  let deps := depIndex get O.order
  have hm := scanned_small_eq hl hD.small
  have hget (i : Nat) : get i = st.changes[i]? := by
    change changeAtMS D.objects D.index i = _
    rw [changeAtMS_eq hD.objects hD.index hD.indexFits hD.indexLen]
    exact changeAt_eq hl i
  have horder : order = st.storeOrder.toList := congrArg Array.toList hm.storeOrder
  have hobjects : order.filterMap get = Mochi.Forge.LogF.objsOf st := by
    have hg : get = fun i => st.changes[i]? := funext hget
    rw [horder,hg]
    rfl
  have hw (p : Path) : writers p = (writersIx st).getD p [] := by
    change writersLsm _ _ _ _ _ _ (order.drop D.base) p = _
    have hd : order = orderD (ixL ob lb) := horder.trans (storeOrder_eqD hl).symm
    rw [hd]
    exact writersLsm_eq hl hD.buckets hD.keyCells hD.keyBytes hD.writerIndex hD.writerCells
      hD.keyFits hD.writerIndexFits hD.writerIndexLen hD.writerFits
      hD.objects hD.index hD.indexFits hD.indexLen p
  have hO : O = uncachedOps (opTable (Mochi.Forge.LogF.objsOf st)) := by
    change opTableScan get order = _
    rw [opTableScan_eq, hobjects]
  have hA : A = ancIndex (Mochi.Forge.LogF.objsOf st) := by
    change ancIndexScan get order = _
    rw [ancIndexScan_eq, hobjects]
  have hdeps : deps = depIndex get (opTable (Mochi.Forge.LogF.objsOf st)).order := by
    change depIndex get O.order = _
    rw [hO]
    rfl
  apply rdDisk_agrees hl I hD
  · intro x
    change opRd get O x = _
    rw [hO,opRd_uncached_eq hl I get hget _ rfl]
    exact opRd_eq hl I get hget _ rfl x
  · exact ancRd_eq hl I get writers hget hw A hA
  · intro i hi p
    change snapRd get writers D.small.main O A deps i p = _
    rw [hO,snapRd_uncached_eq hl I get hget _ rfl writers D.small.main A deps]
    exact snapRd_eq hl I get writers D.small.main hget hw hm.main _ rfl A hA deps hdeps i hi p

/-- Concrete post-landing-capable mapped snapshot data. -/
def storeRdDiskAll (D : RdTables) : StoreRd := ⟨rdDiskAll D, rawObjectRd D⟩

theorem storeRdDiskAll_agrees {D : RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb) :
    (storeRdDiskAll D).Agrees st :=
  ⟨rdDiskAll_agrees hl I hD, rawObjectRd_eq hl hD⟩

#print axioms rdDiskAll_agrees
#print axioms storeRdDiskAll_agrees
end Mochi.Disk
