import Mochi.Disk.RdFacts
import Mochi.Disk.HeadCompact
/-! C27-S4-P1: mapped-table reads with only per-change metadata retained. -/
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

structure RdTables where
  objects : Mmap
  index : Mmap
  keyCells : Mmap
  keyBytes : Mmap
  writerIndex : Mmap
  writerCells : Mmap
  buckets : Nat
  base : Nat
  small : Small
  locs : List (Cli.Hash × Nat × Nat)
  owners : Array (Nat × ChangeId)
  mono : Bool

/-- The mapped files and small caches were written from these two store files.
There is no loaded-state or head-read equality hidden in this certificate. -/
structure RdTables.Written (D : RdTables) (ob lb : ByteArray) : Prop where
  objects : D.objects.model = ob
  index : D.index.model = encIx (ixL ob lb)
  indexFits : Fits (ixCells (ixL ob lb))
  indexLen : (ixCells (ixL ob lb)).length < 256 ^ 8
  small : bootScan ob lb = .ok D.small
  locs : D.locs = objLocs ob
  owners : D.owners.toList = ownRows (listedD ob lb)
  mono : D.mono = ((textIds (listedD ob lb)).foldl monoF (true,none)).1
  buckets : 0 < D.buckets
  keyCells : D.keyCells.model = encTM tabMagic (writersTabs (baseW ob (ixL ob lb) D.base) D.buckets).1
  keyBytes : D.keyBytes.model = (writersTabs (baseW ob (ixL ob lb) D.base) D.buckets).2.1.toByteArray
  writerIndex : D.writerIndex.model = encIx (writersTabs (baseW ob (ixL ob lb) D.base) D.buckets).2.2.1
  writerCells : D.writerCells.model = encTM tabMagic (writersTabs (baseW ob (ixL ob lb) D.base) D.buckets).2.2.2
  keyFits : Fits (writersTabs (baseW ob (ixL ob lb) D.base) D.buckets).1
  writerIndexFits : Fits (ixCells (writersTabs (baseW ob (ixL ob lb) D.base) D.buckets).2.2.1)
  writerIndexLen : (ixCells (writersTabs (baseW ob (ixL ob lb) D.base) D.buckets).2.2.1).length < 256 ^ 8
  writerFits : Fits (writersTabs (baseW ob (ixL ob lb) D.base) D.buckets).2.2.2

@[noinline] def rdDisk (D : RdTables) (op : Nat → Option COp) (anc : Nat → Option NSet)
    (snap : ChangeId → Path → FRC) : Rd :=
  let get := readObjectCache (changeAtMS D.objects D.index) (makeObjectCache (changeAtMS D.objects D.index) D.small.storeOrder.toList.head?)
  let hashes := hashSet D.locs
  let order := D.small.storeOrder.toList
  let delta := order.drop D.base
  let sorted := ownerSorted D.owners
  let base := D.small.toRd {
    obj := get
    hasObj := hashes.contains
    writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells D.objects D.index delta
    head := FRC.empty
    snap, op, anc
    text := textRead get order D.owners D.mono sorted }
  {base with head := headFast base}

theorem rdDisk_agrees {D : RdTables} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb)
    (op : Nat → Option COp) (anc : Nat → Option NSet) (snap : ChangeId → Path → FRC)
    (hop : ∀ x, op x = st.env.ops[x]?) (hanc : ∀ x, anc x = st.env.anc[x]?)
    (hsnap : ∀ i ∈ st.main.toList, ∀ p, snap i p = st.snapAt i p) :
    (rdDisk D op anc snap).Agrees st := by
  let get := readObjectCache (changeAtMS D.objects D.index) (makeObjectCache (changeAtMS D.objects D.index) D.small.storeOrder.toList.head?)
  let order := D.small.storeOrder.toList
  have hm := scanned_small_eq hl hD.small
  have ho (i : Nat) : get i = st.changes[i]? := by
    rw [show get i = readObjectCache (changeAtMS D.objects D.index) (makeObjectCache (changeAtMS D.objects D.index) D.small.storeOrder.toList.head?) i from rfl,
      readObjectCache_eq,
      changeAtMS_eq hD.objects hD.index hD.indexFits hD.indexLen i]
    exact changeAt_eq hl i
  have horder : order = orderD (ixL ob lb) := by
    change D.small.storeOrder.toList = _
    rw [hm.storeOrder,storeOrder_eqD hl]
  have hw (p : Path) :
      writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells D.objects D.index (order.drop D.base) p =
        (writersIx st).getD p [] := by
    rw [horder]
    exact writersLsm_eq hl hD.buckets hD.keyCells hD.keyBytes hD.writerIndex hD.writerCells
      hD.keyFits hD.writerIndexFits hD.writerIndexLen hD.writerFits
      hD.objects hD.index hD.indexFits hD.indexLen p
  have hL : order.filterMap get = listedD ob lb := by
    rw [horder]
    have hg : get = changeAt ob (ixL ob lb) := by
      funext i
      rw [show get i = readObjectCache (changeAtMS D.objects D.index) (makeObjectCache (changeAtMS D.objects D.index) D.small.storeOrder.toList.head?) i from rfl,readObjectCache_eq]
      exact changeAtMS_eq hD.objects hD.index hD.indexFits hD.indexLen i
    rw [hg]
    rfl
  have hrows : D.owners.toList = ownRows (order.filterMap get) := by rw [hL]; exact hD.owners
  have hmono : D.mono = monoTexts get order := by
    rw [monoTexts,monoState_eq,hL]
    exact hD.mono
  have hg : ∀ o ∈ order.filterMap get, get o.id = some o := by
    intro o hx
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.1 hx
    have hact : st.changes[i]? = some o := (ho i).symm.trans hi
    rw [I.chgId i o hact]
    exact hi
  have ht (x : Nat) : textRead get order D.owners D.mono (ownerSorted D.owners) x = st.texts[x]? := by
    rw [textRead_eq get order D.owners D.mono (ownerSorted D.owners) hrows hmono rfl hg x,hL,listedD_eq hl I]
    have hlL := hl
    rw [loadB_eq] at hlL
    rw [texts_load hlL,← objsOf_load hlL I.ordNodup]
  refine {
    main := hm.main
    storeOrder := hm.storeOrder
    nextId := hm.nextId
    nextChange := hm.nextChange
    headIs := hm.headIs
    log := hm.log
    obj := ho
    hasObj := ?_
    writers := hw
    head := ?_
    snap := hsnap
    op := hop
    anc := hanc
    text := ht }
  · intro h
    change (hashSet D.locs).contains h = _
    rw [hD.locs]
    exact hashSet_eq hl h
  · intro p
    let base := D.small.toRd {
      obj := get
      hasObj := (hashSet D.locs).contains
      writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells D.objects D.index (order.drop D.base)
      head := FRC.empty
      snap, op, anc
      text := textRead get order D.owners D.mono (ownerSorted D.owners) }
    change headFast base p = _
    rw [headFast_eq (R := base) hl I ho hop hanc p]
    exact headSelected_eq hl I hm.main ho hop hanc hw p
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

@[noinline] def prepareDiskAt (D : RdTables) (R : Rd) (key : Option Nat) : Rd :=
  let get := readObjectCache R.obj (makeObjectCache R.obj key)
  let texts := makeTextCache get key
  { R with obj := get
           text := textReadCached get D.small.storeOrder.toList D.owners D.mono (ownerSorted D.owners) texts }

theorem prepareDiskAt_eq (D : RdTables) (R : Rd) (key : Option Nat)
    (ht : R.text = textRead R.obj D.small.storeOrder.toList D.owners D.mono (ownerSorted D.owners)) :
    prepareDiskAt D R key = R := by
  simp only [prepareDiskAt,textReadCached_eq,readObjectCache_eq,←ht]

theorem prepareDiskAt_rdDisk (D : RdTables) (key : Option Nat)
    (op : Nat → Option COp) (anc : Nat → Option NSet) (snap : ChangeId → Path → FRC) :
    prepareDiskAt D (rdDisk D op anc snap) key = rdDisk D op anc snap := by
  apply prepareDiskAt_eq
  rfl
end Mochi.Disk

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- Reuse the stored hash rather than retaining an equal decoded hash. -/
def shareHash (pool : Std.HashSet Cli.Hash) (h : Cli.Hash) : Cli.Hash :=
  (pool.get? h).getD h

theorem shareHash_eq (pool : Std.HashSet Cli.Hash) (h : Cli.Hash) : shareHash pool h = h := by
  by_cases hm : h ∈ pool
  · simp only [shareHash,Std.HashSet.get?_eq_some hm,Option.getD_some]
  · simp only [shareHash,Std.HashSet.get?_eq_none hm,Option.getD_none]

def shareRecord (pool : Std.HashSet Cli.Hash) : Record Cli.Hash → Record Cli.Hash
  | .submit h => .submit (shareHash pool h)
  | .land c => .land c

theorem shareRecord_eq (pool : Std.HashSet Cli.Hash) (r : Record Cli.Hash) : shareRecord pool r = r := by
  cases r <;> simp only [shareRecord,shareHash_eq]

def shareLog (pool : Std.HashSet Cli.Hash) (rs : List (Record Cli.Hash)) : List (Record Cli.Hash) :=
  rs.map (shareRecord pool)

theorem shareLog_eq (pool : Std.HashSet Cli.Hash) (rs : List (Record Cli.Hash)) : shareLog pool rs = rs := by
  have h : shareRecord pool = id := funext (shareRecord_eq pool)
  simp only [shareLog,h,List.map_id_fun]
  rfl

@[noinline] def rdDiskShared (D : RdTables) (op : Nat → Option COp) (anc : Nat → Option NSet)
    (snap : ChangeId → Path → FRC) : Rd :=
  let get := readObjectCache (changeAtMS D.objects D.index) (makeObjectCache (changeAtMS D.objects D.index) D.small.storeOrder.toList.head?)
  let hashes := hashSet D.locs
  let order := D.small.storeOrder.toList
  let delta := order.drop D.base
  let sorted := ownerSorted D.owners
  let base := D.small.toRd {
    obj := get
    hasObj := hashes.contains
    writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells D.objects D.index delta
    head := FRC.empty
    snap, op, anc
    text := textRead get order D.owners D.mono sorted }
  let base := {base with log := shareLog hashes base.log}
  {base with head := headFast base}

theorem rdDiskShared_eq (D : RdTables) (op : Nat → Option COp) (anc : Nat → Option NSet)
    (snap : ChangeId → Path → FRC) : rdDiskShared D op anc snap = rdDisk D op anc snap := by
  simp only [rdDiskShared,rdDisk,shareLog_eq]

@[csimp] theorem rdDisk_eq_shared : @rdDisk = @rdDiskShared := by
  funext D op anc snap
  exact (rdDiskShared_eq D op anc snap).symm

#print axioms rdDiskShared_eq
#print axioms rdDisk_eq_shared
end Mochi.Disk
