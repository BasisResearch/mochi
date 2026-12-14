import Mochi.Foot.Guarded

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Disk

/-- A small immutable decoded-object cache; misses keep the mapped reader. -/
@[noinline] def decodedEntries (get : Nat → Option CObj) (ids : List Nat) : List (Nat × CObj) :=
  ids.filterMap fun i => (get i).map fun o => (i,o)

theorem decodedEntries_read (get : Nat → Option CObj) (ids : List Nat) (i : Nat) :
    ((decodedEntries get ids).lookup i).or (get i) = get i := by
  induction ids with
  | nil => rfl
  | cons j ids ih =>
    cases hj : get j with
    | none => simpa only [decodedEntries,List.filterMap_cons,hj,Option.map_none] using ih
    | some o =>
      by_cases h : i = j
      · subst i
        simp [decodedEntries,hj]
      · have hb : (i == j) = false := beq_eq_false_iff_ne.2 h
        simpa only [decodedEntries,List.filterMap_cons,hj,Option.map_some,
          List.lookup_cons,hb,Bool.false_eq_true,ite_false] using ih

structure DecodedCache where
  entries : List (Nat × CObj)

/-- Return data before forming the lookup closure: a curried function returning
a function can otherwise rebuild the entries on every saturated call. -/
@[noinline] def decodedCache (get : Nat → Option CObj) (ids : List Nat) : DecodedCache :=
  ⟨decodedEntries get ids⟩

@[noinline] def decodedReader (get : Nat → Option CObj) (cache : DecodedCache)
    (i : Nat) : Option CObj :=
  match cache.entries.lookup i with
  | some o => some o
  | none => get i

theorem decodedReader_eq (get : Nat → Option CObj) (ids : List Nat) :
    decodedReader get (decodedCache get ids) = get := by
  funext i
  have h := decodedEntries_read get ids i
  cases hc : (decodedEntries get ids).lookup i <;> cases hg : get i <;>
    simpa only [decodedReader,decodedCache,hc,hg,Option.or] using h

/-- At most eight objects and 96 MiB of encoded payload. This is an encoded
budget; the heap bound is measured separately, never inferred from it. -/
def decodedIds (D : RdTables) : List Nat := Id.run do
  let rows := D.small.storeOrder.toList.filterMap fun i =>
    (lookupM D.index i).map fun (_,n) => (i,n)
  let first := rows.head?.toList
  let rest := (rows.mergeSort fun a b => a.2 ≥ b.2).filter fun row =>
    !(first.any fun a => a.1 == row.1)
  let rows := first ++ rest
  let mut budget := 96*1024*1024
  let mut ids := []
  for (i,n) in rows do
    if ids.length < 8 && n ≤ budget then
      ids := i :: ids
      budget := budget-n
  return ids.reverse

/-- Assemble every per-key read over one shared object reader. -/
@[noinline] def diskReadsFrom (D : RdTables) (get : Nat → Option CObj) : Rd :=
  let order := D.small.storeOrder.toList
  let writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells
    D.objects D.index (order.drop D.base)
  let O := opTableScan get order
  let A := ancIndexScan get order
  let deps := depIndex get O.order
  let hashes := hashSet D.locs
  let base := D.small.toRd {
    obj := get, hasObj := hashes.contains, writers, head := FRC.empty
    snap := snapRd get writers D.small.main O A deps
    op := opRd get O, anc := ancRd get writers A
    text := textRead get order D.owners D.mono (ownerSorted D.owners) }
  let base := {base with log := shareLog hashes base.log}
  {base with head := headFast base}

theorem diskReadsFrom_eq (D : RdTables) :
    diskReadsFrom D (changeAtMS D.objects D.index) = rdDiskAll D := by
  unfold diskReadsFrom rdDiskAll rdDisk
  simp only [readObjectCache_eq,shareLog_eq]

/-!
## One tree-id index per reader

`snapMapIndexed` rebuilds `treeIdIndex` — a scan that decodes every object in
the store order — inside every tree snapshot read, while its three siblings
(`opTableScan`, `ancIndexScan`, `depIndex`) are built once per reader just
above. A checkout reads the tree once per conflicted file, through `readView`,
so the mapped path repeated a whole-store scan per file where the loaded path
answers from `st.snaps`. The index is pure data in the reader, so it moves
beside the others and every read of one reader shares one copy.
-/

/-- `snapMapIndexed` with the tree-id index and the tree key's operation cache
supplied by the caller. -/
def snapMapShared (obj : Nat → Option CObj) (writers : Path → List Nat)
    (main : Array Nat) (O : OpTable) (A : Std.HashMap Nat NSet)
    (D : Std.HashMap Nat (List Nat)) (TI : Std.HashMap Nat (List Nat))
    (CT : Std.HashMap Nat COp) (p : Path) : Std.HashMap Nat FRC :=
  let C := if p.isEmpty then CT else keyCache obj writers p
  let op := cacheLookup C obj O
  main.foldl (fun m i => m.insert i (ownIndexed obj writers op A TI i p
    (snapMapRead.mergeRead op A p (fun d => m.getD d (FRC.empty p)) (D.getD i [])))) {}

/-- Outside the tree key the index is never consulted. -/
theorem ownIndexed_cons (obj : Nat → Option CObj) (writers : Path → List Nat)
    (op : Nat → Option COp) (A : Std.HashMap Nat NSet)
    (TI TI' : Std.HashMap Nat (List Nat)) (i : Nat) (k : String) (ks : List String)
    (X : FRC) :
    ownIndexed obj writers op A TI i (k :: ks) X
      = ownIndexed obj writers op A TI' i (k :: ks) X := rfl

theorem snapMapShared_eq (obj : Nat → Option CObj) (writers : Path → List Nat)
    (main : Array Nat) (O : OpTable) (A : Std.HashMap Nat NSet)
    (D : Std.HashMap Nat (List Nat)) (p : Path) :
    snapMapShared obj writers main O A D (treeIdIndex obj O.order) (keyCache obj writers []) p
      = snapMapIndexed obj writers main O A D p := by
  cases p with
  | nil => rfl
  | cons k ks => rfl

/-- `snapRd` reading the shared indexes. -/
def snapRdShared (obj : Nat → Option CObj) (writers : Path → List Nat)
    (main : Array Nat) (O : OpTable) (A : Std.HashMap Nat NSet)
    (D : Std.HashMap Nat (List Nat)) (TI : Std.HashMap Nat (List Nat))
    (CT : Std.HashMap Nat COp) (i : Nat) (p : Path) : FRC :=
  (snapMapShared obj writers main O A D TI CT p).getD i (FRC.empty p)

theorem snapRdShared_eq (obj : Nat → Option CObj) (writers : Path → List Nat)
    (main : Array Nat) (O : OpTable) (A : Std.HashMap Nat NSet)
    (D : Std.HashMap Nat (List Nat)) :
    snapRdShared obj writers main O A D (treeIdIndex obj O.order) (keyCache obj writers [])
      = snapRd obj writers main O A D := by
  funext i p
  unfold snapRdShared snapRd
  rw [snapMapShared_eq]

/-- `diskReadsFrom` with the tree-id index and the tree key's operation cache
built beside the other scans, so one copy of each serves every read. -/
@[noinline] def diskReadsShared (D : RdTables) (get : Nat → Option CObj) : Rd :=
  let order := D.small.storeOrder.toList
  let writers := writersLsm D.keyCells D.keyBytes D.writerIndex D.writerCells
    D.objects D.index (order.drop D.base)
  let O := opTableScan get order
  let A := ancIndexScan get order
  let deps := depIndex get O.order
  let TI := treeIdIndex get O.order
  let CT := keyCache get writers []
  let hashes := hashSet D.locs
  let base := D.small.toRd {
    obj := get, hasObj := hashes.contains, writers, head := FRC.empty
    snap := snapRdShared get writers D.small.main O A deps TI CT
    op := opRd get O, anc := ancRd get writers A
    text := textRead get order D.owners D.mono (ownerSorted D.owners) }
  let base := {base with log := shareLog hashes base.log}
  {base with head := headFast base}

@[csimp] theorem diskReadsFrom_eq_shared : @diskReadsFrom = @diskReadsShared := by
  funext D get
  simp only [diskReadsFrom, diskReadsShared, snapRdShared_eq]

@[noinline] def cachedDiskReads (D : RdTables) : Rd :=
  let get := changeAtMS D.objects D.index
  let cache := decodedCache get (decodedIds D)
  diskReadsFrom D (decodedReader get cache)

theorem cachedDiskReads_eq (D : RdTables) : cachedDiskReads D = rdDiskAll D := by
  simp only [cachedDiskReads,decodedReader_eq,diskReadsFrom_eq]

def preparedStoreCached (D : RdTables) (textIndex : Option Mmap) : StoreRd :=
  let R := cachedDiskReads D
  let R := match textIndex with
    | none => R
    | some tm => {R with text := mappedTextRd D tm R.text}
  ⟨tipRead R,rawObjectRd D⟩

theorem preparedStoreCached_eq (D : RdTables) (textIndex : Option Mmap) :
    preparedStoreCached D textIndex = preparedStore D textIndex := by
  unfold preparedStoreCached
  rw [cachedDiskReads_eq]
  cases textIndex <;> rfl

theorem opsCachedPreparedGuarded_sound (prov rows) {D : RdTables} {textIndex : Option Mmap}
    {objects : Thunk ByteArray} {log : ByteArray} {st : FState}
    (hl : FState.loadB objects.get log = .ok st) (I : st.Inv)
    (hD : D.Written objects.get log) (hT : TextIndexWritten D textIndex) :
    RdMachine.FOk2 (RdMachine.opsGuarded prov rows objects log (preparedStoreCached D textIndex))
      (fun now req T => TreeGate.guardB req T (mkOfGT prov rows none none now req T)) := by
  rw [preparedStoreCached_eq]
  exact RdMachine.opsPreparedGuarded_sound prov rows hl I hD hT

#print axioms decodedReader_eq
#print axioms cachedDiskReads_eq
#print axioms preparedStoreCached_eq
#print axioms opsCachedPreparedGuarded_sound
end Mochi.Foot
#print axioms Mochi.Foot.snapMapShared_eq
#print axioms Mochi.Foot.snapRdShared_eq
#print axioms Mochi.Foot.diskReadsFrom_eq_shared
