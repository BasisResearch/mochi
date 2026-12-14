import Mochi.Foot.CompactDisk
import Mochi.Foot.GroupedOps

/-! Parallel arrays retain the same packed operations and stamps without one
heap record per slot. The builders and readers equal the existing ones for
arbitrary changes, duplicate ids and unsupported/out-of-range operations. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

structure PackedColumns where
  a : Array Nat
  b : Array Nat
  stamp : Array Nat

def packedColumnsOf (rows : Array PackedOp) : PackedColumns :=
  ⟨rows.map (·.a), rows.map (·.b), rows.map (·.stamp)⟩

def packedColumnStep (base : Nat) (rows : PackedColumns) (co : COp) : PackedColumns :=
  if co.pos < base then
    ⟨rows.a.setIfInBounds co.id (rawPack co.raw).1,
     rows.b.setIfInBounds co.id (rawPack co.raw).2,
     rows.stamp.setIfInBounds co.id (co.chg*base+co.pos+1)⟩
  else rows

theorem packedColumnStep_of (base : Nat) (rows : Array PackedOp) (co : COp) :
    packedColumnStep base (packedColumnsOf rows) co = packedColumnsOf (packedStep base rows co) := by
  unfold packedColumnStep packedStep
  split <;> simp [packedColumnsOf,packOp]

theorem packedColumnFold_of (base : Nat) (ops : List COp) (rows : Array PackedOp) :
    ops.foldl (packedColumnStep base) (packedColumnsOf rows) =
      packedColumnsOf (ops.foldl (packedStep base) rows) := by
  induction ops generalizing rows with
  | nil => rfl
  | cons co ops ih => rw [List.foldl_cons,List.foldl_cons,packedColumnStep_of,ih]

@[noinline] def makePackedColumns (get : Nat → Option CObj) (order : List Nat) (limit : Nat) : PackedColumns :=
  let n := min (8*1024*1024) limit
  order.foldl (fun rows c => ((get c).toList.flatMap objOps).foldl (packedColumnStep packedBase) rows)
    ⟨Array.replicate n 0,Array.replicate n 0,Array.replicate n 0⟩

theorem makePackedColumns_of (get : Nat → Option CObj) (order : List Nat) (limit : Nat) :
    makePackedColumns get order limit = packedColumnsOf (makePacked get order limit).rows := by
  have aux : ∀ (xs : List Nat) (rows : Array PackedOp),
      xs.foldl (fun rows c => ((get c).toList.flatMap objOps).foldl (packedColumnStep packedBase) rows)
        (packedColumnsOf rows) =
      packedColumnsOf (xs.foldl (fun rows c => ((get c).toList.flatMap objOps).foldl (packedStep packedBase) rows) rows) := by
    intro xs
    induction xs with
    | nil => intro rows; rfl
    | cons c xs ih =>
      intro rows
      rw [List.foldl_cons,List.foldl_cons,packedColumnFold_of,ih]
  unfold makePackedColumns makePacked
  dsimp only
  have he (n : Nat) : packedColumnsOf (Array.replicate n ⟨0,0,0⟩) =
      ⟨Array.replicate n 0,Array.replicate n 0,Array.replicate n 0⟩ := by simp [packedColumnsOf]
  rw [← he]
  exact aux order _

@[inline] def unpackColumns (base x a b stamp : Nat) : Option COp :=
  if stamp = 0 then none else some ⟨x,rawUnpack a b,(stamp-1)/base,(stamp-1)%base⟩

theorem unpackColumns_eq (base x a b stamp : Nat) :
    unpackColumns base x a b stamp = unpackOp base x ⟨a,b,stamp⟩ := rfl

def packedColumnRead (base : Nat) (rows : PackedColumns) (x : Nat) : Option COp :=
  match rows.stamp[x]?,rows.a[x]?,rows.b[x]? with
  | some s,some a,some b => unpackColumns base x a b s
  | _,_,_ => none

theorem packedColumnRead_of (base : Nat) (rows : Array PackedOp) (x : Nat) :
    packedColumnRead base (packedColumnsOf rows) x = packedRead base rows x := by
  simp only [packedColumnRead,packedColumnsOf,Array.getElem?_map,packedRead]
  cases h : rows[x]? <;> simp [h,unpackColumns,unpackOp]

@[noinline] def packedColumnOp (back : Nat → Option COp) (rows : PackedColumns) (x : Nat) : Option COp :=
  (packedColumnRead packedBase rows x).or (back x)

theorem packedColumnOp_of (back : Nat → Option COp) (rows : Array PackedOp) :
    packedColumnOp back (packedColumnsOf rows) = packedOp back ⟨rows⟩ := by
  funext x
  rw [packedColumnOp,packedColumnRead_of]
  rfl

@[noinline] def packedColumnStamp (back : Nat → Option COp) (rows : PackedColumns) (x : Nat) : Option OpStamp :=
  match rows.stamp[x]? with
  | none => (back x).map opStamp
  | some s => if s = 0 then (back x).map opStamp else
      some ⟨(s-1)/packedBase,(s-1)%packedBase⟩

theorem packedColumnStamp_of (back : Nat → Option COp) (rows : Array PackedOp) :
    packedColumnStamp back (packedColumnsOf rows) = packedStamp back ⟨rows⟩ := by
  funext x
  simp only [packedColumnStamp,packedColumnsOf,Array.getElem?_map,packedStamp]
  cases h : rows[x]? <;> simp [h]

@[noinline] def compactColumnData (D : RdTables) : CompactDiskData :=
  let get := changeAtMS D.objects D.index
  let R := diskReadsFrom D get
  let order := R.storeOrder.toList
  let keys := makeKeys get order
  let index := makePackedColumns get order R.nextId
  let R := {R with op := packedColumnOp R.op index}
  ⟨compactHeadTagged R (readKeysCache get keys) (packedColumnStamp (diskReadsFrom D get).op index),keys,index.stamp.size⟩

theorem compactColumnData_eq (D : RdTables) : compactColumnData D = compactDiskData D := by
  unfold compactColumnData compactDiskData
  dsimp only
  rw [makePackedColumns_of]
  simp only [packedColumnOp_of,packedColumnStamp_of]
  simp only [packedColumnsOf,Array.size_map]

@[noinline] def preparedColumnsData (D : RdTables) (textIndex : Option Mmap) : PreparedCompact :=
  let data := compactColumnData D
  let R := data.reads
  let R := match textIndex with
    | none => R
    | some tm =>
      let sorted := ownerSorted D.owners
      {R with text := mappedTextSorted D tm R.text sorted}
  ⟨⟨tipRead R,rawObjectRd D⟩,data.keys,data.opCount⟩

theorem preparedColumnsData_eq (D : RdTables) (textIndex : Option Mmap) :
    preparedColumnsData D textIndex = preparedCompactData D textIndex := by
  unfold preparedColumnsData
  rw [compactColumnData_eq]
  rfl

@[csimp] theorem preparedCompactData_eq_columns : @preparedCompactData = @preparedColumnsData := by
  funext D textIndex
  exact (preparedColumnsData_eq D textIndex).symm

#print axioms makePackedColumns_of
#print axioms compactColumnData_eq
#print axioms preparedCompactData_eq_columns
end Mochi.Foot
