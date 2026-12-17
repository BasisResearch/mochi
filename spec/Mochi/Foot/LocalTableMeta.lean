import Mochi.Foot.GroupedOps
import Mochi.Disk.RdFacts

/-! One compact metadata projection per object, shared by the cold local
writer table, ownership rows and monotonicity scan. Text bytes and edit bodies
are released after projection. All three projections equal their old scans
for every getter and order, including missing objects and duplicate IDs. -/
namespace Mochi.Foot.LocalTableMeta
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

structure Header where
  id : Nat
  keys : List Path
  textIds : List Nat

def header (o : CObj) : Header :=
  { id := o.id, keys := FState.dedupT (o.edits.map (·.key)) ∅,
    textIds := o.texts.map (·.1) }

def rows (get : Nat → Option CObj) (order : List Nat) : List (Nat × Option Header) :=
  order.map fun i => (i,(get i).map header)

def writers (rows : List (Nat × Option Header)) : Std.HashMap Path (List Nat) :=
  rows.foldr (fun (i,h) m => match h with
    | none => m
    | some h => h.keys.foldl (fun m p => m.insert p (i :: m.getD p [])) m) {}

def owners (rows : List (Nat × Option Header)) : Array (Nat × ChangeId) :=
  (rows.filterMap fun (_,h) => h.bind fun h => h.textIds.head?.map fun t => (t,h.id)).toArray

def mono (rows : List (Nat × Option Header)) (s : Bool × Option Nat) : Bool × Option Nat :=
  rows.foldl (fun s (_,h) => match h with
    | none => s
    | some h => h.textIds.foldl monoF s) s

theorem writers_eq (get : Nat → Option CObj) (order : List Nat) :
    writers (rows get order) = order.foldr (writerStepGrouped get) {} := by
  unfold writers rows
  rw [List.foldr_map]
  congr 1
  funext i m
  cases h : get i <;> simp [writerStepGrouped,header,h]

theorem owners_eq (get : Nat → Option CObj) (order : List Nat) :
    owners (rows get order) = ownRowsScan get order := by
  unfold owners rows ownRowsScan
  rw [List.filterMap_map]
  congr 2
  funext i
  cases h : get i <;> simp [header,h,Function.comp_def]

theorem mono_eq (get : Nat → Option CObj) (order : List Nat) (s : Bool × Option Nat) :
    mono (rows get order) s = monoState get order s := by
  unfold mono rows monoState
  rw [List.foldl_map]
  congr 1
  funext s i
  cases h : get i <;> simp [header,h,List.foldl_map]

@[noinline] def scan (get : Nat → Option CObj) (order : List Nat) :
    Std.HashMap Path (List Nat) × Array (Nat × ChangeId) × (Bool × Option Nat) :=
  let rs := rows get order
  (writers rs, owners rs, mono rs (true,none))

theorem scan_eq (get : Nat → Option CObj) (order : List Nat) :
    scan get order = (order.foldr (writerStepGrouped get) {},
      ownRowsScan get order, monoState get order (true,none)) := by
  simp only [scan,writers_eq,owners_eq,mono_eq]

end Mochi.Foot.LocalTableMeta
