import Mochi.Foot.PackedColumns
import Mochi.Foot.RunColumns

/-!
# C31-G7-ready: the reader's per-change tables, split at the covered prefix

A kept mapped boot still rebuilds the reader's own tables from every change:
measured on the Cove copy with the daemon's own clock, `opTableScan` 3.5 s,
`ancIndexScan` 1.8 s, `depIndex` 1.7 s, `makeKeys` 3.0 s and
`makePackedColumns` 3.6 s, inside an 18.3 s window between the reader being
constructed and the socket listening. Keeping them across boots is the same
move P5 made for the locator, the change index and the text index, and it needs
one equation each: **the table over the whole store order is the table over the
covered prefix with the rest folded onto it.** That is what these say.

They are deliberately only the equations. No builder is changed, nothing in
`PackedColumns`, `CompactKeys`, `StoreRd` or `DerivedRead` is edited, and no
pipeline is forked: a cache -- mine beside P5's, or theirs if they would rather
own it -- reads the covered table from disk, folds the changes after it with
exactly the step each builder uses, and these equations say the result is what a
rebuild would produce.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

/-- One step of `KeyEnv.buildMap`. -/
def buildStep {β} (f : Nat → Option β) (m : Std.HashMap Nat β) (k : Nat) : Std.HashMap Nat β :=
  match f k with
  | some v => m.insert k v
  | none => m

/-- **`buildMap` over a prefix and the rest**: the rest folded onto the prefix's map. -/
theorem buildMap_split {β} (f : Nat → Option β) (pre tail : List Nat) :
    KeyEnv.buildMap f (pre ++ tail) = tail.foldl (buildStep f) (KeyEnv.buildMap f pre) := by
  unfold KeyEnv.buildMap buildStep
  rw [List.foldl_append]
  rfl

/-- **The key cache of the covered prefix, extended over the rest.** -/
theorem makeKeys_split (get : Nat → Option CObj) (pre tail : List Nat) :
    makeKeys get (pre ++ tail) =
      ⟨tail.foldl (buildStep fun i => (get i).map changeKeys) (makeKeys get pre).entries⟩ := by
  unfold makeKeys
  rw [buildMap_split]

/-- **The dependency index of the covered prefix, extended over the rest.** -/
theorem depIndex_split (get : Nat → Option CObj) (pre tail : List Nat) :
    depIndex get (pre ++ tail) =
      tail.foldl (buildStep fun i => (get i).map (·.deps)) (depIndex get pre) := by
  unfold depIndex
  rw [buildMap_split]

/-- One step of `ancIndexScan`. -/
def ancScanStep (get : Nat → Option CObj) (a : Std.HashMap Nat NSet) (i : Nat) :
    Std.HashMap Nat NSet :=
  match get i with
  | some o => ancStep a o
  | none => a

/-- **The ancestor index of the covered prefix, extended over the rest.** -/
theorem ancIndexScan_split (get : Nat → Option CObj) (pre tail : List Nat) :
    ancIndexScan get (pre ++ tail) = tail.foldl (ancScanStep get) (ancIndexScan get pre) := by
  unfold ancIndexScan ancScanStep
  rw [List.foldl_append]
  rfl

/-- One step of `makePackedColumns`. -/
def packedColumnsStep (get : Nat → Option CObj) (rows : PackedColumns) (c : Nat) : PackedColumns :=
  ((get c).toList.flatMap objOps).foldl (packedColumnStep packedBase) rows

/-- **The packed op columns of the covered prefix, extended over the rest.** The
columns are indexed by op id, so the array the fold starts from is the covered
prefix's, not a fresh one. -/
theorem makePackedColumns_split (get : Nat → Option CObj) (pre tail : List Nat) (limit : Nat) :
    makePackedColumns get (pre ++ tail) limit =
      tail.foldl (packedColumnsStep get) (makePackedColumns get pre limit) := by
  unfold makePackedColumns packedColumnsStep
  rw [List.foldl_append]

/-- **The op table of the covered prefix, extended over the rest**: both of its
columns append, so the kept rows stay as they are and the new changes' rows go
after them (`opTableScan` is two `filterMap`s over the order). -/
theorem opTableScan_split (get : Nat → Option CObj) (pre tail : List Nat) :
    (opTableScan get (pre ++ tail)).rows.toList =
        (opTableScan get pre).rows.toList ++ (opTableScan get tail).rows.toList ∧
      (opTableScan get (pre ++ tail)).order =
        (opTableScan get pre).order ++ (opTableScan get tail).order := by
  unfold opTableScan
  refine ⟨?_, ?_⟩ <;> simp only [List.filterMap_append]

#print axioms buildMap_split
#print axioms makeKeys_split
#print axioms depIndex_split
#print axioms ancIndexScan_split
#print axioms makePackedColumns_split
#print axioms opTableScan_split

end Mochi.Foot
