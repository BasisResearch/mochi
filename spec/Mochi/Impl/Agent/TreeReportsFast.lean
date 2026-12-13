import Mochi.Impl.Agent.Dropped
import Mochi.Impl.Fast.TreeFast

/-! Exact indexed variants of the lenient tree and its conflict list.
The reference also accepts malformed op sets; no validity assumption is used. -/
namespace Mochi.Impl.Agent
open Mochi.Impl Mochi.Impl.TreeK Mochi.Tree

/-- Entries grouped by their location, in original order. -/
def locationGroups (t : List (Inode × Loc)) : Std.HashMap Loc (List (Inode × Loc)) :=
  t.foldr (fun e m => m.insert e.2 (e :: m.getD e.2 [])) ∅

theorem locationGroups_get (t : List (Inode × Loc)) (p : Loc) :
    (locationGroups t).getD p [] = t.filter (fun e => e.2 == p) := by
  induction t with
  | nil => simp [locationGroups]
  | cons e t ih =>
    simp only [locationGroups, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : e.2 = p
    · simp [h, ih]
    · have hb : (e.2 == p) = false := beq_eq_false_iff_ne.2 h
      simp [hb, ih]

theorem locationGroups_any (t : List (Inode × Loc)) (p : Loc)
    (q : Inode × Loc → Bool) :
    ((locationGroups t).getD p []).any q = t.any (fun e => e.2 == p && q e) := by
  rw [locationGroups_get, List.any_filter]

/-- Group operations by inode before finding the lenient places. -/
def lenientPlacesG (ops : List Tree.Op) : List (Inode × Loc) :=
  let G := groups ops
  (dedupN ∅ (ops.map Op.inode)).filterMap fun f => match placeOfF G f with
    | some (some l) => some (f, l)
    | _ => none

theorem lenientPlacesG_eq (ops : List Tree.Op) : lenientPlacesG ops = lenientPlaces ops := by
  simp only [lenientPlacesG, lenientPlaces, ← support_eq, placeOfF_eq]
  rfl

/-- The same conflict ids in the same order, using indexed root and location tests. -/
def treeConflictsG (ops : List Tree.Op) : List Inode :=
  let G := groups ops
  let fs := dedupN ∅ (ops.map Op.inode)
  let t := lenientPlacesG ops
  let R := growS t (t.length + 1) ∅
  let locs := locationGroups t
  (fs.filter fun f => placeOfF G f == none) ++
    (t.filter fun e => !R.contains e.1 ||
      (locs.getD e.2 []).any (fun e' => e'.1 != e.1)).map (·.1)

theorem treeConflictsG_eq (ops : List Tree.Op) : treeConflictsG ops = treeConflicts ops := by
  have hr := growS_eq (lenientPlaces ops) ((lenientPlaces ops).length + 1) ∅ []
    (by intro x; simp)
  simp only [treeConflictsG, treeConflicts, lenientPlacesG_eq, ← support_eq,
    placeOfF_eq, hr, locationGroups_any]

/-- Preserve the exact rooted entries and clash suffixes, with indexed lookups. -/
def lenientTreeG (ops : List Tree.Op) : List (Inode × Loc) :=
  let t := lenientPlacesG ops
  let R := growS t (t.length + 1) ∅
  let locs := locationGroups t
  (t.filter fun e => R.contains e.1).map fun e =>
    if (locs.getD e.2 []).any (fun e' => e'.1 < e.1)
    then (e.1, (e.2.1, clashName e.2.2 e.1)) else e

theorem lenientTreeG_eq (ops : List Tree.Op) : lenientTreeG ops = lenientTree ops := by
  have hr := growS_eq (lenientPlaces ops) ((lenientPlaces ops).length + 1) ∅ []
    (by intro x; simp)
  simp only [lenientTreeG, lenientTree, lenientPlacesG_eq, hr, locationGroups_any]

/-- Compile the old public report through its exact indexed implementation. -/
@[csimp] theorem treeConflicts_eq_G : @treeConflicts = @treeConflictsG := by
  funext ops
  exact (treeConflictsG_eq ops).symm

@[csimp] theorem lenientTree_eq_G : @lenientTree = @lenientTreeG := by
  funext ops
  exact (lenientTreeG_eq ops).symm

end Mochi.Impl.Agent
