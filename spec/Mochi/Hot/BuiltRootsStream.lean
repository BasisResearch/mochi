import Mochi.Hot.LandB

/-! Compare the workspace bytes in place when discovering changed Lean roots.
The complete root list, including duplicates and order, is unchanged. -/
namespace Mochi.Impl.Agent.BuiltRootsStream
open Mochi.Impl Mochi.Impl.Fast

def roots (read : List String → Option (List Bytes)) (files : WorkspaceB) : List (List String) :=
  (files.filter fun (p, b) => Search.isLeanPath p &&
    match read p with
    | none => true
    | some ls => !eqLinesB ls b).map (·.1)

theorem roots_eq (read : List String → Option (List Bytes)) (files : WorkspaceB) :
    roots read files = builtRootsB read files := by
  unfold roots builtRootsB
  congr 1
  apply List.filter_congr
  intro x hx
  cases hr : read x.1 with
  | none => simp [hr]
  | some ls =>
    simp only [hr, eqLinesB_eq]
    congr 1
    by_cases he : ls = splitLines x.2.toList <;> simp [he]

@[csimp] theorem builtRootsB_eq_stream : @builtRootsB = @roots := by
  funext read files
  exact (roots_eq read files).symm

/-- The same streaming comparison with the base lines also held as arrays. -/
def go (b cur : ByteArray) (rest : List ByteArray) (i j : Nat) : Bool :=
  if h : i < b.size then
    let x := b[i]
    if x == nl then decide (cur.size ≤ j) && (match rest with
      | l :: r => go b l r (i+1) 0
      | [] => false)
    else if h : j < cur.size then cur[j] == x && go b cur rest (i+1) (j+1)
      else false
  else decide (cur.size ≤ j) && rest.isEmpty
termination_by b.size - i

theorem drop_empty (b : ByteArray) (i : Nat) :
    (b.toList.drop i).isEmpty = decide (b.size ≤ i) := by
  apply Bool.eq_iff_iff.2
  simp [List.drop_eq_nil_iff]

theorem go_eq (b cur : ByteArray) (rest : List ByteArray) (i j : Nat) :
    go b cur rest i j = eqGo (cur.toList.drop j) (rest.map ByteArray.toList) (b.toList.drop i) := by
  induction h : b.size - i using Nat.strongRecOn generalizing cur rest i j with
  | _ n ih =>
    unfold go
    split
    · rename_i hi
      rw [BA.drop_cons b hi]
      simp only [eqGo]
      have ih' := fun cur rest j => ih (b.size - (i+1)) (by omega) cur rest (i+1) j rfl
      split
      · cases rest with
        | nil => simp
        | cons l r => simp only [List.map_cons, ih', List.drop_zero, drop_empty]
      · split
        · rename_i hj
          rw [BA.drop_cons cur hj]
          simp only [eqGo, ih']
        · rename_i hj
          rw [List.drop_eq_nil_of_le (by simp; omega)]
    · rename_i hi
      have hb : b.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
      simp only [hb, eqGo, drop_empty, List.isEmpty_map]

def same (ls : List ByteArray) (b : ByteArray) : Bool :=
  match ls with
  | [] => false
  | l :: r => go b l r 0 0

theorem same_eq (ls : List ByteArray) (b : ByteArray) :
    same ls b = eqLinesB (ls.map ByteArray.toList) b := by
  cases ls with
  | nil => rfl
  | cons l r => simp only [same, eqLinesB, List.map_cons, eqGoB_eq, go_eq, List.drop_zero]

def rootsA (read : List String → Option (List ByteArray)) (files : WorkspaceB) : List (List String) :=
  (files.filter fun (p,b) => Search.isLeanPath p &&
    match read p with | none => true | some ls => !same ls b).map (·.1)

theorem rootsA_eq (read : List String → Option (List ByteArray)) (files : WorkspaceB) :
    rootsA read files = roots (fun p => (read p).map (List.map ByteArray.toList)) files := by
  unfold rootsA roots
  congr 1
  apply List.filter_congr
  intro x hx
  cases hr : read x.1 <;> simp only [hr, Option.map_none, Option.map_some, same_eq]

def cache (v : FView) : Thunk (Std.HashMap (List String) (Unit → Option (List ByteArray))) :=
  let fs := Thunk.mk fun _ =>
    let tops := (v.get treePath).treeOps.toList
    match TreeK.flatten ⟨tops⟩ with | none => [] | some t => liveFiles tops t
  PathCache.contents fs (fun f => (v.fileLinesA f).map fun ls => ls.map Prod.snd)

theorem cache_lookup (v : FView) (p : List String) :
    (PathCache.lookup (cache v) p).map (List.map ByteArray.toList) = fileAt v p := by
  simp only [cache, PathCache.contents_eq, Thunk.get, fileAt]
  cases ht : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    cases hf : (liveFiles (v.get treePath).treeOps.toList t).find? (·.2 == p) with
    | none => rfl
    | some fp =>
      simp only [Option.bind_some, fileLines_A, Option.map_map]
      congr 1
      funext ls
      simp only [Function.comp_def, List.map_map, BA.entL]

#print axioms roots_eq
#print axioms go_eq
#print axioms cache_lookup
end Mochi.Impl.Agent.BuiltRootsStream
