import Mochi.Impl.Fast.SnapshotFast

/-!
# Index tree names for snapshots and landing reports

`readKeys` flattens the tree once, then recomputes every candidate inode's
path for each requested read. A landing of a built Lean file can name
hundreds of imports. Keep the first inode for each path in a hash map;
missing paths, repeated read names and unflattenable trees have exactly the
old result (`readKeysIndexed_eq`), without a well-formedness hypothesis.

`liveFiles` also scans all ops for each inode's kind and walks a list for
each parent lookup. The same two exact maps replace those scans in
`liveFilesIndexed`. Callers still decide how often to enumerate their tree;
this module changes only the cost of one enumeration.
-/
namespace Mochi.Impl.Fast
open Mochi Mochi.Impl Mochi.Impl.TreeK

@[noinline] def readKeysIndexed (tops : List Tree.Op) (names : List (List String)) : List Path :=
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t =>
    let tm := firstMap t
    let paths := firstMap (t.filterMap fun e =>
      (pathOfM tm (t.length + 1) (.inode e.1)).map fun p => (p, fileKey e.1))
    names.map fun q => observedKey q paths[q]?

theorem lookup_named {α β γ : Type} [BEq β] [LawfulBEq β]
    (name : α → Option β) (value : α → γ) (q : β) (xs : List α) :
    (xs.filterMap (fun e => (name e).map fun p => (p,value e))).lookup q =
      (xs.find? fun e => name e == some q).map value := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.find?_cons]
    cases hn : name x with
    | none => simpa [hn] using ih
    | some p =>
      by_cases h : p = q
      · subst p; simp
      · have hpq : (p == q) = false := beq_eq_false_iff_ne.2 h
        have hqp : (q == p) = false := beq_eq_false_iff_ne.2 (Ne.symm h)
        simpa only [Option.map_some, Option.some_beq_some, hpq, hqp, List.lookup_cons,
          Bool.false_eq_true, ite_false] using ih

theorem readKeysIndexed_eq (tops : List Tree.Op) (names : List (List String)) :
    readKeysIndexed tops names = readKeys tops names := by
  unfold readKeysIndexed readKeys
  cases ht : TreeK.flatten ⟨tops⟩ with
  | none => rfl
  | some t =>
    simp only [pathOfM_eq, firstMap_get]
    apply congrArg (fun f => names.map f)
    funext q
    apply congrArg (observedKey q)
    exact lookup_named (fun e : Tree.Inode × Tree.Loc => pathOf t (t.length+1) (.inode e.1))
      (fun e => fileKey e.1) q t

/-- Enumerate files using one kind map and one parent map per tree. -/
@[noinline] def liveFilesIndexed (ops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc)) :
    List (Tree.Inode × List String) :=
  let km := kindMapT ops
  let tm := firstMap t
  t.filterMap fun (f, _) =>
    if Tree.isFileK km[f]? = true then (pathOfM tm (t.length + 1) (.inode f)).map (f, ·) else none

/-- Preserve order, duplicate-inode precedence, missing parents and the exact fuel bound. -/
theorem liveFilesIndexed_eq (ops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc)) :
    liveFilesIndexed ops t = liveFiles ops t := by
  simp only [liveFilesIndexed, liveFiles, kindMapT_get, pathOfM_eq]

@[csimp] theorem liveFiles_eq_indexed : @liveFiles = @liveFilesIndexed := by
  funext ops t
  exact (liveFilesIndexed_eq ops t).symm

/-- Compile byte-array snapshots with the exact indexed read set. -/
@[csimp] theorem readKeys_eq_indexed : @readKeys = @readKeysIndexed := by
  funext tops names
  exact (readKeysIndexed_eq tops names).symm

#print axioms liveFilesIndexed_eq
#print axioms liveFiles_eq_indexed
#print axioms lookup_named
#print axioms readKeysIndexed_eq
#print axioms readKeys_eq_indexed
end Mochi.Impl.Fast
