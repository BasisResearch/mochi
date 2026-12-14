import Mochi.Hot.ItemsC
import Init.Data.List.Sort.Lemmas

/-! Enumerate live file inodes instead of every operation id. The result still
has the reference's numeric order, duplicate removal and strict inode bound. -/
namespace Mochi.Impl.Agent.LiveConflicts
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Forge

def listed (n : Nat) (fs : List Nat) : List Nat :=
  ((dedupH fs).mergeSort (fun a b => a ≤ b)).filter (fun f => f < n)

theorem listed_eq (n : Nat) (fs : List Nat) :
    listed n fs = (List.range n).filter (fun f => fs.contains f) := by
  have hn : (dedupH fs).Nodup := by rw [dedupH_eq]; exact Mochi.Impl.TreeK.FlattenProof.nodup_eraseDups' fs
  have hs : ((dedupH fs).mergeSort (fun a b => a ≤ b)).Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort
      (le := fun a b : Nat => a ≤ b)
      (fun a b c hab hbc => by simpa only [decide_eq_true_eq] using Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (fun a b => by simpa using Nat.le_total a b) (dedupH fs)
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba)
    (hs.filter _) (List.pairwise_le_range.filter _)
  apply (List.perm_ext_iff_of_nodup
    (((List.mergeSort_perm _ _).nodup_iff.mpr hn).filter _) (List.nodup_range.filter _)).2
  intro f
  simp only [List.mem_filter, List.mem_mergeSort, dedupH_eq,
    List.mem_eraseDups, decide_eq_true_iff, List.mem_range, List.contains_iff_mem]
  exact and_comm

def bound (S : List (Change R)) : Nat :=
  S.foldl (fun m c => c.edits.foldl (fun n e => (BuiltBase.editIds e).foldl max n) m) 0 + 1

theorem bound_eq (S : List (Change R)) : bound S = BuiltBase.nidOf S := by
  simp only [bound, BuiltBase.nidOf, List.foldl_flatMap]

def fromFiles (src : Repo.Src) (fo : Option (List (Nat × List String))) : List Nat :=
  match fo with
  | some fs => (listed (bound src.store) (fs.map (·.1))).filter (fun f => (src.doc f).isNone)
  | none => Repo.conflictedInodes src

theorem from_eq (src : Repo.Src) (fo : Option (List (Nat × List String))) :
    fromFiles src fo = match fo with
      | some fs => (Repo.conflictedInodes src).filter (fun f => fs.any (·.1 == f))
      | none => Repo.conflictedInodes src := by
  cases fo with
  | none => rfl
  | some fs =>
    simp only [fromFiles, listed_eq, bound_eq, Repo.conflictedInodes, List.filter_filter]
    apply List.filter_congr
    intro f _
    have hm : (fs.map (·.1)).contains f = fs.any (·.1 == f) := by
      simp only [List.contains_map]
      apply List.any_congr rfl
      intro x
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq]
      exact eq_comm
    rw [hm, Bool.and_comm]

def conflicts (src : Repo.Src) : List Nat := fromFiles src (Repo.files src)

theorem conflicts_eq (src : Repo.Src) : conflicts src = Repo.conflicts src := by
  rw [conflicts, from_eq]
  rfl

end Mochi.Impl.Agent.LiveConflicts
