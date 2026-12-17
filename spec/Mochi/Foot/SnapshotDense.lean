import Mochi.Foot.SnapshotJoinMemo

/-! A historical checkout shares its dependency schedule across files. Dense
slots replace per-file hash-map updates when all scheduled IDs fit the checked
bound. Arbitrary schedules retain the original map fallback. -/
namespace Mochi.Foot.SnapshotDense
open Mochi Mochi.Impl Mochi.Impl.Fast
open SnapshotJoinMemo

def step (cache : KeyCache) (R : Rd) (p : Path) (writers : Std.HashSet Nat)
    (a : Array G) (work : Nat × List Nat) : Array G :=
  let x := merge R (fun d => a[d]?.getD empty) work.2
  a.setIfInBounds work.1 (if writers.contains work.1 then own cache R work.1 p x else x)

theorem step_size (cache R p writers a work) :
    (step cache R p writers a work).size = a.size := by
  simp only [step,Array.size_setIfInBounds]

theorem step_rel (cache : KeyCache) (R : Rd) (p : Path) (writers : Std.HashSet Nat)
    (a : Array G) (m : Std.HashMap Nat G)
    (h : ∀ j, a[j]?.getD empty = m.getD j empty) (i : Nat) (hi : i < a.size) :
    ∀ j, (step cache R p writers a (i,cachedDeps cache R i))[j]?.getD empty =
      (SnapshotJoinMemo.step cache R p writers m i).getD j empty := by
  intro j
  have hg : (fun d => a[d]?.getD empty) = (fun d => m.getD d empty) := funext h
  simp only [step,SnapshotJoinMemo.step,Array.getElem?_setIfInBounds,Std.HashMap.getD_insert]
  by_cases hij : i = j
  · subst j
    simp only [hi,ite_true,beq_self_eq_true,Option.getD_some,hg]
  · simpa only [hij,ite_false,beq_eq_false_iff_ne.mpr hij,Bool.false_eq_true] using h j

theorem fold_rel (cache : KeyCache) (R : Rd) (p : Path) (writers : Std.HashSet Nat)
    (xs : List Nat) (a : Array G) (m : Std.HashMap Nat G)
    (h : ∀ j, a[j]?.getD empty = m.getD j empty)
    (hb : ∀ i ∈ xs, i < a.size) :
    ∀ j, ((xs.map (fun i => (i,cachedDeps cache R i))).foldl (step cache R p writers) a)[j]?.getD empty =
      (xs.foldl (SnapshotJoinMemo.step cache R p writers) m).getD j empty := by
  induction xs generalizing a m with
  | nil => exact h
  | cons i xs ih =>
    simp only [List.map_cons,List.foldl_cons]
    exact ih _ _ (step_rel cache R p writers a m h i (hb i List.mem_cons_self))
      (by intro j hj; rw [step_size]; exact hb j (List.mem_cons_of_mem i hj))

@[noinline] def schedule (cache : KeyCache) (R : Rd) (n : Nat) : Option (List (Nat × List Nat)) :=
  let xs := SnapshotPrefix.through R.main.toList n
  if n < 65536 ∧ xs.all (fun i => i < n + 1) then
    some (xs.map (fun i => (i,cachedDeps cache R i)))
  else none

def run (cache : KeyCache) (R : Rd) (n : Nat)
    (work : Option (List (Nat × List Nat))) (p : Path) : G :=
  match work with
  | some work => (work.foldl (step cache R p (Std.HashSet.ofList (R.writers p)))
      (Array.replicate (n + 1) empty))[n]?.getD empty
  | none => (SnapshotJoinMemo.tableAt cache R p n).getD n empty

@[noinline] def prepare (cache : KeyCache) (R : Rd) (n : Nat) : Path → G :=
  run cache R n (schedule cache R n)

theorem prepare_eq (cache : KeyCache) (R : Rd) (n : Nat) (p : Path) :
    prepare cache R n p = (SnapshotJoinMemo.tableAt cache R p n).getD n empty := by
  by_cases hb : n < 65536 ∧ (SnapshotPrefix.through R.main.toList n).all (fun i => i < n + 1) = true
  · simp only [prepare,schedule,hb,ite_true,run]
    apply fold_rel
    · intro j
      simp only [Array.getElem?_replicate,Std.HashMap.getD_empty]
      split <;> rfl
    · intro i hi
      simp only [Array.size_replicate]
      exact of_decide_eq_true ((List.all_eq_true.mp hb.2) i hi)
  · simp only [prepare,schedule,hb,ite_false,run]

theorem run_schedule_eq (cache : KeyCache) (R : Rd) (n : Nat) (p : Path) :
    run cache R n (schedule cache R n) p =
      (SnapshotJoinMemo.tableAt cache R p n).getD n empty :=
  prepare_eq cache R n p

#print axioms step_size
#print axioms step_rel
#print axioms fold_rel
#print axioms prepare_eq
#print axioms run_schedule_eq
end Mochi.Foot.SnapshotDense
