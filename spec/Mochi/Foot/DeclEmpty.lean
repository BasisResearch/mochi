import Mochi.Foot.ReplyRead

/-! With no touched line IDs, neither written nor used declarations exist.
Avoid constructing the view's declaration table in that exact case. -/
namespace Mochi.Foot.DeclEmpty
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem reads_nil (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat)
    (ht : touched c = []) : ReplyRd.declReadsV v c span = [] := by
  have hp (i : Nat) : (((ReplyRd.declsV v)[i]?).map fun d =>
      d.ids.any (· ∈ ([] : List Nat))).getD false = false := by
    cases (ReplyRd.declsV v)[i]? <;> simp
  have hw : ((List.range (ReplyRd.declsV v).length).filter fun i =>
      (((ReplyRd.declsV v)[i]?).map fun d => d.ids.any (· ∈ ([] : List Nat))).getD false) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _
    exact Bool.eq_false_iff.mp (hp i)
  simp only [ReplyRd.declReadsV,ht,hw,List.filterMap_nil,List.flatMap_nil,
    List.eraseDups_nil,List.filter_nil,List.flatten_nil,List.append_nil]

def fast (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) : List (Nat × String) :=
  if (touched c).isEmpty then [] else ReplyRd.declReadsV v c span

theorem fast_eq (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) :
    fast v c span = ReplyRd.declReadsV v c span := by
  unfold fast
  split
  · next h => exact (reads_nil v c span (by simpa using h)).symm
  · rfl

@[csimp] theorem reads_eq_fast : @ReplyRd.declReadsV = @fast := by
  funext v c span
  exact (fast_eq v c span).symm

#print axioms reads_nil
#print axioms fast_eq
#print axioms reads_eq_fast
end Mochi.Foot.DeclEmpty
