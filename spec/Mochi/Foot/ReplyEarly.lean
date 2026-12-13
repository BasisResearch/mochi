import Mochi.Foot.ReplyScan
namespace Mochi.Foot.ReplyRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def witnessesEarly (R : Rd) (inM : ChangeId → Bool) (c : Change Mochi.Impl.R) (P : ChangeId → Bool)
    (rs : List (Nat × String)) : List (ChangeId × List String) :=
  if rs.isEmpty then [] else witnesses R inM c P rs

theorem witnesses_nil (R inM c P) : witnesses R inM c P [] = [] := by
  simp only [witnesses,scan]
  apply List.filterMap_eq_nil_iff.2
  intro i hi
  cases R.obj i <;> simp

@[csimp] theorem witnesses_eq_early : @witnesses = @witnessesEarly := by
  funext R inM c P rs
  cases rs with
  | nil => exact witnesses_nil R inM c P
  | cons x xs => rfl
end Mochi.Foot.ReplyRd
