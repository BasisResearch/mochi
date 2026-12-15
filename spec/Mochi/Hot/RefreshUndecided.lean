import Mochi.Hot.BaseScanIndexed

/-! A request-local thunk retains main's conflict-presence scan, so the initial
refresh check and the final side-writes check share it. The record boundary
keeps Lean's arity expansion from allocating the thunk inside every lookup. -/
namespace Mochi.Impl.Agent.RefreshUndecided
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

structure Cache where
  st : FState
  current : Thunk (Option (ChangeId × List (Nat × List String)))

@[noinline] def prepare (st : FState) : Cache :=
  ⟨st, Thunk.mk fun _ => match st.frontier with
    | [h] => some (h, BaseScan.undecided st (some h) [])
    | _ => none⟩

def Cache.get (c : Cache) (n : ChangeId) : List (Nat × List String) :=
  match c.current.get with
  | some (h, us) => if n == h then us else BaseScan.undecided c.st (some n) []
  | none => BaseScan.undecided c.st (some n) []

theorem prepare_eq (st : FState) (n : ChangeId) :
    (prepare st).get n = BaseScan.undecided st (some n) [] := by
  unfold Cache.get prepare
  cases hf : st.frontier with
  | nil => rfl
  | cons h hs =>
    cases hs with
    | nil =>
      dsimp only [Thunk.get]
      split
      · next he => have h := eq_of_beq he; subst n; rfl
      · rfl
    | cons h2 hs => rfl

end Mochi.Impl.Agent.RefreshUndecided
