import Mochi.Foot.TreeQueryCold

namespace Mochi.Remote.LoadedFlags
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

/-- Share the writer index across a flags pass over an already loaded snapshot. -/
@[noinline] def reader (st : FState) : Rd :=
  let writers := writersIx st
  { Rd.ofState st with writers := fun p => writers.getD p [] }

theorem reader_eq (st : FState) : reader st = Rd.ofState st := rfl

@[noinline] def fromState (st : FState) : Option (List (ChangeId × List Flag)) :=
  let R := reader st
  let cache := makeKeys R.obj R.storeOrder.toList
  TreeQueryCold.cold cache R

theorem fromState_sound {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {rows : List (ChangeId × List Flag)} (hr : fromState st = some rows) :
    TabOK st rows := by
  unfold fromState at hr
  rw [reader_eq] at hr
  let R := Rd.ofState st
  let cache := makeKeys R.obj R.storeOrder.toList
  have hc : cache.Valid R := makeKeys_valid _ _ R rfl
  rw [TreeQueryCold.cold_eq I (ofState_agrees st) cache hc,
    ConflictsCold.cold_eq cache R] at hr
  exact ColdRows.cold_sound hl I (ofState_agrees st) cache hc rows hr

theorem fromState_eq_bootRows {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {rows : List (ChangeId × List Flag)} (hr : fromState st = some rows) :
    rows = bootRows (storeOf st) (mainOf st) := by
  rw [bootRows_eq]
  exact (fromState_sound hl I hr).2

/-- Evaluate compatibility only when direct reads cannot certify the rows. -/
def withFallback (st : FState) (fallback : Unit → List (ChangeId × List Flag)) :
    List (ChangeId × List Flag) :=
  match fromState st with
  | some rows => rows
  | none => fallback ()

theorem withFallback_eq {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (fallback : Unit → List (ChangeId × List Flag))
    (hf : fallback () = bootRows (storeOf st) (mainOf st)) :
    withFallback st fallback = bootRows (storeOf st) (mainOf st) := by
  unfold withFallback
  cases h : fromState st with
  | none => exact hf
  | some rows => exact fromState_eq_bootRows hl I h

#print axioms fromState_eq_bootRows
#print axioms withFallback_eq
#print axioms reader_eq
#print axioms fromState_sound
end Mochi.Remote.LoadedFlags
