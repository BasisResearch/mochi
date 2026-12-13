import Mochi.Impl.Fast.CkptB

namespace Mochi.Impl.Fast
open Mochi.Impl Mochi.Impl.Cli

def FObjs.getCObjB (s : FObjs) (h : Cli.Hash) : Option CObj :=
  (s.get h).bind cobjB.decode

theorem FObjs.getCObjB_eq (s : FObjs) (h : Cli.Hash) :
    s.getCObjB h = s.getObj cobjC h := by
  unfold getCObjB getObj
  cases s.get h with
  | none => rfl
  | some b => exact cobjB.decode_eq b

def FState.replayCObjB (st : FState) : Record Cli.Hash → Except String FState
  | .submit h => do
    let some o := st.objs.getCObjB h | throw s!"missing or undecodable object"
    let some s := st.submit o | throw s!"duplicate change {o.id}"
    pure { s with log := st.log ++ [.submit h] }
  | .land c => do
    let some s := st.land c | throw s!"cannot land change {c}"
    pure { s with log := st.log ++ [.land c] }

theorem FState.replayCObjB_eq : @FState.replayCObjB = @FState.replay := by
  funext st r
  cases r <;> simp only [replayCObjB, replay, FObjs.getCObjB_eq] <;> rfl

/-- Compile the existing replay with the array decoder. The whole state,
including errors and logs, remains exactly the reference replay. -/
@[csimp] theorem FState.replay_eq_CObjB : @FState.replay = @FState.replayCObjB :=
  FState.replayCObjB_eq.symm

#print axioms FObjs.getCObjB_eq
#print axioms FState.replayCObjB_eq
#print axioms FState.replay_eq_CObjB
end Mochi.Impl.Fast
