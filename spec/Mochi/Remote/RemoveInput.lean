import Mochi.Impl.Agent.WsRemove
import Mochi.Remote.ReqB
import Mochi.Remote.Daemon

/-! Status needs the whole workspace. Its removal continuation only
observes the base marker and the event clock. -/
namespace Mochi.Remote.RemoveInput
open Mochi.Impl Mochi.Impl.Agent Mochi.Impl.Fast

def make (base : ByteArray) (now : Nat) : InputB := { base, now }

/-- Keep admission on the full input. Project only the continuation.
This preserves the complete action list, including failures and the audit event. -/
theorem command_eq (discard json : Bool) (ws : String) (i : InputB)
    (o l : Bytes) (st : FState) :
    WsRemove.command discard json ws (WsRemove.statusOn ws i.toInput st)
      (fun _ => runAOn (.wsRm ws json) (make i.base i.now).toInput o l st) =
    WsRemove.runOn discard (.wsRm ws json) i.toInput o l st := rfl

/-- Sending this smaller input to an existing daemon produces the same
server effects and client response on every snapshot. -/
theorem plan_eq (now : Nat) (json : Bool) (ws : String) (i : InputB) (s : Snap) :
    planOn now (.agent (.wsRm ws json) (make i.base i.now).toInput) s =
    planOn now (.agent (.wsRm ws json) i.toInput) s := by
  simp only [planOn, agentOn]
  cases s.st <;> rfl

#print axioms command_eq
#print axioms plan_eq
end Mochi.Remote.RemoveInput
