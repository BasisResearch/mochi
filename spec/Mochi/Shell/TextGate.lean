import Mochi.Remote.TextGate
import Mochi.Impl.Agent.ReplyEffect

namespace Mochi.Shell.TextGate
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Remote

/-- Use the server's check on the exact sampled input, before planning. -/
def check (cmd : ACmd) (inp : InputB) : Option (List Action) :=
  (Mochi.Remote.TextGate.findingB (.agent cmd inp)).map fun v =>
    failA cmd.json (Mochi.Remote.TextGate.message v)

theorem check_no_effect {cmd : ACmd} {inp : InputB} {acts : List Action}
    (h : check cmd inp = some acts) : NoEffect acts := by
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact noEffect_of_replyOnly (failA_replyOnly _ _)

end Mochi.Shell.TextGate
