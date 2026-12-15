import Mochi.Impl.Agent.WsNewGuard

/-! Trusted audit-file I/O, shared by local commands and both daemon readers.
The caller holds the store lock / commit lane until the admitted command has
performed its server events. Speculative plans must never call this check in
place of the final check in that lane. -/
namespace Mochi.Shell.WsNewGuard
open Mochi.Impl.Agent

def check (adopt : Bool) (cmd : ACmd) : IO (Option (List Mochi.Impl.Cli.Action)) := do
  match cmd with
  | .wsNew .. =>
    let rows ← try
      let log ← try IO.FS.readFile eventsFile catch
        | .noFileOrDirectory .. => pure ""
        | e => throw e
      pure (Mochi.Impl.Agent.WsNewGuard.registry log)
      catch _ => pure none
    return Mochi.Impl.Agent.WsNewGuard.refusal adopt cmd rows
  | _ => return none

end Mochi.Shell.WsNewGuard
