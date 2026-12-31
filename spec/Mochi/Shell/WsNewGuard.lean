import Mochi.Shell.Retry
import Mochi.Impl.Agent.WsNewGuard

/-! Trusted audit-file I/O, shared by local commands and both daemon readers.
The caller holds the store lock / commit lane until the admitted command has
performed its server events. Speculative plans must never call this check in
place of the final check in that lane. -/
namespace Mochi.Shell.WsNewGuard
open Mochi.Impl.Agent Mochi.Impl.Agent.WsNewGuard

private theorem registry_append (xs ys : List String) (rs : List Workspaces.Row) :
    registryGo (xs ++ ys) rs = (registryGo xs rs).bind (registryGo ys) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, registryGo]
    split
    · exact ih _
    · split
      · exact ih _
      · rfl

-- Hold complete lines only. A partial last line may change on append.
private structure Prefix where
  lines : List String
  rows : List Workspaces.Row
  valid : registryGo lines [] = some rows

private def extend (prev : Prefix) (lines : List String) : Option (List Workspaces.Row) :=
  let tail := lines.drop prev.lines.length
  if lines == prev.lines ++ tail then registryGo tail prev.rows else registryGo lines []

private theorem extend_eq (prev : Prefix) (lines : List String) :
    extend prev lines = registryGo lines [] := by
  unfold extend
  dsimp only
  split
  · next h =>
    conv => rhs; rw [eq_of_beq h, registry_append, prev.valid]
    rfl
  · rfl

private instance : Inhabited Prefix := ⟨⟨[],[],rfl⟩⟩

private initialize cached : IO.Ref Prefix ← IO.mkRef ⟨[],[],rfl⟩

-- Every call reads the current file under the original lock. Rewrites,
-- truncation and malformed suffixes must behave like a fresh parse.
private def current (log : String) : IO (Option (List Workspaces.Row)) := do
  let lines := log.splitOn "\n"
  let prev ← cached.get
  match h : extend prev lines.dropLast with
  | none => return none
  | some rs =>
    cached.set ⟨lines.dropLast, rs, (extend_eq prev _).symm.trans h⟩
    return registryGo lines.getLast?.toList rs

def check (adopt : Bool) (cmd : ACmd) : IO (Option (List Mochi.Impl.Cli.Action)) := do
  match cmd with
  | .wsNew .. =>
    let rows ← try
      let log ← try Fs.readFile eventsFile catch
        | .noFileOrDirectory .. => pure ""
        | e => throw e
      current log
      catch _ => pure none
    return Mochi.Impl.Agent.WsNewGuard.refusal adopt cmd rows
  | _ => return none

end Mochi.Shell.WsNewGuard
