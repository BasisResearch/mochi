import Mochi.Impl.Agent.ProjectGuard

/-! The shell half of C27-R-cross-project-land: read what the workspace recorded, and
hand it to the proved comparison. No policy lives here -- `Impl.Agent.ProjectGuard`
decides, this only does the IO. -/
namespace Mochi.Shell.ProjectGuard
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent

/-- The project identity a workspace records, beside `.mochi/remote`. Written by
`workspace new` against a server that reports one; absent on every workspace made
before that, which is why the URL is the fallback. -/
def projectFile : String := "project"

/-- `claim` and `release` name a workspace but are not in `ACmd.dir?`, and they write
(they land a merge-heads note), so they are guarded too. -/
def wsDirOf : ACmd → Option String
  | .claim _ ws _ => some (wsDir ws)
  | .release _ ws _ => some (wsDir ws)
  | cmd => cmd.dir?

def readMark (dir : String) : IO Mochi.Impl.Agent.ProjectGuard.Mark := do
  let rd (n : String) : IO (Option String) := do
    let f : System.FilePath := (dir : System.FilePath) / mochiDir / n
    if ← f.pathExists then
      let s := (← IO.FS.readFile f).trimAscii.toString
      if !s.isEmpty then return some s
      else return none
    else return none
  return ⟨← rd projectFile, ← rd "remote"⟩

/-- **The check, before any planning.** `none` means carry on. Reads are never refused:
inspecting another project is harmless, and `workspace status --remote` is how this bug
was diagnosed in the first place. `workspace new` is not refused either -- its workspace
does not exist yet, so there is nothing recorded and `mismatch` is false. -/
def check (cmd : ACmd) (url : String) (targetProject : Option String)
    (override : Bool := false) : IO (Option (List Action)) := do
  if override then return none
  if cmd.isRead then return none
  match wsDirOf cmd with
  | none => return none
  | some d =>
    let m ← readMark d
    let a : Mochi.Impl.Agent.ProjectGuard.Aim := ⟨targetProject, some url⟩
    if Mochi.Impl.Agent.ProjectGuard.mismatch m a then
      return some (Mochi.Impl.Agent.ProjectGuard.refusal cmd.json d m a)
    else return none

end Mochi.Shell.ProjectGuard
