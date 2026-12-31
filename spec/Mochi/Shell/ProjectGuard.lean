import Mochi.Shell.Retry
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
(they land a note), so they are guarded too. -/
def wsDirOf : ACmd → Option String
  | .claim _ ws _ => some (wsDir ws)
  | .release _ ws _ => some (wsDir ws)
  | cmd => cmd.dir?

def readMark (dir : String) : IO Mochi.Impl.Agent.ProjectGuard.Mark := do
  let rd (n : String) : IO (Option String) := do
    let f : System.FilePath := (dir : System.FilePath) / mochiDir / n
    if ← Fs.pathExists f then
      let s := (← Fs.readFile f).trimAscii.toString
      if !s.isEmpty then return some s
      else return none
    else return none
  return ⟨← rd projectFile, ← rd "remote"⟩

/-- **The check, before any planning.** `none` means carry on.

**Reads are refused too** (corrected 2026-12-15). The first version exempted them, on the
grounds that inspecting another project is harmless. It is not: `mochi workspace status
<a cove workspace> --remote <mochi>` printed a confident diff of one project's tree
against the other's main -- every path of the workspace as `D`, as though the user had
deleted them -- with no refusal. A wrong diff that looks right is how someone is talked
into the wrong land, so the read is the first thing that has to refuse, not the last.
`--project-override` still gets past it for the one-project-two-URLs case.

`conflicts` and `obligations` are unaffected: they name no workspace, so `wsDirOf` gives
`none` and there is nothing to compare. `workspace new` is not refused either -- its
workspace does not exist yet, so nothing is recorded and `mismatch` is false. -/
def check (cmd : ACmd) (url : String) (targetProject : Option String)
    (override : Bool := false) : IO (Option (List Action)) := do
  if override then return none
  match wsDirOf cmd with
  | none => return none
  | some d =>
    let m ← readMark d
    let a : Mochi.Impl.Agent.ProjectGuard.Aim := ⟨targetProject, some url⟩
    if Mochi.Impl.Agent.ProjectGuard.mismatch m a then
      return some (Mochi.Impl.Agent.ProjectGuard.refusal cmd.json d m a)
    else return none

/-- The same check for a path that has a workspace directory but no `ACmd`: `mochi diff`
fetches the base checkout itself and never reaches `remoteAgent`, so it needs its own
call. Returns the refusal actions, or `none` to carry on. -/
def checkDir (dir : String) (json : Bool) (url : String) (targetProject : Option String)
    (override : Bool := false) : IO (Option (List Action)) := do
  if override then return none
  let m ← readMark dir
  let a : Mochi.Impl.Agent.ProjectGuard.Aim := ⟨targetProject, some url⟩
  if Mochi.Impl.Agent.ProjectGuard.mismatch m a then
    return some (Mochi.Impl.Agent.ProjectGuard.refusal json dir m a)
  else return none

end Mochi.Shell.ProjectGuard
