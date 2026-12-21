import Mochi.Coord.Decision
import Mochi.Shell.Store
import Std.Time

/-! Store lock or daemon commit lane required. Durably replace one record set.
The policy and the only possible reply effects live in Mochi.Coord. -/
namespace Mochi.Shell.CoordIO
open Mochi.Coord Mochi.Impl Mochi.Impl.Agent

def statePath := ".mochi/conflict-claims"

def read (path : String) : IO (Option String) := do
  try return some (← IO.FS.readFile path) catch
    | .noFileOrDirectory .. => return none
    | e => throw e

def save (path text : String) : IO Unit := do
  let tmp := path ++ s!".tmp.{← IO.Process.getPID}"
  IO.FS.writeFile tmp text
  unless ← fsyncPath tmp do throw (IO.userError "cannot sync conflict lease")
  IO.FS.rename tmp path
  unless ← fsyncPath Cli.mochiDir do throw (IO.userError "cannot sync conflict lease directory")

abbrev Worker := (Unit → Option Reply) → IO (Option Reply)

def direct : Worker := fun f => pure (f ())

abbrev Eval := Claims.State → Nat → String → Option Reply

def check (q : Request) (eval : Eval) (worker : Worker := direct)
    (locked : IO Bool := pure true) :
    IO (Option (List Cli.Action)) := do
  try
    let s ← match ← read statePath with
      | none => pure ({} : Claims.State)
      | some text => match Claims.parse text with
        | .ok s => pure s
        | .error e => throw (IO.userError e)
    let events := (← read eventsFile).getD ""
    let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat / 1000
    let some r ← worker (fun _ => eval s now events) | return none
    if let some raw := r.state then
      let .ok t := Claims.parse raw | throw (IO.userError "invalid lease state")
      unless ← locked do throw (IO.userError "store lock changed")
      if t != s then save statePath raw
    return some r.actions
  catch e => return some (failure q s!"coordination failed: {e}").actions

def tokenFile (ws id : String) := wsDir ws ++ "/.mochi/claim-" ++ id

def tokenFor (cmd : ACmd) : IO (Option Nat) := do
  let .resolve ids w .. := cmd | return none
  for id in ids do
    if validId id then
      if let some raw ← read (tokenFile w id) then return some (raw.trimAscii.toString.toNat?.getD 0)
  return none

def remember (ws : String) (body : String) : IO Unit := do
  let some e := Mochi.Forge.Json.parse body.trimAscii.toString.toList | return
  if Workspaces.strF e "status" == some "released" then
    for id in idsOf e "ids" do
      if validId id then
        let path := tokenFile ws id
        let old ← read path
        if old.bind (fun s => s.trimAscii.toString.toNat?) == Workspaces.numF e "token" && old.isSome then
          IO.FS.removeFile path
    return
  unless Workspaces.strF e "status" == some "claimed" do return
  let some n := Workspaces.numF e "token" | return
  for id in idsOf e "ids" do
    if validId id then
      let path := tokenFile ws id
      let tmp := path ++ s!".tmp.{← IO.Process.getPID}"
      IO.FS.writeFile tmp (toString n)
      IO.FS.rename tmp path

def onDisk (q : Request) (intent : String) (inp : Mochi.Remote.InputB)
    (locked : IO Bool := pure true) : IO (Option (List Cli.Action)) := do
  if ← (inStore Mochi.Crash.dirtyF).pathExists then
    return some (failure q "store recovery required: run mochi recover").actions
  let ob ← readArr Cli.objFile
  let lb ← readArr Cli.logFile
  let .ok st := Mochi.Impl.Fast.FState.loadB ob lb |
    return some (failure q "cannot load coordination snapshot").actions
  check q (loaded q intent inp st) direct locked

end Mochi.Shell.CoordIO
