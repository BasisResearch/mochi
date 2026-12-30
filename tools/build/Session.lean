import Lake.DSL
import Lake.CLI.Main
import Lake.CLI.Build
import Lake.Build.Run
import Lake.Load.Workspace
import Std.Sync.Mutex

open Lake Lean

namespace Mochi.Session

def load (options : String) : IO Workspace := do
  let (elanInstall?, leanInstall?, lakeInstall?) ← findInstall?
  let (args, path) ← IO.ofExcept (Json.parse options >>= fromJson? (α := List (String × String) × Option String))
  let mut configOpts : NameMap String := {}
  for (key, value) in args do
    configOpts := configOpts.insert key.toName value
  let packageOverrides ← match path with
    | some file => Manifest.loadEntries file
    | none => pure #[]
  let opts : LakeOptions := {
    elanInstall?, leanInstall?, lakeInstall?, configOpts, packageOverrides
    updateToolchain := false }
  let config ← (opts.mkLoadConfig).toIO (fun e => IO.userError e.toString)
  let some ws ← (loadWorkspace config).toBaseIO
    | throw (IO.userError "Lake configuration failed")
  return ws

def serve (ws : Workspace) (input output : IO.FS.Stream) : FetchM Unit := do
  let lock ← Std.Mutex.new ()
  let emit : String → IO Unit := fun msg => lock.atomically do
    output.putStrLn ("MOCHI_LAKE " ++ msg)
    output.flush
  let mut replies := #[]
  let mut seen : Std.HashSet Nat := {}
  emit "ready"
  repeat
    -- Let the build pool run even with one Lean thread and an idle pipe.
    let read ← IO.asTask input.getLine .dedicated
    let line ← IO.ofExcept (← IO.wait read)
    if line.isEmpty then break
    let (id, targets) ← IO.ofExcept (Json.parse line >>= fromJson? (α := Nat × List String))
    if targets.isEmpty || seen.contains id then
      error "empty target list or duplicate request"
    seen := seen.insert id
    let specs ← (parseTargetSpecs ws targets).toIO (fun e => IO.userError e.toString)
    unless !specs.isEmpty && specs.all (·.buildable) do error "invalid Lake target"
    let job ← buildSpecs specs
    let reply ← IO.mapTask (t := job.task) fun result => do
      emit ((if result.result?.isSome then "ok " else "failed ") ++ toString id)
    replies := replies.push reply
  for reply in replies do
    IO.ofExcept (← IO.wait reply)

end Mochi.Session

def main (args : List String) : IO Unit := do
  let [options] := args | throw (IO.userError "expected session options")
  let ws ← Mochi.Session.load options
  ws.runFetchM (Mochi.Session.serve ws (← IO.getStdin) (← IO.getStdout))
    {trustHash := false, out := .stderr, verbosity := .quiet}
