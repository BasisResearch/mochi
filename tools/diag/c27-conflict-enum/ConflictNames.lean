import Mochi.Impl.Fast.LoadB
import Mochi.Hot.ConflictPaths

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

/-- The unchanged pre-patch expression; no csimp theorem rewrites this oracle. -/
@[noinline] def referencePaths (st : FState) : List (List String) :=
  (conflictFilesH st ++ conflictFilesLenientH st).map (·.2) ++
    (treeConflicts (LogF.srcH st).tree).eraseDups.filterMap (lastPathOf (LogF.srcH st))

@[noinline] def sharedFilePaths (st : FState) : List (List String) :=
  let src := LogF.srcH st
  let fo := Repo.files src
  let cs := conflictsHFiles st fo
  (conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs).map (·.2)

theorem sharedFilePaths_eq (st : FState) :
    sharedFilePaths st = (conflictFilesH st ++ conflictFilesLenientH st).map (·.2) := by
  simp only [sharedFilePaths, conflictsHFiles_eq, conflictFilesH_files, conflictFilesLenientH_files]

def timed {α : Type} (name : String) (f : Unit → α) : IO α := do
  IO.println s!"start {name}"
  (← IO.getStdout).flush
  let t ← IO.monoMsNow
  let result ← IO.wait (Task.spawn (prio := .dedicated) f)
  let hold ← IO.mkRef result
  IO.println s!"phase {name} ms={(← IO.monoMsNow)-t}"
  (← IO.getStdout).flush
  hold.get

/-- Read the actual main prefix, including concurrent landings, rather than
the named change's individual dependency snapshot. No store is written. -/
def prefixBytes (ob lb : ByteArray) (n : Nat) : IO (ByteArray × ByteArray) := do
  let mut pos := 0
  let mut ending : Option Nat := none
  while pos < ob.size do
    let some (p, next) := unframeB ob pos | throw (IO.userError "invalid object frame")
    let some (id, _) := BCodec.decNatB p 0 | throw (IO.userError "invalid object id")
    if id == n then ending := some next
    pos := next
  let some oend := ending | throw (IO.userError s!"missing object {n}")
  let mut logPos := 0
  while logPos < lb.size do
    let some (p, next) := unframeB lb logPos | throw (IO.userError "invalid log frame")
    let some r := (Record.codec Codec.bytes).decode p.toList | throw (IO.userError "invalid record")
    if let .land i := r then
      if i == n then return (ob.extract 0 oend, lb.extract 0 next)
    logPos := next
  throw (IO.userError s!"missing landing {n}")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: conflict_names_check STORE")
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let mut mismatches := 0
  for n in [699,705,704,804] do
    let (ob, lb) ← prefixBytes ob lb n
    let stE ← timed s!"load:{n}" fun _ => FState.loadB ob lb
    let .ok sample := stE | throw (IO.userError "load")
    unless sample.main.back? == some n do throw (IO.userError "wrong main prefix")
    let src := LogF.srcH sample
    let tc ← timed s!"tree_conflicts:{n}" fun _ => (treeConflicts src.tree).eraseDups
    IO.println s!"tree={n} ops={src.tree.length} conflicts={tc.length} flattenable={(Repo.files src).isSome}"
    let inputs ← IO.mkRef sample
    for rep in [0:3] do
      let sample ← inputs.get
      let old ← timed s!"report_old:{n}:{rep}" fun _ => referencePaths sample
      let new ← timed s!"report_new:{n}:{rep}" fun _ => headConflictPaths sample
      if old != new then mismatches := mismatches + 1
      let oldFiles ← timed s!"file_lists_old:{n}:{rep}" fun _ =>
        (conflictFilesH sample ++ conflictFilesLenientH sample).map (·.2)
      let newFiles ← timed s!"file_lists_new:{n}:{rep}" fun _ => sharedFilePaths sample
      if oldFiles != newFiles then mismatches := mismatches + 1
      let src := LogF.srcH sample
      let oldTree ← timed s!"tree_names_old:{n}:{rep}" fun _ => (treeConflicts src.tree).eraseDups.filterMap (lastPathOf src)
      let newTree ← timed s!"tree_names_new:{n}:{rep}" fun _ => treeConflictPaths src
      if oldTree != newTree then mismatches := mismatches + 1
      IO.println s!"paths={new.length} tree_names={newTree.length}"
  IO.println s!"mismatches {mismatches}"
  if mismatches != 0 then throw (IO.userError "mismatch")
