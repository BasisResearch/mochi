import Mochi.Impl.Fast.LoadB
import Mochi.Impl.Fast.ReadKeys
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- Spell out the old body so a later csimp import cannot rewrite the oracle. -/
@[noinline] def flattenReference (ops : List Tree.Op) : Option (List (Tree.Inode × Tree.Loc)) :=
  (TreeK.placesOf ops).bind fun t =>
    if TreeK.rootedAll t && TreeK.distinctPlaces t then some t else none

theorem flattenReference_eq (ops : List Tree.Op) :
    flattenReference ops = TreeK.flatten ⟨ops⟩ := rfl

@[noinline] def liveFilesReference (ops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc)) :
    List (Tree.Inode × List String) :=
  t.filterMap fun (f, _) =>
    if Tree.kindOf ops f = some .file then (pathOf t (t.length+1) (.inode f)).map (f, ·) else none

@[noinline] def readKeysReference (tops : List Tree.Op) (names : List (List String)) : List Path :=
  match flattenReference tops with
  | none => []
  | some t => names.filterMap fun q =>
      (t.find? fun e => pathOf t (t.length+1) (.inode e.1) == some q).map (fileKey ·.1)

def timed {α : Type} (name : String) (f : Unit → α) : IO α := do
  IO.println s!"start {name}"
  (← IO.getStdout).flush
  let t ← IO.monoMsNow
  let result ← IO.wait (Task.spawn (prio := .dedicated) f)
  let hold ← IO.mkRef result
  IO.println s!"phase {name} ms={(← IO.monoMsNow)-t}"
  (← IO.getStdout).flush
  hold.get

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: treebench STORE")
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let stE ← timed "load" fun _ => FState.loadB ob lb
  let .ok st := stE | throw (IO.userError "load")
  let mut mismatches := 0
  for n in [774,782,804] do
    let tops := ((st.changeView n).get treePath).treeOps.toList
    let tree ← timed s!"flatten:{n}" fun _ => TreeK.flatten ⟨tops⟩
    let some tree := tree | throw (IO.userError "tree")
    if n == 804 then
      for rep in [0:3] do
        let old ← timed s!"files_old:{rep}" fun _ =>
          (flattenReference tops).map (liveFilesReference tops)
        let new ← timed s!"files_new:{rep}" fun _ =>
          (TreeK.flattenF ⟨tops⟩).map (liveFilesIndexed tops)
        if old != new then mismatches := mismatches+1
    IO.println s!"tree={n} ops={tops.length} nodes={tree.length}"
    let inputs ← IO.mkRef (tops,tree)
    for rep in [0:3] do
      let (ops,tree) ← inputs.get
      let old ← timed s!"live_old:{n}:{rep}" fun _ => liveFilesReference ops tree
      let new ← timed s!"live_new:{n}:{rep}" fun _ => liveFilesIndexed ops tree
      if old != new then mismatches := mismatches+1
      IO.println s!"files={new.length}"
    if n == 774 then
      let original := st.changes[782]!
      let rd := original.reads.filterMap fun k => match k with
        | ["f",id] => id.toNat?.bind fun f => pathOfM (firstMap tree) (tree.length+1) (.inode f)
        | _ => none
      for rep in [0:3] do
        let (ops,_) ← inputs.get
        let old ← timed s!"read_old:{rep}" fun _ => readKeysReference ops rd
        let new ← timed s!"read_new:{rep}" fun _ => readKeysIndexed ops rd
        if old != new || new != original.reads then mismatches := mismatches+1
  IO.println s!"mismatches {mismatches}"
  if mismatches != 0 then throw (IO.userError "mismatch")
