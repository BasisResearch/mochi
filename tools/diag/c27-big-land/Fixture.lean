import Mochi.Impl.Fast.LoadB
import Mochi.Impl.Fast.ReadKeys
import Mochi.Hot.LandB
import Mochi.Impl.Agent.HeaderGraph
import Mochi.Foot.After
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Trim an archive to its verified object/log prefix through landing804. -/
def prefix804 (source output : System.FilePath) : IO Unit := do
  if ← output.pathExists then throw (IO.userError "output already exists")
  let ob ← IO.FS.readBinFile (source / ".mochi/objects")
  let lb ← IO.FS.readBinFile (source / ".mochi/log")
  let mut pos := 0
  let mut ending : Option Nat := none
  while pos < ob.size do
    let some (p,next) := unframeB ob pos | throw (IO.userError "invalid object frame")
    let some (id,_) := BCodec.decNatB p 0 | throw (IO.userError "invalid object id")
    if id == 804 then ending := some next
    pos := next
  let some oend := ending | throw (IO.userError "archive has no object804")
  let mut logPos := 0
  while logPos < lb.size do
    let some (p,next) := unframeB lb logPos | throw (IO.userError "invalid log frame")
    let some r := (Record.codec Codec.bytes).decode p.toList | throw (IO.userError "invalid record")
    if let .land 804 := r then
      IO.FS.createDirAll (output / ".mochi")
      IO.FS.writeBinFile (output / ".mochi/objects") (ob.extract 0 oend)
      IO.FS.writeBinFile (output / ".mochi/log") (lb.extract 0 next)
      IO.println s!"head804 objects={oend} log={next}"
      return
    logPos := next
  throw (IO.userError "archive has no landing804")

/-- Export capfix782's bytes and exact415 reads from its base774. -/
def workspace782 (source output : System.FilePath) : IO Unit := do
  if ← output.pathExists then throw (IO.userError "output already exists")
  let ob ← IO.FS.readBinFile (source / ".mochi/objects")
  let lb ← IO.FS.readBinFile (source / ".mochi/log")
  let result ← IO.wait (Task.spawn (prio := .dedicated) fun _ => FState.loadB ob lb)
  let .ok st := result | throw (IO.userError "store does not load")
  unless st.main.back? == some 804 do throw (IO.userError "use the prefix through804")
  let some o := st.changes[782]? | throw (IO.userError "no capfix782")
  let some files := viewFilesB (st.changeView 782) | throw (IO.userError "782 does not flatten")
  let tops := ((st.changeView 774).get treePath).treeOps.toList
  let some tree := TreeK.flatten ⟨tops⟩ | throw (IO.userError "774 does not flatten")
  let tm := firstMap tree
  let rd := o.reads.filterMap fun k => match k with
    | ["f",n] => n.toNat?.bind fun f => pathOfM tm (tree.length+1) (.inode f)
    | _ => none
  unless rd.length == 415 && readKeysIndexed tops rd == o.reads do
    throw (IO.userError "read reconstruction differs from captured415 keys")
  for (p,_) in files do
    if p.isEmpty || p.any (fun s => s == ".." || s == "." || s == "" || s == ".mochi") then
      throw (IO.userError "unsafe fixture path")
  IO.FS.createDirAll (output / ".mochi")
  for (p,b) in files do
    let f := p.foldl (fun p x => p / x) output
    if let some parent := f.parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile f b
  IO.FS.writeFile (output / ".mochi/base") ((Base.change 774).render ++ "\n")
  IO.FS.writeFile (output / ".mochi/reads") (String.join (rd.map fun p => pathStr p ++ "\n"))
  IO.FS.writeBinFile (output / ".mochi/imports") (HeaderGraph.render (HeaderGraph.headerGraphB files)).toByteArray
  IO.println s!"fixture782 files={files.length} reads={rd.length}"

def main (args : List String) : IO Unit := do
  match args with
  | ["prefix",source,output] => prefix804 source output
  | ["workspace",source,output] => workspace782 source output
  | _ => throw (IO.userError "usage: capfix_fixture prefix|workspace SOURCE NEW_OUTPUT")
