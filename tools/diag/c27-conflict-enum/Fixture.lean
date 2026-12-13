import Mochi.Impl.Fast.LoadB
import Mochi.Hot.LandB

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Export a clean, full checkout for a loopback refresh comparison. -/
def main (args : List String) : IO Unit := do
  let [source, output] := args | throw (IO.userError "usage: clean_refresh_fixture STORE NEW_OUTPUT")
  let output : System.FilePath := output
  if ← output.pathExists then throw (IO.userError "output already exists")
  let ob ← IO.FS.readBinFile (source ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (source ++ "/.mochi/log")
  let result ← IO.wait (Task.spawn (prio := .dedicated) fun _ => FState.loadB ob lb)
  let .ok st := result | throw (IO.userError "store does not load")
  unless st.main.back? == some 804 do throw (IO.userError "use the immutable head804 copy")
  let some files := viewFilesB st.headView | throw (IO.userError "head804 does not flatten")
  for (p, _) in files do
    if p.isEmpty || p.any (fun s => s == ".." || s == "." || s == "" || s == ".mochi") then
      throw (IO.userError "unsafe fixture path")
  IO.FS.createDirAll (output / ".mochi")
  for (p, b) in files do
    let f := p.foldl (fun p x => p / x) output
    if let some parent := f.parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile f b
  IO.FS.writeFile (output / ".mochi/base") ((Base.change 804).render ++ "\n")
  IO.FS.writeFile (output / ".mochi/reads") ""
  IO.println s!"base804 files={files.length}"
