import Mochi.Remote.LoadedFlags
import Mochi.Remote.BootRowsOnce
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def emit (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def phase (name : String) (t : Nat) : IO Unit := do
  let fields := (← IO.FS.readFile "/proc/self/status").splitOn "\n" |>.filter fun x =>
    ["VmRSS:","VmHWM:","RssAnon:","RssFile:"].any (fun (p : String) => x.startsWith p)
  emit s!"phase={name} at_ms={← IO.monoMsNow} elapsed_ms={(← IO.monoMsNow)-t} {String.intercalate " " fields}"

def main (args : List String) : IO Unit := do
  let [mode,dir,out] := args | throw (IO.userError "old|new STORE OUTPUT")
  let start ← IO.monoMsNow
  let ob ← IO.FS.readBinFile (dir++"/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir++"/.mochi/log")
  phase "bytes" start
  let state ← IO.mkRef (FState.loadB ob lb)
  let .ok st ← state.get | throw (IO.userError "load")
  phase "loaded" start
  let t0 ← IO.monoMsNow
  let value ← IO.mkRef (if mode == "old" then
    match loadRowsAncB ob lb with
    | .ok (_,rows) => some rows
    | .error _ => none
    else Mochi.Remote.LoadedFlags.fromState st)
  let some rows ← value.get | throw (IO.userError "no rows")
  let text := toString (repr (rows.map fun (i,fs) => (i,fs.map flagName)))
  IO.FS.writeFile out text
  phase "flags" t0
  emit s!"mode={mode} main={st.main.size} changes={st.changes.size} snaps={st.snaps.size} env_ops={st.env.ops.size} rows={rows.length} bytes={text.utf8ByteSize}"
  let .ok held ← state.get | throw (IO.userError "lost state")
  emit s!"retained_main={held.main.size}"
