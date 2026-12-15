import Mochi.Foot.ConflictsRead
import Mochi.Hot.BootFlatLinks
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def main (args : List String) : IO UInt32 := do
  let err ← IO.getStderr
  let start ← IO.monoMsNow
  let ob ← IO.FS.readBinFile ".mochi/objects"
  let lb ← IO.FS.readBinFile ".mochi/log"
  let .ok (st,rows) := loadRowsLinksB false ob lb | throw (IO.userError "load failed")
  err.putStrLn s!"loaded changes={st.main.size} rows={rows.length}"
  err.putStrLn s!"at_ms={(← IO.monoMsNow)-start}"
  let json := !(args.contains "text")
  let p := ConflictsRd.plan (Rd.ofState st) rows json
  let acts := p.localActs (.conflicts json)
  let out ← IO.getStdout
  let mut code := 0
  for a in acts do
    match a with
    | .out bs => out.write bs.toByteArray
    | .exit n => code := n.toUInt32
    | _ => pure ()
  err.putStrLn s!"done_ms={(← IO.monoMsNow)-start}"
  return code
