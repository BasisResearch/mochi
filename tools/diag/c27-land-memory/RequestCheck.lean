import Mochi.Remote.ReqDecB

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Remote

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (IO.userError "RequestCheck REQUEST.bin")
  let raw ← IO.FS.readBinFile file
  let some (.agent cmd inp) := decodeReqB raw | throw (IO.userError "invalid agent request")
  unless raw == encodeAgentB cmd inp do throw (IO.userError "request differs from native canonical encoder")
  IO.println s!"canonical request: {inp.files.length} files, {raw.size} bytes; base {String.fromUTF8! inp.base}"
  return 0
