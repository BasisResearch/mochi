import Mochi.Remote.ReqDecB

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Remote

def main (args : List String) : IO UInt32 := do
  let (input,out,cove) ← match args with
    | [input,out] => pure (input,out,16894)
    | [input,out,cove] => do
      let some n := cove.toNat? | throw (IO.userError "invalid Cove base")
      pure (input,out,n)
    | _ => throw (IO.userError "Generate INPUT.request.bin OUTPUT_DIRECTORY [COVE_BASE]")
  let raw ← IO.FS.readBinFile input
  let some (.agent cmd inp) := decodeReqB raw | throw (IO.userError "invalid agent request")
  unless inp.files.length == 1223 && raw == encodeAgentB cmd inp do
    throw (IO.userError "expected canonical 1223-total-file source request")
  IO.FS.createDirAll out
  for n in [100,500,1223,3000] do
    let pad := (List.range (n-inp.files.length)).map fun i =>
      (["c27-land-memory-native-total",s!"file-{i}.txt"],
        (String.join ((List.range 100).map fun j =>
          s!"private import file {i} row {j}: " ++ String.ofList (List.replicate 100 'x') ++ "\n")).toUTF8)
    let files := inp.files.take n ++ pad
    unless files.length == n do throw (IO.userError "file count")
    for (tag,base) in [("prod",1180),("cove",cove)] do
      let req := encodeAgentB cmd {inp with files,base := (Base.change base).render.toUTF8}
      let some (.agent cmd2 inp2) := decodeReqB req | throw (IO.userError "generated request did not decode")
      unless req == encodeAgentB cmd2 inp2 && inp2.files.length == n do
        throw (IO.userError "generated request is not canonical")
      IO.FS.writeBinFile s!"{out}/{tag}-{n}.request.bin" req
      IO.println s!"{tag} total_files={n} source_files={min n inp.files.length} padded={pad.length} bytes={files.foldl (fun k f => k+f.2.size) 0} request_bytes={req.size}"
  return 0
