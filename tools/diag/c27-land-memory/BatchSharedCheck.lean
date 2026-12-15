import Mochi.Remote.BatchShared
import Mochi.Remote.PlanChild

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote

-- Crash.batchOf keeps its original compiler name and body. The replacements
-- target actsPlan/fromActs, so this oracle cannot become the candidate.
def main : IO UInt32 := do
  let good : List Bytes := [[],frame [],frame [0],frame [255,128,0],frames [[1,2],[3,4]],
    frame ((List.range 130).map UInt8.ofNat)]
  let broken := good.flatMap fun b => [b.take 1,b.take (b.length/2),b.drop 1,b ++ [255]]
  let noncanonical : Bytes := [128,0] ++ checksum []
  let samples := good ++ broken ++ [noncanonical] ++
    ([0,1,2,127,128,129,254,255] : List UInt8).map (fun b => [b])
  let enc := Codec.prod (Codec.option C.batch) (Codec.list C.action)
  let mut cases := 0
  for x in samples do
    for y in samples do
      for split in [0,x.length/2,x.length] do
        let acts : List Action := [.out [17],.append objFile (x.take split),.append logFile y,
          .write "ws/a/file" [42],.append "unrelated" [9],.append objFile (x.drop split),
          .appendAfter ".mochi/events.jsonl" [13],.exit 0]
        let old := Crash.batchOf acts
        let new := BatchShared.batchOf acts
        unless eqB (enc.enc old).toByteArray (enc.enc new).toByteArray do
          throw (IO.userError s!"batch mismatch {cases}")
        cases := cases + 1
  IO.println s!"batch comparisons {cases}; mismatches 0"
  return 0
