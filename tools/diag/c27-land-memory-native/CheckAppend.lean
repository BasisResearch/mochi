import Mochi.Foot.LandAppendCert
import Mochi.Remote.PlanChild
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot

def main : IO UInt32 := do
  let .ok (st,_) := (default : FState).doSnapshotBA
      (mkWorkspaceB [(["a.txt"],"a\nb\n".toUTF8)]) none "seed" "seed" []
    | throw (IO.userError "seed")
  let some o := st.changes[1]? | throw (IO.userError "seed object")
  let posts : List (List Action) := [[],[.append objFile []],[.append logFile [1]],
    [.append "elsewhere" [1]], [safeWrite objFile [1]],failA true "error",
    [.append objFile [0,255],.append objFile []],[say "x",.exit 0],
    [event 1729 "fixture" []],[.append objFile (frames [cobjC.enc o])]]
  let enc := Codec.list C.action
  let mut count := 0
  for on in ([none,some 1] : List (Option Nat)) do
    for json in [false,true] do
      for post in posts do
        let new := LandAppend.attach o on json post
        let old := noOut json (PreviewRd.landActions o on) ++ post
        let checked := (appendedTo objFile old == frames [cobjC.enc o]) &&
          (appendedTo logFile old == frames
            ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc))
        unless new.2 == checked && eqB (enc.enc new.1).toByteArray (enc.enc old).toByteArray do
          throw (IO.userError s!"append certificate mismatch {count}")
        count := count+1
  IO.println s!"append certificate comparisons {count}; mismatches 0"
  return 0
