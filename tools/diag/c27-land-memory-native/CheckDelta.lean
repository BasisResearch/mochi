import Mochi.Impl.Fast.FrameCheck
import Mochi.Impl.Fast.CkptB
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

def main (args : List String) : IO UInt32 := do
  let [objects,log] := args | throw (IO.userError "CheckDelta OBJECTS_TAIL LOG_TAIL")
  let ob ← IO.FS.readBinFile objects
  let lb ← IO.FS.readBinFile log
  unless validB ob && validB lb do throw (IO.userError "noncanonical or incomplete frames")
  let [body] := (readFramesB ob 0).1 | throw (IO.userError "expected one new object")
  let some o := cobjB.decode body | throw (IO.userError "object did not decode")
  unless body == cobjB.enc o ByteArray.empty do throw (IO.userError "noncanonical object encoding")
  let rs := (readFramesB lb 0).1
  let some [.submit h,.land id] := rs.mapM fun b => (Record.codec Codec.bytes).decode b.toList
    | throw (IO.userError "expected submit then land")
  unless h == objHashB body && id == o.id do throw (IO.userError "object/hash/landing mismatch")
  IO.println s!"delta id={id} objects={body.size} records=2 mismatches 0"
  return 0
