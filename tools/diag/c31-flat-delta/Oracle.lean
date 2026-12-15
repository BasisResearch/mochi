import Mochi.Foot.FlatDelta
import Mochi.Foot.FlatStore

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot

def resultC : Codec (Nat × List (Nat × List Nat)) :=
  Codec.prod Codec.nat (Codec.list (Codec.prod Codec.nat (Codec.list Codec.nat)))
def resultB : BCodec resultC :=
  BCodec.prod BCodec.nat (BCodec.list (BCodec.prod BCodec.nat (BCodec.list BCodec.nat)))

/-- Loaded reference oracle for a scratch store. It writes only RESULT. -/
def main (args : List String) : IO UInt32 := do
  let [store,result] := args | throw (IO.userError "usage: oracle STORE RESULT")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let start ← IO.monoMsNow
  let .ok st := FState.loadB ob lb | throw (IO.userError "loaded reference refused the store")
  let some n := st.main.back? | throw (IO.userError "empty main")
  let tab := TabI.build st n
  let rows := tab.m.toList
  IO.FS.writeBinFile result (resultB.enc (tab.c,rows) ByteArray.empty)
  IO.println s!"loaded oracle ms={(← IO.monoMsNow)-start} main={st.main.size} base={tab.c} files={rows.length}"
  return 0
