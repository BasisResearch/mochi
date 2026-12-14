import Mochi.Foot.UntouchedPlan

/-! Non-vacuity check for a tiny conflicted-base fixture. The HTTP regression
checks the mapped daemon; this checks that its native certificate accepts the
request instead of relying on the compatibility fallback.
Run from spec/: lake env lean --run ../tools/remote/snapshot_u_native_check.lean STORE WORKSPACE
-/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot

namespace NativeSnapshotUCheck
partial def walk (root : System.FilePath) (rel : List String) :
    IO (List (List String × ByteArray)) := do
  let mut out : List (List String × ByteArray) := []
  for e in ← root.readDir do
    let name := e.fileName
    if name == ".mochi" then continue
    if (← e.path.isDir) then
      out := out ++ (← walk e.path (rel ++ [name]))
    else
      out := out ++ [(rel ++ [name], ← IO.FS.readBinFile e.path)]
  return out

def readOpt (p : System.FilePath) : IO ByteArray := do
  if ← p.pathExists then IO.FS.readBinFile p else return ByteArray.empty


def actData : Action → Nat × String × Bytes
  | .out b => (0, "", b)
  | .err m => (1, m, [])
  | .mkdir d => (2, d, [])
  | .append f b => (3, f, b)
  | .write f b => (4, f, b)
  | .appendAfter f b => (5, f, b)
  | .rmtree d => (6, d, [])
  | .exit n => (7, toString n, [])

def respData : Resp → Nat × List (Nat × String × Bytes) × Bytes × Bytes
  | .acts ms => (0, ms.map actData, [], [])
  | .store o l => (1, [], o, l)
  | .fail m => (2, [], m.toUTF8.toList, [])

def batchData (b : Option Crash.Batch) : Option (List Bytes × List Bytes) :=
  b.map fun x => (x.objs, x.recs)

/-- Which parts of two plans differ: the batch, the server's messages, the reply. -/
def planDiff (a b : Plan) : List String :=
  (if batchData a.batch == batchData b.batch then [] else ["batch"]) ++
  (if a.server.map actData == b.server.map actData then [] else ["server"]) ++
  (if respData a.reply == respData b.reply then [] else ["reply"])


end NativeSnapshotUCheck

def main (args : List String) : IO UInt32 := do
  let [store,ws] := args | throw (IO.userError "expected STORE WORKSPACE")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let .ok st := FState.loadB ob lb | throw (IO.userError "fixture does not load")
  let inp : InputB := {
    files := ← NativeSnapshotUCheck.walk ws []
    base := ← NativeSnapshotUCheck.readOpt s!"{ws}/.mochi/base"
    reads := ← NativeSnapshotUCheck.readOpt s!"{ws}/.mochi/reads"
    pinned := ← NativeSnapshotUCheck.readOpt s!"{store}/.mochi/pinned"
    facts := ← NativeSnapshotUCheck.readOpt s!"{store}/.mochi/facts"
    wsFacts := ← NativeSnapshotUCheck.readOpt s!"{ws}/.mochi/facts"
    imports := ← NativeSnapshotUCheck.readOpt s!"{ws}/.mochi/imports" }
  let R := Rd.ofState st
  let cache := makeKeys R.obj R.storeOrder.toList
  let req := ReqB.agent (.land "untouched" none "" [] true) inp
  let T : SnapT := ⟨Thunk.pure ob,ByteArray.empty,lb,.ok st⟩
  let expected := RepairGate.guardB req T (mkOfGTU true none none none 0 req T)
  let old := RepairGate.guardB req T (mkOfGT true none none none 0 req T)
  let oldDiff := NativeSnapshotUCheck.planDiff old expected
  if oldDiff.isEmpty then throw (IO.userError "fixture does not distinguish the old landing route")
  let mut count := 0
  for (label,tab) in [("none",(none : Option TabI)),("prefix",buildFlatPrefix R)] do
    let some acts := UntouchedRd.tryLand tab cache R 0 "untouched" none "" [] true inp |
      throw (IO.userError s!"native U certificate declined ({label})")
    let diff := NativeSnapshotUCheck.planDiff (actionsPlan acts) expected
    if !diff.isEmpty then throw (IO.userError s!"native U differs ({label}): {diff}")
    count := count+1
  IO.println s!"native certificates {count}; mismatches 0; old route differs in {oldDiff}"
  return 0
