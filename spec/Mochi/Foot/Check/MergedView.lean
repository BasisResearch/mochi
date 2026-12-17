import Mochi.Foot.MergedCached
import Mochi.Foot.PlanLazy

/-! Differential/fixture driver, never used by the shipped planner. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Foot

namespace MergedViewCheck

/-- The specification reader recomputes `writersIx` at every lookup. Share it
in this test adapter, just as the actual mapped reader shares its index. -/
def oracleReader (st : FState) : Rd :=
  let writers := Thunk.mk fun _ => writersIx st
  {Rd.ofState st with writers := fun p => writers.get.getD p []}

theorem oracleReader_eq (st : FState) : oracleReader st = Rd.ofState st := by
  rfl

def fixture (root : System.FilePath) : IO UInt32 := do
  let ob ← IO.FS.readBinFile (root / objFile)
  let lb ← IO.FS.readBinFile (root / logFile)
  let .ok small := bootScan ob lb | throw (IO.userError "fixture boot scan")
  let depd := small.main.foldl (fun s i =>
    (small.deps.getD i []).foldl (fun s d => s.insert d) s) ({} : Std.HashSet Nat)
  let deps := small.main.toList.filter (!depd.contains ·)
  let mut objects := ByteArray.empty
  let mut records := []
  -- Frontier order is B,A after a continuation of A; insertion order is A,B.
  for j in [0:3] do
    let f := small.nextId + 2*j
    let parents := if j == 2 then [small.nextChange] else deps
    let kind := if j == 0 then Tree.Kind.exe else if j == 2 then .link else .file
    let text := if j == 2 then "p7-view-0.txt" else s!"non-empty concurrent side {j}"
    let c : CObj := ⟨small.nextChange+j, parents, [], ⟨"p7-fixture","concurrent view fixture"⟩,
      [.tree f (.mk .root s!"p7-view-{j}.txt" kind),
       .line "f" [toString f] (f+1) (.ins .start .stop)],
      [(f+1,text.toUTF8)]⟩
    let bytes := cobjC.enc c
    objects := objects ++ (frame bytes).toByteArray
    records := records ++ [.submit (objHash bytes), .land c.id]
  IO.FS.writeBinFile (root / objFile) (ob ++ objects)
  IO.FS.writeBinFile (root / logFile) (lb ++ (writeRecords Codec.bytes records).toByteArray)
  IO.println s!"fixture: {small.main.size} old landed changes; two non-empty concurrent heads, opposite head/frontier order"
  return 0

def check (root : System.FilePath) : IO UInt32 := do
  let ob ← IO.FS.readBinFile (root / objFile)
  let lb ← IO.FS.readBinFile (root / logFile)
  let .ok st := FState.loadB ob lb | throw (IO.userError "differential load")
  let R := oracleReader st
  let cache := makeKeys R.obj R.storeOrder.toList
  if (readFrontier R).length == 1 then throw (IO.userError "fixture needs zero or several heads")
  let D := (MergedReader.reader R (readFrontier R) "merged-check").toRd
  let headIds := (R.head []).treeOps.toList.map (·.id)
  let mergeIds := (D.snap R.nextChange []).treeOps.toList.map (·.id)
  IO.println s!"ordered_head_differs {headIds != mergeIds}"
  let mut bad := 0
  for json in [false,true] do
    let cmd := ACmd.wsView "merged-check" json
    let inp : InputB := {}
    let req := ReqB.agent cmd inp
    let rt := Http.Route.proto [version] false
    let p := daemonPlan false none 123 req ⟨ob,lb,.ok st⟩
    let q := planWsF false none 123 R req ⟨ByteArray.empty,ByteArray.empty,.ok default⟩
    let sameBatch := (p.batch.map fun x => (x.objs,x.recs)) == (q.batch.map fun x => (x.objs,x.recs))
    if !sameBatch || !eqB (respForB version (.acts p.server)) (respForB version (.acts q.server)) ||
        !eqB (renderB rt p.reply) (renderB rt q.reply) then bad := bad+1
    let some (srv,bytes) := MergedWire.ws 123 rt req.toReq R
      | throw (IO.userError "merged byte reply fell back")
    if !eqB (respForB version (.acts srv)) (respForB version (.acts p.server)) ||
        !eqB bytes (renderB rt p.reply) || p.batch.isSome then bad := bad+1
    let some (cachedSrv,cachedBytes) := MergedCached.ws cache 123 rt req.toReq R
      | throw (IO.userError "cached merged byte reply fell back")
    if !eqB (respForB version (.acts cachedSrv)) (respForB version (.acts srv)) ||
        !eqB cachedBytes bytes then bad := bad+1
    -- Empty object/log arrays cannot answer the old reload route. Complete
    -- equality above therefore also exercises the absence of that fallback.
    IO.println s!"json={json}, heads={(readFrontier R).length}, reply_bytes={bytes.size}"
  for (n,inp) in [("../invalid",({} : InputB)),
      ("existing",{({} : InputB) with files := [(["x"],"edited".toUTF8)]}),
      ("existing",{({} : InputB) with base := "1".toUTF8})] do
    let req := ReqB.agent (.wsView n true) inp
    let p := daemonPlan false none 123 req ⟨ob,lb,.ok st⟩
    let q := planWsF false none 123 R req ⟨ByteArray.empty,ByteArray.empty,.ok default⟩
    if !eqB (respForB version p.reply) (respForB version q.reply) || q.batch.isSome then bad := bad+1
    if (MergedWire.ws 123 (.proto [version] false) req.toReq R).isSome then bad := bad+1
  if st.main.size < 100 then
    let req := ReqB.agent (.wsView "collision-fallback" false) {}
    let p := daemonPlan false none 123 req ⟨ob,lb,.ok st⟩
    let Q := { R with hasObj := fun _ => true }
    let q := planWsF false none 123 Q req ⟨ob,lb,.ok default⟩
    if !eqB (respForB version p.reply) (respForB version q.reply) then bad := bad+1
    if (MergedWire.ws 123 (.proto [version] false) req.toReq Q).isSome then bad := bad+1
  IO.println s!"mismatches {bad}"
  return if bad == 0 then 0 else 1

end MergedViewCheck

def main (args : List String) : IO UInt32 := do
  match args with
  | ["fixture",root] => MergedViewCheck.fixture root
  | ["check",root] => MergedViewCheck.check root
  | ["request",out,mode] =>
      let json := mode == "json"
      IO.FS.writeBinFile out (encodeAgentB (.wsView s!"wire-view-{mode}" json) {})
      return 0
  | _ => IO.eprintln "usage: viewmergedcheck fixture|check PRIVATE_STORE | request OUTPUT text|json"; return 2
