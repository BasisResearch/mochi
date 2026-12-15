import Mochi.Remote.LandGuardPost
import Mochi.Remote.PlanChild
import Mochi.Remote.ReplanPacketB
import Mochi.Remote.LandTransport

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

namespace PacketReference
-- Independent original body. The replacement targets QueueBytes.memoPlan.
def guarded (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × ReplanViews.Memo :=
  let w := ReplanViews.warm m.views (if prov then ReplanViews.keys req S else [])
  let r := ReplanPrepared.mkU (TreeScene.readers w) m.old.align prov rows kept tab now req S
  let chk := TreeGuardMemo.guard m.old.trees (TreeGate.checkedReqB req) (RepairGate.baseReqB req) S.st r.1
  (chk.1,⟨⟨r.2,chk.2⟩,w⟩)
theorem body_eq : @guarded = @ReplanViews.guardedU := rfl
end PacketReference

def main : IO UInt32 := do
  let mut cases := 0
  let mut bad := 0
  let check (label : String) (old new : Bytes) : IO Unit := do
    unless old == new do throw (IO.userError s!"{label}: mismatch")
  let records : List Bytes := [[],frame [],frame [17],frames [[1,2],[3]],
    [0], [128,0] ++ checksum [], frame [17] ++ [255]]
  let posts : List (List Action) := [[],[say "hi",.exit 0],
    [.append objFile [],.append logFile [],.write "w/base" [3]],
    [.append "unrelated" [9],.appendAfter ".mochi/events" [4]], [.exit 4],
    [.append logFile (frame [17]),say "log tail"],[.exit exitFlagged]]
  for bytes in [ByteArray.empty,"small\n".toUTF8,((List.range 300).map UInt8.ofNat).toByteArray] do
    for recs in records do
      for rest in posts do
        for json in [false,true] do
          let p : SnapshotPayloadDeferred.Packet := ⟨bytes,recs,"landed\n"⟩
          let acts := noOut json p.actions ++ rest
          let (batch,msgs) := Crash.batchOf acts
          let old : Plan := ⟨batch,msgs.filter serverSide,.acts (msgs.filter clientSide)⟩
          check "packet and flagged hint" (encodePlan (ResolveSides.landHint "probe" json old))
            (PackedPlan.encode (PackedPlan.hint "probe" json (LandPacket.packStored json p rest))).toList
          if (BatchShared.parse recs).isNone then bad := bad + 1
          cases := cases + 1
  let seed : WorkspaceB := [(["a.txt"],"a\nb\n".toUTF8),
    (["X.lean"],"def x := 1\ntheorem y : x = 1 := rfl\n".toUTF8)]
  let .ok (st,_) := (default : FState).doSnapshotBA (mkWorkspaceB seed) none "seed" "seed" []
    | throw (IO.userError "seed failed")
  let works := [seed,seed.map (fun (p,b) => (p,b ++ "changed\n".toUTF8)),
    seed ++ [(["new"],"new\nfile\n".toUTF8)],[],
    [(["bad"],"file".toUTF8),(["bad","child"],"child".toUTF8)]]
  for s in [st,(default : FState)] do
    let S : SnapT := ⟨Thunk.pure ByteArray.empty,ByteArray.empty,ByteArray.empty,.ok s⟩
    for files in works do
      for base in [Base.change 1,Base.change 999,Base.head s.frontier] do
        for json in [false,true] do
          for prov in [false,true] do
            let inp : InputB := {files,base := base.render.toUTF8,now := 1729}
            let req : ReqB := .agent (.land "probe" (some "probe") "memory check" [] json) inp
            let m := ReplanViews.empty
            let ctx := ReplanViews.context m req S
            let old := PacketReference.guarded m prov none none none 1729 req S
            let new := LandGuardPost.guarded m prov none none none 1729 req S
            check "guarded plan+memo" (ReplanViews.encode m ctx old) (ReplanPacketB.encode m ctx new).toList
            let expected : Plan × ReplanViews.Memo :=
              (ResolveSides.addB req (Thunk.pure S.st)
                (ResolveSeen.loaded req (Thunk.pure S.st) (ResolveAtomic.guardB req old.1)),old.2)
            check "transport policy+memo" (ReplanViews.encode m ctx expected)
              (LandTransport.encode prov m none none none 1729 req S ctx).toList
            cases := cases + 2
  let extras : List Mochi.Foot.ResolveReply.Extra0 :=
    [fun _ _ _ => ([],[],exitOk),
     fun _ _ _ => ([.append objFile (frame [17])],[],exitOk),
     fun _ _ _ => ([.append logFile (frame [3])],[("extra",.bool true)],exitFlagged)]
  for files in works do
    for on in ([none,some 1] : List (Option Nat)) do
      for json in [false,true] do
        for extra in extras do
          let inp : Input := {base := (Base.change 1).render.toUTF8.toList,now := 1729}
          let o := Thunk.pure ([] : Bytes)
          let prep := TreeScene.readers []
          let old := ReplanDelta.fromActs (LandPayloadDeferred.checked prep [] none inp files json
            "probe" o o st (wsDir "probe") "probe" "callbacks" [] (.change 1) on st.nextChange extra)
          let new := (LandPacket.checked prep [] none inp files json
            "probe" o o st (wsDir "probe") "probe" "callbacks" [] (.change 1) on st.nextChange extra).value
          let encode (r : Plan × ReplanAlign.Memo) :=
            ReplanViews.encode ReplanViews.empty [] (r.1,⟨⟨r.2,[]⟩,[]⟩)
          let encNew (r : Plan × ReplanAlign.Memo) :=
            (ReplanPacketB.encode ReplanViews.empty [] (r.1,⟨⟨r.2,[]⟩,[]⟩)).toList
          check "callback checked plan+memo" (encode old) (encNew new)
          cases := cases + 1
  unless bad > 0 do throw (IO.userError "no malformed-record controls")
  IO.println s!"packet/guarded comparisons {cases}; malformed-record controls {bad}; mismatches 0"
  return 0
