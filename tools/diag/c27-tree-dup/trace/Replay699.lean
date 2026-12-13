import Mochi.Remote.RepairGate
import Mochi.Remote.PlanChild
import Mochi.Impl.Fast.LoadB
import Mochi.Impl.Fast.CkptB
import Mochi.Hot.LandB

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- Prepare an isolated pre-699 production copy and the exact own-699 bytes.
Never opens a remote or writes the source store. -/
def main (args : List String) : IO Unit := do
  let [source, target] := args | throw (IO.userError "usage: replay699 SOURCE_STORE NEW_OUTPUT")
  let dst := System.FilePath.mk target
  if ← dst.pathExists then throw (IO.userError "output already exists")
  let ob ← IO.FS.readBinFile (System.FilePath.mk source / ".mochi/objects")
  let lb ← IO.FS.readBinFile (System.FilePath.mk source / ".mochi/log")
  let mut pos := 0
  let mut found : Option (ByteArray × CObj) := none
  while pos < ob.size do
    let some (payload, next) := unframeB ob pos | throw (IO.userError "bad object frame")
    let some obj := cobjB.decode payload | throw (IO.userError "bad object")
    if obj.id == 699 then
      found := some (payload, obj)
      break
    pos := next
  let some (payload, obj) := found | throw (IO.userError "no699")
  let hash := objHash payload.toList
  let mut lpos := 0
  let mut recs : List Bytes := []
  while lpos < lb.size do
    let some (p, next) := unframeB lb lpos | throw (IO.userError "bad log frame")
    let some r := (Record.codec Codec.bytes).decode p.toList | throw (IO.userError "bad record")
    if r == .submit hash then
      let some (p2, _) := unframeB lb next | throw (IO.userError "missing land699")
      unless (Record.codec Codec.bytes).decode p2.toList == some (.land 699) do
        throw (IO.userError "expected land699")
      recs := [p.toList, p2.toList]
      break
    lpos := next
  unless recs.length == 2 do throw (IO.userError "no699records")
  let co := ob.extract 0 pos
  let cl := lb.extract 0 lpos
  let .ok before := FState.loadB co cl | throw (IO.userError "pre699 load failed")
  let batch : Crash.Batch := ⟨[payload.toList], recs⟩
  let .ok after := before.extend batch.objs batch.recs | throw (IO.userError "699 extend failed")
  unless TreeGate.valid before && !TreeGate.valid after do throw (IO.userError "invalid fixture")
  let p : Plan := ⟨some batch, [.appendAfter "events" []], .acts [.write "ws/replay/.mochi/base" [0]]⟩
  let start ← IO.monoMsNow
  let q := RepairGate.guard true (some (.change 694)) (.ok before) p
  unless encodePlan q == encodePlan (TreeGate.guard true (.ok before) p) do
    throw (IO.userError "clean-base699 policy changed")
  let .fail reason := q.reply | throw (IO.userError "699 must be refused")
  unless q.batch.isNone && q.server.isEmpty do throw (IO.userError "refusal had effects")
  IO.println s!"exact699: refused, batch none, events none, workspace actions none; guard_ms={(← IO.monoMsNow) - start}"
  IO.println reason
  let some W := viewFilesB (after.changeView 699) | throw (IO.userError "own699 conflicted")
  let baseOps := (before.changeView 694).get treePath |>.treeOps.toList
  let some baseTree := TreeK.flatten ⟨baseOps⟩ | throw (IO.userError "base694 conflicted")
  let base := liveFiles baseOps baseTree
  let reads := obj.reads.filterMap fun key => (base.find? fun (f, _) => fileKey f == key).map (·.2)
  IO.FS.createDirAll (dst / "store/.mochi")
  IO.FS.writeBinFile (dst / "store/.mochi/objects") co
  IO.FS.writeBinFile (dst / "store/.mochi/log") cl
  let ws := dst / "clients/ws/replay"
  for (path, bytes) in W do
    let f := ws / pathStr path
    IO.FS.createDirAll f.parent.get!
    IO.FS.writeBinFile f bytes
  IO.FS.createDirAll (ws / ".mochi")
  IO.FS.writeFile (ws / ".mochi/base") (Base.render (.change 694))
  IO.FS.writeFile (ws / ".mochi/reads") ("\n".intercalate (reads.map pathStr) ++ "\n")
  IO.FS.writeFile (dst / "expected-clashes.txt") ("\n".intercalate (TreeGate.clashes before after) ++ "\n")
  IO.println s!"fixture: {W.length} workspace files; main before valid, merged699 invalid; prefixobjects={co.size} prefixlog={cl.size}"
  IO.println "mismatches 0"
