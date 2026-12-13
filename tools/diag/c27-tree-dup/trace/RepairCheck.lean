import Mochi.Remote.RepairGate
import Mochi.Remote.PlanChild
import Mochi.Impl.Fast.LoadB

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

private def batch (o : CObj) : Crash.Batch :=
  let bytes := cobjB.enc o .empty
  ⟨[bytes.toList], [(Record.codec Codec.bytes).enc (.submit (objHashB bytes)),
    (Record.codec Codec.bytes).enc (.land o.id)]⟩

private def oldPlan (b : Crash.Batch) : Plan :=
  ⟨some b, [.appendAfter "events" []], .acts [.write "ws/replay/.mochi/base" [0]]⟩

private def refuse (q : Plan) : IO String := do
  let .fail msg := q.reply | throw (IO.userError "expected refusal")
  unless q.batch.isNone && q.server.isEmpty && msg.toLower.contains "refresh to head and retry" do
    throw (IO.userError "refusal has effects or lacks retry instruction")
  return msg

private def fixture (target : String) : IO Unit := do
  let dst := System.FilePath.mk target
  if ← dst.pathExists then throw (IO.userError "output exists")
  let os : List CObj := [
    ⟨1, [], [], ⟨"fixture", "initial"⟩, [.tree 100 (.mk .root "a.txt" .file)], []⟩,
    ⟨2, [1], [], ⟨"fixture", "left"⟩, [.tree 101 (.mk .root "dup.txt" .file)], []⟩,
    ⟨3, [1], [], ⟨"fixture", "right"⟩, [.tree 102 (.mk .root "dup.txt" .file)], []⟩,
    ⟨4, [2,3], [], ⟨"fixture", "dirty base"⟩, [], []⟩,
    ⟨5, [4], [], ⟨"fixture", "unseen later child"⟩, [.tree 103 (.mk .root "later.txt" .file)], []⟩]
  let mut st : FState := default
  let mut ob := ByteArray.empty
  let mut lb := ByteArray.empty
  for o in os do
    let b := batch o
    let .ok after := st.extend b.objs b.recs | throw (IO.userError "fixture extend")
    st := after
    if o.id == 4 then
      unless RepairGate.covers st (.change 4) && !TreeGate.valid st do
        throw (IO.userError "repair initially covered")
    ob := ob ++ framesB (b.objs.map List.toByteArray)
    lb := lb ++ framesB (b.recs.map List.toByteArray)
  unless !(TreeGate.valid st) && RepairGate.covers st (.change 5) &&
      !RepairGate.covers st (.change 4) do throw (IO.userError "fixture policy")
  let stale := oldPlan (batch ⟨6,[4],[],⟨"repair","stale"⟩,[.tree 104 (.rm 101)],[]⟩)
  let some sb := stale.batch | throw (IO.userError "missing stale batch")
  let .ok staleAfter := st.extend sb.objs sb.recs
    | throw (IO.userError "stale replay")
  unless TreeGate.valid staleAfter do throw (IO.userError "stale fixture should otherwise repair")
  let msg ← refuse (RepairGate.guard true (some (.change 4)) (.ok st) stale)
  unless msg.startsWith RepairGate.movedPrefix do throw (IO.userError "missing stale reason")
  let fresh := oldPlan (batch ⟨6,[5],[],⟨"repair","fresh"⟩,[.tree 104 (.rm 101)],[]⟩)
  unless encodePlan (RepairGate.guard true (some (.change 5)) (.ok st) fresh) == encodePlan fresh do
    throw (IO.userError "head repair changed/refused")
  let incomplete :=  oldPlan (batch ⟨6,[5],[],⟨"repair","partial"⟩,[],[]⟩)
  discard <| refuse (RepairGate.guard true (some (.change 5)) (.ok st) incomplete)
  let retry : Plan := ⟨none, [], .acts [.write "retry" [1]]⟩
  unless encodePlan (RepairGate.guard true (some (.change 4)) (.error "unavailable") retry) == encodePlan retry do
    throw (IO.userError "batchless retry changed")
  discard <| refuse (RepairGate.guard true none (.ok st) fresh)
  discard <| refuse (RepairGate.guard true (some (.change 5)) (.error "unavailable") fresh)
  let .fail twice := RepairGate.repeatNote 2 (.fail msg) | throw (IO.userError "repeat not refusal")
  unless twice.contains "refused 2 times because main moved" do throw (IO.userError "repeat missing")
  -- A refresh of this two-head HTTP seed must itself commit a join batch.
  -- That batch must retain refusal counts until a land/resolve succeeds.
  let extra := batch ⟨6,[4],[],⟨"fixture","parallel head"⟩,
    [.tree 104 (.mk .root "parallel.txt" .file)],[]⟩
  let .ok parallel := st.extend extra.objs extra.recs | throw (IO.userError "parallel head")
  unless parallel.frontier == [5,6] do throw (IO.userError "two-head seed")
  ob := ob ++ framesB (extra.objs.map List.toByteArray)
  lb := lb ++ framesB (extra.recs.map List.toByteArray)
  IO.FS.createDirAll (dst / ".mochi")
  IO.FS.writeBinFile (dst / ".mochi/objects") ob
  IO.FS.writeBinFile (dst / ".mochi/log") lb
  IO.println "small: stale full repair refused; current-head full repair admitted byte-identically; partial refused; retries unchanged; missing state/base refused; second refusal explicit"
  IO.println "mismatches 0"

private def replay705 (seed archive : String) : IO Unit := do
  let ob ← IO.FS.readBinFile (System.FilePath.mk seed / ".mochi/objects")
  let lb ← IO.FS.readBinFile (System.FilePath.mk seed / ".mochi/log")
  let .ok st ← IO.wait (Task.spawn (prio := .dedicated) fun _ => FState.loadB ob lb)
    | throw (IO.userError "load704")
  unless st.frontier == [704] do throw (IO.userError "expected prefix704")
  let all ← IO.FS.readBinFile (System.FilePath.mk archive / ".mochi/objects")
  let mut pos := 0
  let mut found : Option ByteArray := none
  while pos < all.size && found.isNone do
    let some (payload,next) := unframeB all pos | throw (IO.userError "archive frame")
    let some (id,_) := BCodec.decNatB payload 0 | throw (IO.userError "archive id")
    if id == 705 then found := some payload
    pos := next
  let some payload := found | throw (IO.userError "no705")
  let rawLog ← IO.FS.readBinFile (System.FilePath.mk archive / ".mochi/log")
  let h := objHashB payload
  pos := 0
  let mut recs : List Bytes := []
  while pos < rawLog.size && recs.isEmpty do
    let some (p,next) := unframeB rawLog pos | throw (IO.userError "log frame")
    if (Record.codec Codec.bytes).decode p.toList == some (.submit h) then
      let some (p2,_) := unframeB rawLog next | throw (IO.userError "land705 frame")
      unless (Record.codec Codec.bytes).decode p2.toList == some (.land 705) do
        throw (IO.userError "land705 record")
      recs := [p.toList,p2.toList]
    pos := next
  unless recs.length == 2 do throw (IO.userError "no705 records")
  let p := oldPlan ⟨[payload.toList],recs⟩
  let planRef ← IO.mkRef p
  let t ← IO.monoMsNow
  let msg ← refuse (RepairGate.guard true (some (.change 701)) (.ok st) (← planRef.get))
  let ms := (← IO.monoMsNow)-t
  unless ["702", "703", "704"].all (fun id => msg.contains id) do throw (IO.userError "missing unseen context")
  -- This admission path has no effects. The original immutable state retains
  -- the actual child placement and all three edited inode snapshots.
  let tops := (TreeGate.tree st).ops
  unless tops.any (fun o => o.id == 801705) do throw (IO.userError "missing DroppedW placement")
  for f in [467433,568086,778955] do
    unless !(st.headView.get (fileKey f)).asLines.ops.isEmpty do
      throw (IO.userError s!"missing retained edit {f}")
  IO.println s!"exact705: payload={payload.size} bytes; base701 refused; unseen702/703/704; no batch/events/client actions; original DroppedW and three edited inode snapshots retained; guard_ms={ms}"
  IO.println msg
  -- A constructive repair on the SAME damaged production prefix: relocate each
  -- new699 inode to a unique root name, preserving inode/file contents, instead
  -- of rebuilding an old snapshot over unseen children.
  let some c699 := st.changes[699]? | throw (IO.userError "no699 object")
  let moved := c699.edits.filterMap fun e => match e with
    | .tree f (.mk ..) => some f
    | _ => none
  let edits := moved.zipIdx |>.map fun (f,i) =>
    CEdit.tree (st.nextId+i) (.mv f .root s!"repair699-{f}")
  let fresh := oldPlan (batch ⟨st.nextChange,[704],[],⟨"fixture","current-context repair"⟩,edits,[]⟩)
  let t ← IO.monoMsNow
  let accepted := RepairGate.guard true (some (.change 704)) (.ok st) fresh
  unless encodePlan accepted == encodePlan fresh do throw (IO.userError "production-head repair refused/changed")
  let repairMs := (← IO.monoMsNow)-t
  let some b := fresh.batch | throw (IO.userError "missing fresh batch")
  let .ok repaired := st.extend b.objs b.recs | throw (IO.userError "fresh repair extend")
  unless TreeGate.valid repaired do throw (IO.userError "fresh repair still dirty")
  for f in [467433,568086,778955] do
    unless (repaired.headView.get (fileKey f)).asLines.ops == (st.headView.get (fileKey f)).asLines.ops do
      throw (IO.userError s!"fresh repair changed edited inode {f}")
  IO.println s!"prefix704 head repair: {moved.length} duplicate new699 inodes relocated, complete original plan admitted byte-identically; flattened result; three edited inode histories unchanged; guard_ms={repairMs}"
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if ["VmRSS:","VmHWM:"].any (fun p => line.startsWith p) then IO.println line
  IO.println "mismatches 0"

def main (args : List String) : IO Unit := do
  match args with
  | ["small", target] => fixture target
  | ["705", seed, archive] => replay705 seed archive
  | _ => throw (IO.userError "usage: repaircheck small NEW_STORE | 705 PREFIX704 ARCHIVE731")
