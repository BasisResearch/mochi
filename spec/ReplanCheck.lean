import Mochi.Remote.ReplanCache
import Mochi.Remote.ReplanViews
import Mochi.Remote.ReplanWire
import Mochi.Remote.ReqDecB
import Mochi.Impl.Fast.LoadB

/-! Native differential driver. STORE and REQUEST are read only; OUT contains
encodings of whole plans, including batches, server actions and replies. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open ReplanAlign

def timed {α : Type} (name : String) (f : Unit → IO α) : IO α := do
  let t ← IO.monoMsNow
  let r ← f ()
  IO.println s!"phase={name} ms={(← IO.monoMsNow) - t}"
  (← IO.getStdout).flush
  return r

def rowsOfFile (s : String) : Option (List (ChangeId × List Flag)) := do
  let _ :: rows := s.splitOn "\n" | none
  (rows.filter (· != "")).mapM fun r => do
    let [i, fs] := r.splitOn " " | none
    let i ← i.toNat?
    let fs ← fs.toList.mapM fun c => match c with
      | 'k' => some Flag.clean | 'c' => some .conflicted | 's' => some .stale | _ => none
    pure (i, fs)

def prepare (S : SnapT) : ReqB → ReqB
  | .agent (.resolve ids ws it rd j) i =>
    match S.st with
    | .ok st => .agent (ACmd.withFlagReads st i.meta (.resolve ids ws it rd j)) i
    | _ => .agent (.resolve ids ws it rd j) i
  | r => r

def encoded (out name : String) (p : Plan) : IO ByteArray := do
  let b := (encodePlan p).toByteArray
  IO.FS.writeBinFile s!"{out}/{name}.bin" b
  IO.println s!"plan={name} bytes={b.size} batch={p.batch.isSome}"
  (← IO.getStdout).flush
  return b

def checkEq (a b : ByteArray) (name : String) : IO Unit := do
  unless a == b do throw (IO.userError s!"MISMATCH {name}")
  IO.println s!"match={name} bytes={a.size}"

def profile (store request : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let st ← timed "profile-load" fun _ => do
    match FState.loadB ob lb with
    | .ok st => return st
    | .error e => throw (IO.userError e)
  let some rows := rowsOfFile (← IO.FS.readFile s!"{store}/.mochi-flags")
    | throw (IO.userError "flags")
  let some req0 := decodeReqB (← IO.FS.readBinFile request) | throw (IO.userError "request")
  let S : SnapT := ⟨Thunk.pure ob, .empty, lb, .ok st⟩
  let req := prepare S req0
  let .agent (.resolve ids ws it rd j) i := req | throw (IO.userError "profile expects resolve")
  let inp : Input := {i.meta with now := 1729}
  let some b := Base.parse inp.base | throw (IO.userError "base")
  let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
  let _ ← timed "priorLandingWB" fun _ => do
    let r := priorLandingWB st (preSt st) (wsId ws) rit b i.files
    IO.println s!"prior={r}"
    return r
  let rd := rd ++ parseReads inp.reads
  let gr ← timed "buildReads" fun _ => do
    let gr := ResolveSelect.buildReads inp i.files st (baseOn st b).1 rd
    IO.println s!"graph_reads={gr.length}"
    return gr
  let fs ← timed "fieldStatusB" fun _ => do
    let fs := fieldStatusB st (baseOn st b).1 i.files
    IO.println s!"fields={fs.1.length} undecided={fs.2.1.length} merged={fs.2.2.length}"
    return fs
  let _ ← timed "undecided" fun _ => do
    let us := undecided st (baseOn st b).1 ids
    IO.println s!"undecided={us.length}"
    return us
  let pr ← timed "p4OnB" fun _ => do
    let pr := p4OnB st i.files (baseOn st b).1
    IO.println s!"files={pr.1.length} dropped={pr.2.length}"
    return pr
  let st2 ← timed "landResult" fun _ => do
    let (sa, post) := ResolvePost.landResult st pr.1 (wsId ws) rit (rd ++ gr) (baseOn st b).1 st.nextChange
    IO.println s!"actions={sa.length} appended={snapAppends sa}"
    let some post := post | throw (IO.userError "no poststate")
    return post
  let (st2, c, r) ← timed "report" fun _ => do
    let .ok res := Agent.ResolveThin.report st2 st.nextChange | throw (IO.userError "report")
    IO.println s!"flags={res.2.2.flags.length} stale={res.2.2.staleBy.length} conflicts={res.2.2.conflicts.length}"
    return res
  let T := Forge.Thin.storeOfT st2
  let src := srcWith st2 T
  let P := inPastQ st2 c.id (pastQ st2 (ordOK st2) c.id)
  let rs ← timed "declReadsCheap" fun _ => do
    let rs := ResolveOwn.declReadsCheap (st2.changeView c.id) c (spanWith (ResolveOwn.groupedSpans st2 T c P))
    IO.println s!"declaration_reads={rs.length}"
    return rs
  let _ ← timed "declWitnessesH" fun _ => do
    let w := declWitnessesH T (inMainBut st2 c.id) c P rs
    IO.println s!"decl_witnesses={w.length}"
    return w
  let _ ← timed "ownCheap" fun _ => do
    let w := ResolveOwn.ownCheap src c
    IO.println s!"lost={w.length}"
    return w
  let _ ← timed "reportHunks" fun _ => do
    let hh := reportHunks st2 src c r
    IO.println s!"hunks={hh.1.length + hh.2.length} bytes={hh.1.foldl (fun n h => n + h.2.utf8ByteSize) 0 + hh.2.foldl (fun n h => n + h.2.2.utf8ByteSize) 0}"
    return hh
  let oldExtra ← timed "resolveExtra" fun _ => do
    let (ev, jj, code) := ResolveSelect.callback inp i.files j gr fs.1 fs.2.1 fs.2.2 rows st.main.size inp.now (wsId ws) ids st2 c r
    IO.println s!"extra_events={ev.length} fields={jj.length} code={code}"
    return (ev, jj, code)
  let newExtra ← timed "resolveExtraNamed" fun _ => do
    let (ev, jj, code) := ResolveNamed.callback inp i.files j gr fs.1 fs.2.1 fs.2.2 rows st.main.size inp.now (wsId ws) ids st2 c r
    IO.println s!"extra_events={ev.length} fields={jj.length} code={code}"
    return (ev, jj, code)
  let encExtra := fun (x : List Action × List (String × Forge.Json.J) × Nat) =>
    (encodePlan (ReplanMemo.actsPlan (x.1 ++ [outJ (.obj x.2.1), .exit x.2.2]))).toByteArray
  checkEq (encExtra oldExtra) (encExtra newExtra) "profile-extra-named"
  return 0

def capture (store out : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let .ok st := FState.loadB ob lb | throw (IO.userError "capture load")
  let some base := st.main.back? | throw (IO.userError "capture empty main")
  let some files := viewFilesB st.headView | throw (IO.userError "capture files")
  unless files.any (fun f => f.1 == ["coord", "tasks.json"]) do
    throw (IO.userError "capture needs a production prefix before the per-item board split; supply frozen requests for newer stores")
  IO.FS.createDirAll out
  let baseBytes := (Base.change base).render.toUTF8
  let aFiles := files.map fun (p, b) =>
    (p, if p == ["README.md"] then b ++ "\nreplan generation delta A\n".toUTF8 else b)
  let a : InputB := { files := aFiles, base := baseBytes, now := 1729 }
  -- Generated formatting edit on an exact production view, not a captured request.
  let bFiles := files.map fun (p, b) =>
    (p, if p == ["coord", "tasks.json"] then
      ("\n\n\n".intercalate ((String.fromUTF8! b).splitOn "\n" |>.map fun l =>
        if l.startsWith " " then " " ++ l else l)).toUTF8 else b)
  let b : InputB := { files := bFiles, base := baseBytes, now := 1729 }
  IO.FS.writeBinFile s!"{out}/A.bin" (encodeAgentB (.land "replan-A" none "generation delta A" [] false) a)
  IO.FS.writeBinFile s!"{out}/B.bin" (encodeAgentB (.land "replan-B" none "board-format reuse B" [] false) b)
  IO.println s!"capture base={base} files={files.length} generated=true board_formatting=true"
  return 0

def profileLand (store request : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let .ok st ← timed "load" (fun _ => pure (FState.loadB ob lb)) | throw (IO.userError "load")
  let some (.agent (.land ws ag it rd j) i) := decodeReqB (← IO.FS.readBinFile request)
    | throw (IO.userError "land request")
  let inp : Input := {i.meta with now := 1729}
  let some b := Base.parse inp.base | throw (IO.userError "base")
  let on := (baseOn st b).1
  let rd := rd ++ parseReads inp.reads
  let gr ← timed "buildReadsB" fun _ => do
    let v := buildReadsB inp i.files st on rd
    IO.println s!"reads={v.length}"
    return v
  let fs ← timed "fieldStatusB" fun _ => do
    let v := fieldStatusB st on i.files
    IO.println s!"fields={v.1.length} undecided={v.2.1.length} merged={v.2.2.length}"
    return v
  let _ ← timed "undecided" fun _ => do
    let v := undecided st on []
    IO.println s!"undecided={v.length}"
    return v
  let pr ← timed "p4OnB" fun _ => do
    let v := p4OnB st i.files on
    IO.println s!"files={v.1.length} dropped={v.2.length} bytes={v.1.foldl (fun n f => n + f.2.size) 0}"
    return v
  let tab := st.main.back?.map (TabI.build st)
  let (sa, memo) ← timed "landStoreG-cold" fun _ => do
    let v := SnapshotMemo.landStoreG [] tab ⟨fun _ => ob.toList⟩ ⟨fun _ => lb.toList⟩ st pr.1 (wsDir ws)
      (ag.getD (wsId ws)) it (rd ++ gr) on st.nextChange
    IO.println s!"bytes={(encodePlan (ReplanMemo.actsPlan v.1)).length} memo={v.2.length}"
    return v
  let _ ← timed "landStoreG-warm" fun _ => do
    let v := SnapshotMemo.landStoreG memo tab ⟨fun _ => ob.toList⟩ ⟨fun _ => lb.toList⟩ st pr.1 (wsDir ws)
      (ag.getD (wsId ws)) it (rd ++ gr) on st.nextChange
    IO.println s!"bytes={(encodePlan (ReplanMemo.actsPlan v.1)).length} memo={v.2.length}"
    return v
  let some (.ok st2) ← timed "afterOn" (fun _ => pure (afterOn st sa))
    | throw (IO.userError "poststate")
  let _ ← timed "HotIx.build" fun _ => do
    let x := HotIx.build st2
    IO.println s!"ix={x.ix.size} mainpos={x.mpos.size} storepos={x.spos.size} lin={x.lin.size}"
    return x
  let _ ← timed "changeOf-headClean" fun _ => do
    let some c := changeOf st2 st.nextChange | throw (IO.userError "change")
    let cf := (keys c).filter fun p => !headClean st2 p
    IO.println s!"clean_conflicts={cf.length}"
    return cf
  let some cc := changeOf st2 st.nextChange | throw (IO.userError "change")
  let fl := (st2.head.get ((keys cc).headD ["f", "0"])).asLines
  let _ ← timed "flatten-zombie" fun _ => do
    let v := FL.zombie fl
    IO.println s!"zombie={v} ops={fl.ops.length}"
    return v
  let some ord ← timed "flatten-order" (fun _ => pure (FL.order st2.env fl))
    | throw (IO.userError "order")
  let rank ← timed "flatten-rank" fun _ => do
    let r := FL.rankList ord.toList 1 {}
    IO.println s!"rank={r.size}"
    return r
  let live := FL.liveOf fl ord
  let _ ← timed "flatten-rankedOK" fun _ => do
    let v := FL.rankedOK fl rank ord.size && (fl.verts.toList.all fun x => rank.contains x)
    IO.println s!"ranked={v}"
    return v
  let _ ← timed "flatten-chain" fun _ => do
    let v := FL.chainF fl ord live
    IO.println s!"chain={v} live={live.size}"
    return v
  let rep ← timed "reportData" fun _ => do
    let v := reportDataOnH st2 (HotIx.build st2) st.nextChange
    let .ok (_, c, r) := v | throw (IO.userError "report")
    IO.println s!"edits={c.edits.length} reads={c.reads.length} flags={r.flags.length}"
    return v
  let .ok (_, c, _) := rep | throw (IO.userError "report")
  let src := srcWith st2 (Forge.Thin.storeOfT st2)
  let _ ← timed "declReadsCheap" fun _ => do
    let rs := ResolveOwn.declReadsCheap (st2.changeView c.id) c
      (spanWith (ResolveOwn.groupedSpans st2 src.store c (inPastQ st2 c.id (pastQ st2 (ordOK st2) c.id))))
    IO.println s!"decl_reads={rs.length}"
    return rs
  let _ ← timed "ownCheap" fun _ => do
    let rs := ResolveOwn.ownCheap src c
    IO.println s!"lost={rs.length}"
    return rs
  let extra := withBuildReads j gr (withFieldsB inp i.files j fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk))
  let acts ← timed "reply" fun _ => do
    let v := ReplanReply.reply memo inp j (wsId ws) (wsDir ws) st.nextChange extra pr.2 false rep
    IO.println s!"bytes={(encodePlan (ReplanMemo.actsPlan v.1)).length}"
    return noOut j sa ++ v.1
  let _ ← timed "extend-retry" fun _ => do
    let .ok s := st.extend (readLog (appendedTo objFile acts)) (readLog (appendedTo logFile acts))
      | throw (IO.userError "extend")
    let v := priorLandingWB s (preHint st s st.nextChange) (ag.getD (wsId ws)) it b i.files
    IO.println s!"retry={v}"
    return v
  let _ ← timed "guard" fun _ => do
    let S : SnapT := ⟨Thunk.pure ob, .empty, lb, .ok st⟩
    let v := RepairGate.guardB (.agent (.land ws ag it rd j) i) S (ReplanMemo.actsPlan acts)
    IO.println s!"guard_bytes={(encodePlan v).length}"
    return v
  return 0

def profilePrepare (store request : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let .ok st ← timed "load" (fun _ => pure (FState.loadB ob lb)) | throw (IO.userError "load")
  let some (.agent (.land ws ag it rd j) i) := decodeReqB (← IO.FS.readBinFile request)
    | throw (IO.userError "land request")
  let inp : Input := {i.meta with now := 1729}
  let some b := Base.parse inp.base | throw (IO.userError "base")
  let on := (baseOn st b).1
  let rd := rd ++ parseReads inp.reads
  let _ ← timed "hotGate" fun _ => do
    let r := hotGate st
    IO.println s!"hot={r}"
    return r
  let _ ← timed "retryLandKPB" fun _ => do
    let r := retryLandKPB true none ws ag it rd j inp i.files ⟨fun _ => ob.toList⟩ ⟨fun _ => lb.toList⟩ st
    IO.println s!"retry_acts={(r.map List.length)}"
    return r
  let _ ← timed "priorLandingWB" fun _ => do
    let r := priorLandingWB st (preSt st) (ag.getD (wsId ws)) it b i.files
    IO.println s!"prior={r}"
    return r
  let gr ← timed "buildReadsB" fun _ => do
    let v := buildReadsB inp i.files st on rd
    IO.println s!"reads={v.length}"
    return v
  let headTyped := (ReadyPrepare.headPaths st.headView).filter ReadyPrepare.isTyped
  let workTyped := (i.files.map Prod.fst).filter ReadyPrepare.isTyped
  let missing := headTyped.filter fun p => !workTyped.contains p
  IO.println s!"typed_head={headTyped.length} typed_workspace={workTyped.length} missing={missing.map pathStr}"
  let req := ReqB.agent (.land ws ag it rd j) i
  let snap : SnapT := ⟨Thunk.pure ob, .empty, lb, .ok st⟩
  let views ← timed "view-analyses-cold" fun _ => do
    let m := ReplanViews.warm [] (ReplanViews.keys req snap)
    IO.println s!"views={m.length} live={m.map fun e => (e.data.live.getD []).length}"
    return m
  let _ ← timed "view-analyses-warm" fun _ => do
    let m := ReplanViews.warm views (ReplanViews.keys req snap)
    IO.println s!"views={m.length}"
    return m
  let prep := TreeScene.readers views
  let fs ← timed "fieldStatusB" fun _ => do
    let v := prep.fieldStatus st on i.files
    IO.println s!"fields={v.1.length} undecided={v.2.1.length} merged={v.2.2.length}"
    return v
  let _ ← timed "undecided" fun _ => do
    let v := prep.undecided st on []
    IO.println s!"undecided={v.length}"
    return v
  let pr ← timed "p4OnB" fun _ => do
    let v := prep.p4 st i.files on
    IO.println s!"files={v.1.length} dropped={v.2.length} bytes={v.1.foldl (fun n f => n + f.2.size) 0}"
    return v
  let tab := st.main.back?.map (TabI.build st)
  let (sa, memo) ← timed "landStoreG-cold" fun _ => do
    let v := SnapshotMemo.landStoreG [] tab ⟨fun _ => ob.toList⟩ ⟨fun _ => lb.toList⟩ st pr.1 (wsDir ws)
      (ag.getD (wsId ws)) it (rd ++ gr) on st.nextChange
    IO.println s!"bytes={(encodePlan (ReplanMemo.actsPlan v.1)).length} memo={v.2.length}"
    return v
  let _ ← timed "landStoreG-warm" fun _ => do
    let v := SnapshotMemo.landStoreG memo tab ⟨fun _ => ob.toList⟩ ⟨fun _ => lb.toList⟩ st pr.1 (wsDir ws)
      (ag.getD (wsId ws)) it (rd ++ gr) on st.nextChange
    IO.println s!"bytes={(encodePlan (ReplanMemo.actsPlan v.1)).length} memo={v.2.length}"
    return v
  let some (.ok st2) ← timed "afterOn" (fun _ => pure (afterOn st sa))
    | throw (IO.userError "poststate")
  let rep ← timed "reportData" fun _ => do
    let v := Agent.ResolveThin.report st2 st.nextChange
    let .ok (_, c, r) := v | throw (IO.userError "report")
    IO.println s!"edits={c.edits.length} reads={c.reads.length} flags={r.flags.length}"
    return v
  let .ok (_, c, _) := rep | throw (IO.userError "report")
  let src := srcWith st2 (Forge.Thin.storeOfT st2)
  let _ ← timed "declReadsCheap" fun _ => do
    let rs := DeclSkip.reads (st2.changeView c.id) c
      (spanWith (ResolveOwn.groupedSpans st2 src.store c (inPastQ st2 c.id (pastQ st2 (ordOK st2) c.id))))
    IO.println s!"decl_reads={rs.length}"
    return rs
  let _ ← timed "ownCheap" fun _ => do
    let rs := ResolveOwn.ownCheap src c
    IO.println s!"lost={rs.length}"
    return rs
  let extra := withBuildReads j gr (withFieldsB inp i.files j fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk))
  let acts ← timed "reply" fun _ => do
    let v := ReplanReplyFast.reply memo inp j (wsId ws) (wsDir ws) st.nextChange extra pr.2 false rep
    IO.println s!"bytes={(encodePlan (ReplanMemo.actsPlan v.1)).length}"
    return noOut j sa ++ v.1
  let _ ← timed "extend-retry" fun _ => do
    let .ok s := st.extend (readLog (appendedTo objFile acts)) (readLog (appendedTo logFile acts))
      | throw (IO.userError "extend")
    let v := priorLandingWB s (preHint st s st.nextChange) (ag.getD (wsId ws)) it b i.files
    IO.println s!"retry={v}"
    return v
  let S : SnapT := ⟨Thunk.pure ob, .empty, lb, .ok st⟩
  let m ← timed "guard-cold" fun _ => do
    let r := TreeGuardMemo.guard [] (TreeGate.checkedReqB (.agent (.land ws ag it rd j) i))
      (some b) S.st (ReplanMemo.actsPlan acts)
    IO.println s!"guard_bytes={(encodePlan r.1).length} keys={r.2.length}"
    return r.2
  let _ ← timed "guard-warm" fun _ => do
    let r := TreeGuardMemo.guard m (TreeGate.checkedReqB (.agent (.land ws ag it rd j) i))
      (some b) S.st (ReplanMemo.actsPlan acts)
    IO.println s!"guard_bytes={(encodePlan r.1).length} keys={r.2.length}"
    return r.1
  return 0

def main (args : List String) : IO UInt32 := do
  if let ["profile-prepare", store, request] := args then return ← profilePrepare store request
  if let ["profile-land", store, request] := args then return ← profileLand store request
  if let ["capture", store, out] := args then return ← capture store out
  if let ["profile", store, request] := args then return ← profile store request
  let [store, request, out] := args | throw (IO.userError "replancheck STORE REQUEST OUT")
  IO.FS.createDirAll out
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let st ← timed "load" fun _ => do
    match FState.loadB ob lb with
    | .ok st => return st
    | .error e => throw (IO.userError e)
  let some rows := rowsOfFile (← IO.FS.readFile s!"{store}/.mochi-flags")
    | throw (IO.userError "missing/invalid frozen flag table")
  let some originalReq := decodeReqB (← IO.FS.readBinFile request)
    | throw (IO.userError "invalid frozen request")
  let req0 := match originalReq with
    | .agent (.resolve ids ws it rd j) i =>
      ReqB.agent (.resolve ids ws (it ++ "; replan memo differential") rd j) i
    | .agent (.land ws ag it rd j) i =>
      ReqB.agent (.land ws ag (it ++ "; replan memo differential") rd j) i
    | r => r
  let S : SnapT := ⟨Thunk.pure ob, .empty, lb, .ok st⟩
  let tab := st.main.back?.map (TabI.build st)
  let req := prepare S req0
  IO.println s!"fixture main={st.main.size} frontier={st.frontier} next={st.nextChange} rows={rows.length}"
  let rawBefore ← IO.mkRef ByteArray.empty
  let old ← timed "old_initial" fun _ => do
    let p := mkOfResolveCT true (some rows) none tab 1729 req S
    let raw ← encoded out "old-initial-raw" p
    rawBefore.set raw
    encoded out "old-initial" (RepairGate.guardB req S p)
  let retained ← timed "tree-cache-initial" fun _ => do
    let (p, m) := ReplanCache.guarded ReplanCache.empty true (some rows) none tab 1729 req S
    checkEq old (← encoded out "tree-cache-initial" p) "tree-cache-initial"
    let some (_, md) := ReplanCache.decode (ReplanCache.context ReplanCache.empty req S)
        (ReplanCache.encode (ReplanCache.context ReplanCache.empty req S) (p, m))
      | throw (IO.userError "tree packet decode")
    IO.println s!"tree_cache_entries={md.trees.length} tree_answer_bytes={((Codec.list (Codec.option Codec.bool)).enc (TreeGuardMemo.answers md.trees (ReplanCache.context ReplanCache.empty req S))).length}"
    let ctx := ReplanCache.context ReplanCache.empty req S
    let some (wp, wm) := ReplanWire.decode ReplanCache.empty ctx
        (ReplanWire.encode ReplanCache.empty ctx (p, m))
      | throw (IO.userError "delta-wire initial decode")
    checkEq old (← encoded out "delta-wire-initial" wp) "delta-wire-initial"
    return wm
  let retainedViews ← timed "view-cache-initial" fun _ => do
    let (p, m) := ReplanViews.guarded ReplanViews.empty true (some rows) none tab 1729 req S
    checkEq old (← encoded out "view-cache-initial" p) "view-cache-initial"
    let ctx := ReplanViews.context ReplanViews.empty req S
    let packet := ReplanViews.encode ReplanViews.empty ctx (p, m)
    let some (rp, rm) := ReplanViews.decode ReplanViews.empty ctx packet
      | throw (IO.userError "view-cache initial packet")
    checkEq old (← encoded out "view-cache-initial-packet" rp) "view-cache-initial-packet"
    IO.println s!"view_entries={rm.views.length} packet_bytes={packet.length}"
    return rm
  let (cold, memo) ← timed "memo_initial" fun _ => do
    let r := ReplanDelta.mk [] true (some rows) none tab 1729 req S
    let raw ← encoded out "memo-initial-raw" r.1
    checkEq (← rawBefore.get) raw "initial-raw"
    let guarded := (RepairGate.guardB req S r.1, r.2)
    let b ← encoded out "memo-initial" guarded.1
    let packet := ReplanAlign.packetCodec.enc guarded
    let some decoded := ReplanAlign.packetCodec.decode packet | throw (IO.userError "packet decode")
    let packed ← encoded out "packet-plan" decoded.1
    checkEq b packed "packet"
    return (b, decoded.2)
  checkEq old cold "initial"
  IO.println s!"memo_entries={memo.length} memo_bytes={memo.foldl (fun n e => n + ReplanAlign.entryBytes e) 0}"
  -- Replay the next actual production object, if the frozen object suffix has
  -- it. This moves operation allocation as well as the generation. The unique
  -- request intent above prevents treating the comparison as that object's retry.
  let nextObj := st.objs.objs.findSome? fun (_, bytes) =>
    (cobjC.decode bytes.toList).filter (fun o => o.id == st.nextChange)
  let delta ← match nextObj with
    | some o =>
      IO.println s!"delta=production-object id={o.id} edits={o.edits.length} old_next_op={st.nextId}"
      let batch : Crash.Batch := ⟨[cobjC.enc o],
        ([Record.submit (objHash (cobjC.enc o)), .land o.id].map (Record.codec Codec.bytes).enc)⟩
      pure (⟨some batch, [], .acts []⟩ : Plan)
    | none =>
      IO.println "delta=empty-merge (no next object in frozen suffix)"
      let (_, da) ← match st.doMergeHeads "replan-delta" "one intervening empty landing" with
        | .ok x => pure x
        | .error e => throw (IO.userError e)
      pure (ReplanMemo.actsPlan da)
  unless delta.batch.isSome do throw (IO.userError "delta did not append")
  let S2 := S.after delta
  let .ok st2 := S2.st | throw (IO.userError "delta state failed")
  IO.println s!"after_delta main={st2.main.size} next_change={st2.nextChange} next_op={st2.nextId}"
  (← IO.getStdout).flush
  let rows2 := Agent.ResolveThin.extendRows st2 st.main.size rows
  let tab2 := tab.bind fun t => st2.main.back?.map (t.step st2)
  let req2 := prepare S2 req0
  let rawAfter ← IO.mkRef ByteArray.empty
  let full ← timed "old_after_delta" fun _ => do
    let p := mkOfResolveCT true (some rows2) none tab2 1729 req2 S2
    let raw ← encoded out "old-after-delta-raw" p
    rawAfter.set raw
    encoded out "old-after-delta" (RepairGate.guardB req2 S2 p)
  let _ ← timed "tree-cache-after-delta" fun _ => do
    let (p, m) := ReplanCache.guarded retained true (some rows2) none tab2 1729 req2 S2
    checkEq full (← encoded out "tree-cache-after-delta" p) "tree-cache-after-delta"
    IO.println s!"tree_cache_after_entries={m.trees.length}"
    let ctx := ReplanCache.context retained req2 S2
    let some (wp, _) := ReplanWire.decode retained ctx (ReplanWire.encode retained ctx (p, m))
      | throw (IO.userError "delta-wire replan decode")
    checkEq full (← encoded out "delta-wire-after-delta" wp) "delta-wire-after-delta"
    return p
  let _ ← timed "view-cache-after-delta" fun _ => do
    let (p, m) := ReplanViews.guarded retainedViews true (some rows2) none tab2 1729 req2 S2
    checkEq full (← encoded out "view-cache-after-delta" p) "view-cache-after-delta"
    let ctx := ReplanViews.context retainedViews req2 S2
    let packet := ReplanViews.encode retainedViews ctx (p, m)
    let some (rp, _) := ReplanViews.decode retainedViews ctx packet
      | throw (IO.userError "view-cache replan packet")
    checkEq full (← encoded out "view-cache-after-delta-packet" rp) "view-cache-after-delta-packet"
    IO.println s!"view_after_entries={m.views.length} packet_bytes={packet.length}"
    return p
  let fresh ← timed "memo_cold_after_delta" fun _ => do
    let r := ReplanDelta.mk [] true (some rows2) none tab2 1729 req2 S2
    let raw ← encoded out "memo-cold-after-delta-raw" r.1
    checkEq (← rawAfter.get) raw "cold-after-delta-raw"
    encoded out "memo-cold-after-delta" (RepairGate.guardB req2 S2 r.1)
  checkEq full fresh "cold-after-delta"
  let warm ← timed "memo_warm_after_delta" fun _ => do
    let res := ReplanDelta.mk memo true (some rows2) none tab2 1729 req2 S2
    let raw ← encoded out "memo-warm-after-delta-raw" res.1
    checkEq (← rawAfter.get) raw "warm-after-delta-raw"
    if let some batch := res.1.batch then
      let obj := batch.objs.findSome? fun bytes =>
        (cobjC.decode bytes).filter (fun o => o.id == st2.nextChange)
      let some obj := obj | throw (IO.userError "missing current candidate object")
      unless obj.edits.all (fun e => e.id ≥ st2.nextId) do
        throw (IO.userError "stale allocated operation id")
      IO.println s!"fresh_allocated_change={obj.id} edits={obj.edits.length} min_op_bound={st2.nextId}"
    let b ← encoded out "memo-warm-after-delta" (RepairGate.guardB req2 S2 res.1)
    let common := res.2.countP fun e => memo.any fun q => decide (e.input = q.input)
    IO.println s!"after_entries={res.2.length} after_common_keys={common} next={st2.nextChange}"
    return b
  checkEq full warm "warm-after-delta"
  -- Overlap control: an edited document has a different exact key even where its
  -- prefix matches. Both outcomes are checked against the original hunk function.
  let a := ["alpha\n".toUTF8.toList, "beta\n".toUTF8.toList]
  let b := ["alpha\n".toUTF8.toList, "gamma\n".toUTF8.toList]
  let d := ["alpha\n".toUTF8.toList, "delta\n".toUTF8.toList]
  let e : Entry := ⟨key a b, lcsPairs a b⟩
  unless (ReplanAlign.hunk [e] a b).1 == Report.hunks a b &&
      (ReplanAlign.hunk [e] a d).1 == Report.hunks a d do throw (IO.userError "hunk overlap control")
  -- Referenced entries come from the captured parent; new keys stay inline.
  let e2 : Entry := ⟨key a d, lcsPairs a d⟩
  let parent : ReplanCache.Memo := ⟨[e], []⟩
  let changed : ReplanCache.Memo := ⟨[e, e2], []⟩
  let pp : Plan := ⟨none, [], .acts []⟩
  let ctx : List (Array Tree.Op) := []
  let fullPacket := ReplanCache.encode ctx (pp, changed)
  let deltaPacket := ReplanWire.encode parent ctx (pp, changed)
  let some (rp, restored) := ReplanWire.decode parent ctx deltaPacket
    | throw (IO.userError "delta-wire mixed decode")
  checkEq (encodePlan pp).toByteArray (encodePlan rp).toByteArray "delta-wire mixed plan"
  unless (ReplanAlign.hunk restored.align a b).1 == Report.hunks a b &&
      (ReplanAlign.hunk restored.align a d).1 == Report.hunks a d do
    throw (IO.userError "delta-wire referenced/new key control")
  unless deltaPacket.length < fullPacket.length do throw (IO.userError "delta-wire did not reduce packet")
  IO.println s!"wire_mixed_full={fullPacket.length} delta={deltaPacket.length} entries={restored.align.length}"
  IO.println "mismatches 0"
  return 0
