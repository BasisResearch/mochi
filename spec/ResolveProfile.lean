import Mochi.Remote.ReplanViewsLoaded
import Mochi.Hot.BootRowsFast
import Mochi.Impl.Agent.HeaderGraph
import Mochi.Shell.Store
import Mochi.Foot.ResolveAdmission

/-! Private-copy resolve profiler. All timed values are encoded or enumerated
before the ending clock read. Never writes the input store. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

namespace ResolveProfileReference
open Mochi.Remote.ReplanPrepared
open ResolveSelect in
def run (prep : Readers) (m : ReplanAlign.Memo) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) : Result (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then (failA json "a workspace cannot be inside .mochi", m) else
  match Base.parse inp.base with
  | none => (failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)", m)
  | some b =>
    let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
    match priorLandingWB st (preSt st) (wsId ws) rit b files with
    | some c => (retryActsB inp files json (wsId ws) dir o.get l.get b c
        (resolveExtra inp.now (wsId ws) ids), m)
    | none =>
    let finishLand : Unit → Result (List Action) := fun _ =>
      if !(baseOn st b).2 then
        (failA json "main has moved since this workspace was checked out from the head; make a new workspace", m)
      else
        let rd := rd ++ parseReads inp.reads
        let gr := buildReads inp files st (baseOn st b).1 rd
        let fs := prep.fieldStatus st (baseOn st b).1 files
        let us := prep.undecided st (baseOn st b).1 ids
        if !us.isEmpty then (failA json (undecidedMsg us), m) else
        resolveChecked prep m inp files json (wsId ws) o l st dir (wsId ws) rit (rd ++ gr)
          b (baseOn st b).1 st.nextChange
          (ResolveNamed.callback inp files json gr fs.1 fs.2.1 fs.2.2 rows (mainOf st).length inp.now (wsId ws) ids)
    if idsKnownL rows (Forge.Thin.storeOfT st) ids then finishLand () else
    match ResolveItems.items rows st with
    | .error e => (failA json e, m)
    | .ok its =>
    match ids.find? fun id => !its.any (·.id == id) with
    | some id => (failA json s!"unknown conflict {id} (see mochi conflicts)", m)
    | none => finishLand ()

 theorem run_eq : @run = @ReplanPrepared.runResolve := by rfl
end ResolveProfileReference

def phase {α : Type} (label : String) (f : Unit → IO α) : IO α := do
  IO.println s!"START {label}"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let r ← f ()
  IO.println s!"PHASE {label} {(← IO.monoMsNow) - start} ms"
  (← IO.getStdout).flush
  return r

def forceActs (xs : List Action) : IO Unit := do
  let bytes := (Codec.list C.action).enc xs
  IO.println s!"actions={xs.length} bytes={bytes.length}"

def checkLive : IO Nat := do
  let mut count := 0
  let lists : List (List Nat) := [[], [0], [9,2,9,1,0,2], [100,7,7,3,99], [32,31,30,0], List.range 40]
  for n in List.range 44 do
    for fs in lists do
      let expected := (List.range n).filter (fun f => fs.contains f)
      unless LiveConflicts.listed n fs == expected do
        throw (IO.userError s!"live inode order/bound differs: {n}/{fs}")
      count := count + 1
  let cs : List CObj := [⟨1, [], [], ⟨"fixture", "sparse inode ids"⟩,
    [.tree 1 (.mk .root "x" .file), .line "f" ["1"] 31 (.ins .start .stop)], []⟩]
  let S := cs.map Forge.Thin.expandT
  for fs in lists do
    for d in [0,1,2,3] do
      let src : Forge.Repo.Src := ⟨S, [1], fun f => if f % (d+1) == 0 then none else some [], [], fun _ => none⟩
      for fo in [none, some (fs.map fun f => (f, [s!"{f}"]))] do
        let expected := match fo with
          | none => Forge.Repo.conflictedInodes src
          | some files => (Forge.Repo.conflictedInodes src).filter (fun f => files.any (·.1 == f))
        unless LiveConflicts.fromFiles src fo == expected do
          throw (IO.userError "live conflict list differs on arbitrary source")
        count := count + 1
  return count

def checkRoots : IO Nat := do
  let a : Tree.Op := ⟨3,.mk .root "a.txt" .file,[1,2]⟩
  let b : Tree.Op := ⟨3,.mk .root "a.txt" .file,[2,1]⟩
  let d : Tree.Op := ⟨3,.mk .root "other.txt" .file,[1,2]⟩
  let mut count := 0
  for pool in [({} : Std.HashMap Nat Tree.Op), ({} : Std.HashMap Nat Tree.Op).insert 3 a,
      ({} : Std.HashMap Nat Tree.Op).insert 3 b, ({} : Std.HashMap Nat Tree.Op).insert 3 d] do
    for ops in [#[],#[a],#[b],#[d],#[a,b,d]] do
      let actual := (Foot.ResolveRoots.shareRoot pool (.tree ops {})).treeOps
      unless decide (actual = ops) do throw (IO.userError "tree operation sharing changed a value")
      count := count + 1
  IO.println s!"tree sharing comparisons {count}; mismatches 0"
  return count

def checkSmall : IO UInt32 := do
  let _ ← checkRoots
  let live ← checkLive
  IO.println s!"live inode comparisons {live}; mismatches 0"
  let mut count := 0
  let mut admissionCount := 0
  for conflict in [false, true] do
    let path : Nat := if conflict then 1 else 2
    let cs : List CObj :=
      [⟨1, [], [], ⟨"seed", "two files"⟩,
        [.tree 1 (.mk .root "a.txt" .file), .tree 2 (.mk .root "b.txt" .file),
         .line "f" ["1"] 3 (.ins .start .stop), .line "f" ["2"] 4 (.ins .start .stop)],
        [(3, "a".toUTF8), (4, "b".toUTF8)]⟩,
       ⟨2, [1], [fileKey 2], ⟨"left", "left"⟩,
        [.line "f" ["1"] 5 (.ins (.atom 3) .stop)], [(5, "left".toUTF8)]⟩,
       ⟨3, [1], [fileKey 1], ⟨"right", "right"⟩,
        [.line "f" [toString path] 6 (.ins (.atom (if conflict then 3 else 4)) .stop)],
        [(6, "right".toUTF8)]⟩]
    let ob := (frames (cs.map cobjC.enc)).toByteArray
    let lb := (writeRecords Codec.bytes (cs.flatMap fun c => [.submit (objHash (cobjC.enc c)), .land c.id])).toByteArray
    let .ok st := FState.loadB ob lb | throw (IO.userError "fixture failed to load")
    let D : Foot.StoreRd := ⟨Foot.Rd.ofState st,st.objs.get⟩
    let snap : RdMachine.SnapF := ⟨Thunk.pure ob,ByteArray.empty,lb,.ok D⟩
    let cache := Foot.makeKeys D.reads.obj D.reads.storeOrder.toList
    let files := (viewFilesAny st st.headView).map fun (p, b) => (p, b.toByteArray)
    let rows := [(3, if conflict then [Flag.stale, Flag.conflicted] else [Flag.stale])]
    let prep := TreeScene.readers []
    let o := Thunk.pure ob.toList
    let l := Thunk.pure lb.toList
    for j in [false, true] do
      for ids in [[], ["L3"], ["F1"], ["F1", "L3"], ["L3", "F1", "F1"],
          ["unknown", "F1"], ["F1", "unknown"], ["L999", "other"], ["L3", "L999"],
          ["F999", "L3"], ["L3", "F1", "L3"]] do
        for base in [(Base.head st.frontier).render, (Base.change 2).render,
            (Base.head [1]).render, "bad"] do
          for ws in ["probe", ".mochi/bad"] do
            let i : InputB := { files := files, base := base.toUTF8, now := 1729 }
            let cmd := ACmd.withFlagReads st i.meta (.resolve ids ws "probe" [] j)
            let req := ReqB.agent cmd i
            let before := RdMachine.planResolveSnapshots none cache false (some rows) 1729 req snap
            let after := RdMachine.planResolveSharedAdmission none cache false (some rows) 1729 req snap
            unless eqB (C.plan.enc before).toByteArray (C.plan.enc after).toByteArray do
              throw (IO.userError s!"admission comparison {admissionCount}")
            admissionCount := admissionCount + 1
            let .resolve _ _ _ rd _ := cmd | throw (IO.userError "bad fixture command")
            let expected := ResolveProfileReference.run prep [] rows ids ws "probe" rd j i.meta files o l st
            let got := ReplanPrepared.runResolveSelected prep [] rows ids ws "probe" rd j i.meta files o l st
            let freeze := fun (r : List Action × ReplanAlign.Memo) =>
              (ReplanAlign.packetCodec.enc (ReplanMemo.actsPlan r.1, r.2)).toByteArray
            unless eqB (freeze expected) (freeze got) do throw (IO.userError s!"comparison {count} differs")
            count := count + 1
            if let some batch := (ReplanMemo.actsPlan got.1).batch then
              let st2 ← IO.ofExcept (st.extend batch.objs batch.recs)
              let rows2 := Agent.ResolveThin.extendRows st2 st.main.size rows
              for m in [[], got.2] do
                let expected := ResolveProfileReference.run prep m rows2 ids ws "probe" rd j i.meta files o l st2
                let actual := ReplanPrepared.runResolveSelected prep m rows2 ids ws "probe" rd j i.meta files o l st2
                unless eqB (freeze expected) (freeze actual) do throw (IO.userError s!"retry comparison {count} differs")
                count := count + 1
  IO.println s!"comparisons {count}; mismatches 0"
  IO.println s!"shared admission comparisons {admissionCount}; mismatches 0"
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["check"] then return ← checkSmall
  let store :: out :: mode :: rest := args | throw (IO.userError "usage: resolveprofile STORE OUTPUT_PREFIX capture|whole|parts [EXACT_FLAGS]")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let (st, rows) ← phase "load and historical flags (setup)" fun _ => do
    let r ← if let some file := rest.head? then do
        let lines := (← IO.FS.readFile file).splitOn "\n"
        let head := lines.headD ""
        let fields := head.splitOn " "
        let lh := lb.foldl (fun r a => mixHash r (hash a)) 7
        unless fields.take 4 == ["mochi-flags", "1", toString lb.size, toString lh] do
          throw (IO.userError "flags file is not for the exact input log")
        let rows ← IO.ofExcept ((lines.drop 1).filter (· != "") |>.mapM fun line => do
          let [i, fs] := line.splitOn " " | throw "bad flags row"
          let some i := i.toNat? | throw "bad flags id"
          let fs ← fs.toList.mapM fun c => match c with
            | 'k' => pure Flag.clean | 'c' => pure .conflicted | 's' => pure .stale | _ => throw "bad flag"
          pure (i, fs))
        let st ← IO.ofExcept (FState.loadB ob lb)
        unless fields[4]? == some (toString st.main.size) do throw (IO.userError "flags main length differs")
        pure (st, rows)
      else IO.ofExcept (loadRowsHashB ob lb)
    IO.println s!"changes={r.1.storeOrder.size} main={r.1.main.size} rows={r.2.length}"
    return r
  let h := st.main.back?.getD 0
  let (cmd, i) ← if let some file := rest[1]? then do
      let body ← IO.FS.readBinFile (System.FilePath.mk file)
      let some (.agent cmd@(.resolve ..) inp) := decodeReqB body
        | throw (IO.userError "expected an encoded resolve request")
      pure (cmd, inp)
    else do
      let files ← phase "workspace at head (setup)" fun _ => do
        let fs := (viewFilesAny st st.headView).map fun (p, b) => (p, b.toByteArray)
        IO.println s!"files={fs.length} content_bytes={fs.foldl (fun n x => n + x.2.size) 0}"
        return fs
      let ids ← phase "choose named items (setup)" fun _ => do
        let its ← IO.ofExcept (ResolveItems.items rows st)
        let named := ((its.filter fun it => it.isOpen && it.id.startsWith "L").map (·.id)).getLast?
        let ids := named.toList ++ ((its.filter fun it => it.isOpen && it.id.startsWith "F").map (·.id)).eraseDups
        unless !ids.isEmpty do throw (IO.userError "head has no open items to profile")
        IO.println s!"ids={ids}"
        return ids
      let i : InputB := {
        files := files
        base := (Base.change h).render.toUTF8
        imports := (HeaderGraph.render (HeaderGraph.headerGraphB files)).toByteArray
        now := 1729 }
      pure (ACmd.resolve ids "resolve-profile" "private head resolve profile" [] true, i)
  let .resolve ids ws it _ _ := cmd | throw (IO.userError "expected resolve")
  let files := i.files
  let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
  IO.FS.writeBinFile (out ++ ".request.bin") (encodeAgentB cmd i)
  let lh := lb.foldl (fun r a => mixHash r (hash a)) 7
  let body := String.join (rows.map fun (n, fs) => s!"{n} {String.join (fs.map fun f => match f with | .clean => "k" | .conflicted => "c" | .stale => "s")}\n")
  IO.FS.writeFile (out ++ ".flags") (s!"mochi-flags 1 {lb.size} {lh} {st.main.size}\n" ++ body)
  let req ← phase "prepare inherited reads" fun _ => do
    let cmd := ACmd.withFlagReads st i.meta cmd
    let bytes := encodeAgentB cmd i
    IO.println s!"prepared_bytes={bytes.size}"
    return ReqB.agent cmd i
  if mode == "capture" then return 0
  if mode == "validate-parts" then
    let old ← phase "complete conflicts list for preflight" fun _ => do
      let r ← IO.ofExcept (ResolveItems.items rows st)
      let b := respForB version (.acts (r.map fun i => outJ i.json))
      IO.println s!"items={r.length} bytes={b.size}"
      return r
    let selected ← phase "selected conflicts list for preflight" fun _ => do
      let r ← IO.ofExcept (ResolveContext.items ids rows st)
      let b := respForB version (.acts (r.map fun i => outJ i.json))
      IO.println s!"items={r.length} bytes={b.size}"
      return r
    let render := fun its => respForB version (.acts (its.map fun i => outJ i.json))
    unless eqB (render selected) (render (old.filter fun it => ids.contains it.id)) do
      throw (IO.userError "selected items differ")
    IO.println "mismatches 0"
    return 0
  let S : SnapT := ⟨Thunk.pure ob, .empty, lb, .ok st⟩
  if mode == "whole" then
    let _ ← phase "complete guarded planner and packet" fun _ => do
      let res := ReplanViewsLoaded.guarded ReplanViews.empty true (some rows) none none 1729 req S
      let ctx := ReplanViews.context ReplanViews.empty req S
      let bytes := (ReplanViews.encode ReplanViews.empty ctx res).toByteArray
      IO.FS.writeBinFile (out ++ ".packet") bytes
      IO.FS.writeBinFile (out ++ ".plan") (encodePlan res.1).toByteArray
      IO.println s!"packet_bytes={bytes.size} batch={res.1.batch.isSome}"
    return 0
  let _ ← phase "selected item preflight" fun _ => do
    let r ← IO.ofExcept (ResolveContext.items ids rows st)
    let b := respForB version (.acts (r.map fun i => outJ i.json))
    IO.FS.writeBinFile (out ++ ".preflight") b
    IO.println s!"items={r.length} bytes={b.size}"
  let w ← phase "prepare shared tree scenes" fun _ => do
    let ks := ReplanViews.keys req S
    let w := ReplanViews.warm [] ks
    let b := (Codec.list TreeScene.dataCodec).enc (w.map (·.data))
    IO.println s!"scene_bytes={b.length}"
    return w
  let prep := TreeScene.readers w
  let .agent (.resolve _ _ _ rd _) _ := req | throw (IO.userError "unexpected request")
  let inp := i.meta
  let on := some h
  let _ ← phase "retry and known ids" fun _ => do
    IO.println s!"prior={priorLandingWB st (preSt st) ws rit (.change h) files} known={idsKnownL rows (Forge.Thin.storeOfT st) ids}"
  let gr ← phase "build graph reads" fun _ => do
    let r := ResolveSelect.buildReads inp files st on rd
    IO.println s!"graph_reads={r.length}"
    return r
  let fs ← phase "field status" fun _ => do
    let r := prep.fieldStatus st on files
    IO.println s!"field_rows={r.1.length}/{r.2.1.length}/{r.2.2.length}"
    return r
  let _ ← phase "undecided" fun _ => IO.println s!"undecided={(prep.undecided st on ids).length}"
  let pr ← phase "P4 workspace" fun _ => do
    let r := prep.p4 st files on
    IO.println s!"files={r.1.length} dropped={r.2.length}"
    return r
  let extra := ResolveContext.callback inp files true gr fs.1 fs.2.1 fs.2.2 rows st.main.size 1729 ws ids
  let stored ← phase "snapshot and land" fun _ => do
    let r := SnapshotMemo.landResult [] st pr.1 ws rit (rd ++ gr) on st.nextChange
    forceActs r.1.1
    IO.println s!"post={r.1.2.isSome}"
    return r
  let some st2 := stored.1.2 | throw (IO.userError "no post state")
  let rep ← phase "landing report" fun _ => do
    let r ← IO.ofExcept (Agent.ResolveThin.report st2 st.nextChange)
    IO.println s!"edits={r.2.1.edits.length} flags={r.2.2.flags.length}"
    return r
  if mode == "callback-parts" then
    let rows2 ← phase "extend flags" fun _ => do
      let r := Agent.ResolveThin.extendRows st2 st.main.size rows
      IO.println s!"rows={r.length}"
      return r
    let ss ← phase "callback thin store" fun _ => do
      let r := Forge.Thin.storeOfT st2
      IO.println s!"store={r.length} edits={(r.map (·.edits.length)).foldl (· + ·) 0}"
      return r
    let src := srcWith st2 ss
    let fo ← phase "callback live files" fun _ => do
      let r := Mochi.Forge.Repo.files src
      IO.println s!"files={r.map List.length}"
      return r
    let cs ← phase "callback conflicted inode scan" fun _ => do
      let r := ResolveContext.conflicts src fo
      IO.println s!"conflicts={r.length}"
      return r
    let cf ← phase "callback conflict paths" fun _ => do
      let r := conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs
      IO.println s!"conflicts={r.length}"
      return r
    let dr ← phase "callback dropped files" fun _ => do
      let r := ResolveContext.dropped src
      IO.println s!"dropped={r.length}"
      return r
    let tc ← phase "callback tree conflicts" fun _ => do
      let r := treeConflicts src.tree
      IO.println s!"tree_conflicts={r.length}"
      return r
    let hh ← phase "callback change cache" fun _ => do
      let r := ResolveItems.cacheChanges ss
      IO.println s!"changes={r.length}"
      return r
    let _ ← phase "callback selected landing rows" fun _ => do
      let r := (rows2.filter fun (n, _) => ids.contains s!"L{n}").filterMap fun (n, fs) =>
        ResolveItems.landingPrepared src fo cf dr ss (mainOf st2) hh tc n fs
      let b := respForB version (.acts (r.map fun i => outJ i.json))
      IO.println s!"rows={r.length} bytes={b.size}"
    let items ← phase "select named items" fun _ => do
      let r := ResolveContext.select ids rows2 st2
      let its ← IO.ofExcept r
      let b := respForB version (.acts (its.flatMap fun i => [outJ i.json]))
      IO.println s!"items={its.length} bytes={b.size}"
      return r
    let _ ← phase "render named resolve extra" fun _ => do
      let r := resolveExtraOf 1729 ws ids items rep.2.1
      forceActs (r.1 ++ [outJ (.obj r.2.1), .exit r.2.2])
    let _ ← phase "fast reply control" fun _ => do
      let r := ReplanReplyFast.reply stored.2 inp true ws (wsDir ws) st.nextChange
        (fun st _ c r => extra st c r) pr.2 false (.ok rep)
      forceActs r.1
    return 0
  let _ ← phase "named resolve callback" fun _ => do
    let r := extra st2 rep.2.1 rep.2.2
    let b := respForB version (.acts (r.1 ++ [outJ (.obj r.2.1), .exit r.2.2]))
    IO.println s!"extra_bytes={b.size}"
  let reply ← phase "complete reply" fun _ => do
    let r := ReplanReplyFast.reply stored.2 inp true ws (wsDir ws) st.nextChange
      (fun st _ c r => extra st c r) pr.2 false (.ok rep)
    forceActs r.1
    return r
  let _ ← phase "post retry safety check" fun _ => do
    let acts := noOut true stored.1.1 ++ reply.1
    let r := ReplanMemo.resolveFinish inp files true st ws rit (.change h) st.nextChange (acts, some st2)
    forceActs r
  return 0
