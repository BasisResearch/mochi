import Mochi.Hot.ConflictPaths
import Mochi.Hot.SpanRanks
import Mochi.Remote.BootRowsOnce
import Mochi.Remote.ReplanViewsLoaded
import C27LandReadsBaseline
import Mochi.Hot.DeclReadsIndex
import Mochi.Hot.LandHB
import Mochi.Hot.ThunkedI
import Mochi.Hot.ThunkedK
import Mochi.Impl.Fast.SnapshotBA
import Mochi.Impl.Fast.LoadB
import Mochi.Shell.Store
import Mochi.Impl.Agent.HeaderGraph
import Mochi.Remote.PlanT
import Mochi.Remote.ReplanMemo
import Mochi.Hot.BootRowsB

/-! Read-only loaded-state landing phase profiler. No workspace walk and no writes to the input store. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Remote

/-- Private_Clean+Private_Dirty of this process, in MB: the same quantity
`mochid_fork.c` charges a planning child against `--plan-child-mb`. -/
def privateMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/smaps_rollup"
    let kb := s.splitOn "\n" |>.foldl (init := 0) fun n line =>
      if line.startsWith "Private_Clean:" || line.startsWith "Private_Dirty:" then
        n + ((line.splitOn " ").filter (· != "") |>.getD 1 "0" |>.toNat?.getD 0)
      else n
    return kb / 1024
  catch _ => return 0

def timed {α : Type} (label : String) (f : Unit → IO α) : IO α := do
  IO.println s!"START {label}"
  (← IO.getStdout).flush
  let m0 ← privateMB
  let start ← IO.monoMsNow
  let result ← f ()
  let ms := (← IO.monoMsNow) - start
  let m1 ← privateMB
  IO.println s!"PHASE {label} {ms} ms priv_mb={m0}->{m1}"
  (← IO.getStdout).flush
  return result

/-- A reconstructed request, not a recording of the original RPC. Force whole
plan/packet encodings inside the timer, including the server's tree guard. -/
def whole (args : List String) (mode : String) (o l : ByteArray) (st : FState)
    (c : CObj) (files : WorkspaceB) (imports : Bytes) : IO Unit := do
  let out := args.getD 4 "/tmp/c27-land-whole"
  let resolve := mode.contains "resolve"
  let tops := ((st.changeView (c.deps.headD 0)).get treePath).treeOps.toList
  let some tree := TreeK.flatten ⟨tops⟩ | throw (IO.userError "base tree does not flatten")
  let tm := firstMap tree
  let reads := c.reads.filterMap fun k => match k with
    | ["f", n] => n.toNat?.bind fun f => pathOfM tm (tree.length+1) (.inode f)
    | _ => none
  unless readKeysIndexed tops reads == c.reads do
    throw (IO.userError "stored read keys do not reconstruct exactly")
  let graph := if mode.contains "stored" then ByteArray.empty else imports.toByteArray
  let i : InputB := { files := files, base := (Base.render (.change (c.deps.headD 0))).toUTF8, imports := graph, now := 1729 }
  let it := c.info.intent ++ "; reconstructed whole-planner profile"
  let cmd := if resolve then ACmd.resolve ((args.getD 5 "L778").splitOn ",") c.info.agent it reads true
    else ACmd.land c.info.agent (some c.info.agent) it reads true
  let req0 := ReqB.agent cmd i
  IO.FS.writeBinFile (out++".original.cobj") (cobjC.enc c).toByteArray
  IO.FS.writeBinFile (out++".request.bin") (encodeAgentB cmd i)
  IO.FS.writeBinFile (out++".resolve.bin") (encodeAgentB
    (.resolve ((args.getD 5 "L778").splitOn ",") c.info.agent it reads true) i)
  IO.println s!"RECONSTRUCTED kind={if resolve then "resolve" else "land"} base={c.deps.headD 0} files={files.length} restored_reads={reads.length}; facts/policy/pending absent; graph={if graph.isEmpty then "absent" else "regenerated"}"
  if mode.startsWith "capture" then return
  let rows ← if resolve then timed "flags table (setup)" fun _ => do
      let (_, rows) ← IO.ofExcept (loadRowsB o l)
      IO.println s!"rows={rows.length}"
      let lh := l.foldl (fun r a => mixHash r (hash a)) 7
      let body := String.join (rows.map fun (n, fs) => s!"{n} {String.join (fs.map fun f => match f with | .clean => "k" | .conflicted => "c" | .stale => "s")}\n")
      IO.FS.writeFile (out++".flags") (s!"mochi-flags 1 {l.size} {lh} {st.main.size}\n"++body)
      return some rows
    else pure none
  let S : SnapT := ⟨Thunk.pure o, .empty, l, .ok st⟩
  let req ← timed "prepReq" fun _ => do
    let req := match cmd with
      | .resolve .. => ReqB.agent (ACmd.withFlagReads st i.meta cmd) i
      | _ => req0
    let bytes := match req with
      | .agent a inp => encodeAgentB a inp
      | _ => ByteArray.empty
    IO.println s!"prepared bytes={bytes.size}"
    return req
  let _ ← timed "hot gate" fun _ => IO.println s!"hot={hotGate st}"
  let tab ← timed "TabI.build (setup)" fun _ => do
    let t := st.main.back?.map (TabI.build st)
    IO.println s!"tab entries={(t.map (·.m.size)).getD 0}"
    return t
  if mode.startsWith "whole-land-snapinside" then
    -- SPEED-land-uploads-everything: time INSIDE `doSnapshotG` rather than around
    -- it. The phases below are its own body -- `viewDeps`, then `snapG` (which on a
    -- numbered base with a tab is `snapshotT`), then `finish` -- plus the two things
    -- a delta protocol would have to leave alone: the per-file base render `linesG`
    -- and the count of files that actually differ.
    let on := c.deps.head?
    let i0 := on.getD 0
    let pr ← timed "snapinside: p4OnB (setup)" fun _ => do
      let r := p4OnB st files on
      IO.println s!"files={r.1.length} bytes={r.1.foldl (fun n f => n+f.2.size) 0}"
      return r
    let W := pr.1
    let v ← timed "snapinside: viewDeps" fun _ => do
      let v := st.changeView i0
      IO.println s!"tops={(v.get treePath).treeOps.size}"
      return v
    let tops := (v.get treePath).treeOps.toList
    let some t := tab | throw (IO.userError "no base tab")
    let T := linesG st t i0
    let lp := (Agent.livePairs v).map (·.1)
    let _ ← timed "snapinside: linesG over every live file (pass 1)" fun _ => do
      let n := lp.foldl (fun n f => n + ((T f).map (·.length)).getD 0) 0
      IO.println s!"files={lp.length} lines={n}"
    let _ ← timed "snapinside: linesG over every live file (pass 2)" fun _ => do
      let n := lp.foldl (fun n f => n + ((T f).map (·.length)).getD 0) 0
      IO.println s!"files={lp.length} lines={n}"
    let live ← timed "snapinside: liveOf + thunkT (base entries)" fun _ => do
      let e := Mochi.Impl.Fast.liveOf v tops (thunkT v T)
      IO.println s!"entries={e.length} with_lines={(e.filter (·.2.2.2.isSome)).length}"
      return e
    let wm := firstMap W
    let _ ← timed "snapinside: files that DIFFER from the base" fun _ => do
      let d := live.filter fun e => e.2.2.1 && (match T e.1, wm[e.2.1]? with
        | some lsf, some bytes => !BuiltRootsStream.same lsf bytes
        | _, _ => true)
      IO.println s!"differ={d.length} of {(live.filter (·.2.2.1)).length} live files"
    let o ← timed "snapinside: snapCoreMemo on prepared entries (the diff)" fun _ => do
      let r := SnapshotMemo.snapCoreMemo [] v W st.nextChange [i0] ⟨c.info.agent, it⟩ st.nextId reads tops live
        (fun m b f th bytes => SnapshotMemo.lineOpsT m T b v f th bytes)
      IO.println s!"edits={r.1.edits.length} texts={r.1.texts.length} bytes={(cobjC.enc r.1).length}"
      return r.1
    let _ ← timed "snapinside: snapshotT whole (liveOf and diff together)" fun _ => do
      let r := SnapshotMemo.snapshotT [] v T W st.nextChange [i0] ⟨c.info.agent, it⟩ st.nextId reads
      IO.println s!"edits={r.1.edits.length} bytes={(cobjC.enc r.1).length}"
    let _ ← timed "snapinside: snapshotA whole (no tab: eager fileLinesA)" fun _ => do
      let r := SnapshotMemo.snapshotA [] v W st.nextChange [i0] ⟨c.info.agent, it⟩ st.nextId reads
      IO.println s!"edits={r.1.edits.length} bytes={(cobjC.enc r.1).length}"
    let _ ← timed "snapinside: finish (putObj + submit + land)" fun _ => do
      let r ← IO.ofExcept (SnapshotMemo.finish st on o)
      IO.println s!"actions={r.2.length} main={r.1.main.size}"
    return
  if mode.startsWith "whole-land-current-parts" then
    let inp := i.meta
    let on := c.deps.head?
    let ws := c.info.agent
    let dir := wsDir ws
    let warm ← timed "current: tree preparation" fun _ => do
      let w := ReplanViews.warm [] (ReplanViews.keys req S)
      IO.println s!"scenes={w.length} live={w.foldl (fun n e => n + (e.data.live.getD []).length) 0}"
      return w
    let prep ← timed "current: tree readers" fun _ => do
      let p := TreeScene.readers warm
      IO.println s!"readers built"
      return p
    let _ ← timed "current: retry" fun _ => IO.println s!"retry={priorLandingWB st (preSt st) ws it (.change (c.deps.headD 0)) files}"
    let gr ← timed "current: graph reads" fun _ => do
      let r := buildReadsB inp files st on reads
      IO.println s!"reads={r.length}"
      return r
    let fs ← timed "current: fields" fun _ => do
      let r := prep.fieldStatus st on files
      IO.println s!"fields={r.1.length}/{r.2.1.length}/{r.2.2.length}"
      return r
    let _ ← timed "current: undecided" fun _ => IO.println s!"open={(prep.undecided st on []).length}"
    let pr ← timed "current: P4" fun _ => do
      let r := p4OnB st files on
      IO.println s!"files={r.1.length} bytes={r.1.foldl (fun n f => n+f.2.size) 0}"
      IO.println s!"dropped={r.2.length}"
      return r
    let stored ← timed "current: snapshot and merge" fun _ => do
      let r := SnapshotMemo.landStoreG [] tab ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st pr.1 dir ws it (reads ++ gr) on st.nextChange
      IO.println s!"bytes={((Codec.list C.action).enc r.1).length} memo={r.2.length}"
      return r
    let st2 ← timed "current: replay own actions" fun _ => do
      let some (.ok r) := afterOn st stored.1 | throw (IO.userError "afterOn")
      IO.println s!"post={r.main.size}"
      return r
    let rep ← timed "current: report" fun _ => do
      let r ← IO.ofExcept (Agent.ResolveThin.report st2 st.nextChange)
      IO.println s!"flags={r.2.2.flags.length}"
      return r
    if mode.contains "rank" then
      let ss ← timed "rank: thin store" fun _ => do
        let x := Mochi.Forge.Thin.storeOfT rep.1
        IO.println s!"changes={x.length} edits={x.foldl (fun n c => n+c.edits.length) 0}"
        return x
      let cc := rep.2.1
      let rr := rep.2.2
      let src := srcWith rep.1 ss
      let pp ← timed "rank: past" fun _ => do
        let p := inPastQ rep.1 cc.id (pastQ rep.1 (ordOK rep.1) cc.id)
        IO.println s!"past={(ss.filter fun d => p d.id).length}"
        return p
      let rs ← timed "rank: declaration reads" fun _ => do
        let r := DeclSkip.reads (rep.1.changeView cc.id) cc (spanWith (ResolveOwn.groupedSpans rep.1 ss cc pp))
        -- keep the two sums apart: the first field is an inode, not a size, and
        -- adding it into a byte total inflates the figure
        let ids := r.foldl (fun n e => n+e.1) 0
        let txt := r.foldl (fun n e => n+e.2.utf8ByteSize) 0
        let mx := r.foldl (fun n e => max n e.2.utf8ByteSize) 0
        let distinct := (r.map (·.2)).eraseDups
        IO.println s!"reads={r.length} text_bytes={txt} max_text={mx} id_sum={ids} distinct_texts={distinct.length} distinct_bytes={distinct.foldl (fun n s => n+s.utf8ByteSize) 0}"
        return r
      let _ ← timed "rank: declaration witnesses" fun _ => do
        let r := declWitnessesH ss (inMainBut rep.1 cc.id) cc pp rs
        IO.println s!"witnesses={r.length} names={r.foldl (fun n e => n+e.2.length) 0}"
      let _ ← timed "rank: own dropped files" fun _ => do
        let r := (ResolveOwn.ownCheap src cc).filter fun (f, cs) => removesB cc f || cs.contains cc.id
        IO.println s!"lost={r.length} ids={r.foldl (fun n e => n+e.1+e.2.length) 0}"
      let _ ← timed "rank: tree bad" fun _ => IO.println s!"bad={decide (treePath ∈ cc.writes) && !(treeConflicts src.tree).isEmpty}"
      -- A/B in one process: the plain forms against the hoisted `Q` forms, so the
      -- comparison cannot be explained by machine load. `reportJQ_eq` and
      -- `landEventsQ_eq` say the outputs are identical; the printed byte counts
      -- check that here too.
      let _ ← timed "rank: report json" fun _ => do
        let r := String.ofList (Mochi.Forge.Json.J.enc (.obj (reportJ src ss cc rr)))
        IO.println s!"bytes={r.utf8ByteSize}"
      let _ ← timed "rank: report json HOISTED" fun _ => do
        let r := String.ofList (Mochi.Forge.Json.J.enc (.obj (reportJQ src (Mochi.Forge.Repo.files src) ss cc rr)))
        IO.println s!"bytes={r.utf8ByteSize}"
      let _ ← timed "rank: land events" fun _ => IO.println s!"bytes={((Codec.list C.action).enc (landEvents inp.now ws src ss cc rr)).length}"
      let _ ← timed "rank: land events HOISTED" fun _ => IO.println s!"bytes={((Codec.list C.action).enc (landEventsQ inp.now ws src (Mochi.Forge.Repo.files src) ss cc rr)).length}"
      let _ ← timed "rank: Mochi.Forge.Repo.files src once" fun _ => do
        let r := Mochi.Forge.Repo.files src
        IO.println s!"live_files={(r.map (·.length)).getD 0} reads={cc.reads.length} conflicts={rr.conflicts.length}"
      let _ ← timed "rank: live vs dead read keys" fun _ => do
        let fo := Mochi.Forge.Repo.files src
        let live := cc.reads.filter (liveKeyQ fo)
        IO.println s!"reads={cc.reads.length} live={live.length} dead={cc.reads.length - live.length} tree_flattens={(TreeK.flatten ⟨src.tree⟩).isSome}"
      -- Every dead key falls through to `lastPath src.tree`, which folds ALL the
      -- tree ops once per level of the path, once per key. `lastPathM` indexes the
      -- same fold. Compare them on the same keys, in one process.
      let inodes := cc.reads.filterMap keyInode
      let _ ← timed "rank: lastPathOf per key (fold)" fun _ => do
        let r := inodes.filterMap (lastPathOf src)
        IO.println s!"keys={inodes.length} resolved={r.length}"
      let _ ← timed "rank: lastPathM per key (indexed)" fun _ => do
        let m := lastLocMap src.tree
        let r := inodes.filterMap (lastPathM m (src.tree.length + 1))
        IO.println s!"keys={inodes.length} resolved={r.length}"
      -- Threading one shared map through the reply means editing a chain of
      -- near-duplicate reply bodies and their congruence lemmas. A `csimp` on
      -- `lastPath` alone needs no signature change anywhere, but then the map is
      -- rebuilt on every call. Is that still a win? Measure it, do not reason.
      let _ ← timed "rank: lastPathM per key (map rebuilt per call)" fun _ => do
        let r := inodes.filterMap fun f =>
          lastPathM (lastLocMap src.tree) (src.tree.length + 1) f
        IO.println s!"keys={inodes.length} resolved={r.length}"
      let _ ← timed "rank: extra callback" fun _ => do
        let r := ReplanDelta.landExtra inp files true gr fs rep.1 cc rr
        IO.println s!"bytes={((Codec.list C.action).enc r.1).length}"
        IO.println s!"json={(String.ofList (Mochi.Forge.Json.J.enc (.obj r.2.1))).utf8ByteSize} code={r.2.2}"
      -- Which half of landExtra costs it: withBuildReads or withFieldsB's staleViaB?
      -- Do not assume; the flags decide whether staleViaB even gets past its guard.
      IO.println s!"FLAGS imports_empty={inp.imports.isEmpty} stale_flagged={decide (Flag.stale ∈ rr.flags)} flags={rr.flags.length}"
      -- Order matters here. These pieces share the base view, and the first one
      -- to run pays for materialising it, so the roots timings must come BEFORE
      -- the whole-staleViaB timing or they read as warm and look cheap.
      let bv := match on with | some n => st.changeView n | none => st.headView
      let _ ← timed "rank: parseGraph (imports blob)" fun _ => do
        let g := parseGraph inp.imports
        IO.println s!"imports_bytes={inp.imports.length} graph_nodes={g.length}"
      let _ ← timed "rank: roots via BuiltRootsStream.cache (ByteArrays)" fun _ => do
        let r := BuiltRootsStream.rootsA (PathCache.lookup (BuiltRootsStream.cache bv)) files
        IO.println s!"rootsA={r.length}"
      let _ ← timed "rank: roots via fileCache (byte lists, warm)" fun _ => do
        let r := builtRootsB (fileCache bv).lookup files
        IO.println s!"roots={r.length}"
      let srcS ← timed "rank: srcWith st []" fun _ => do
        let s := srcWith rep.1 []
        IO.println s!"tree ops={s.tree.length}"
        return s
      let qs ← timed "rank: stale keys to paths (keyPath)" fun _ => do
        let r := (rr.staleBy.flatMap (·.2)).eraseDups.filterMap (keyPath srcS)
        IO.println s!"staleBy={rr.staleBy.length} keys={(rr.staleBy.flatMap (·.2)).eraseDups.length} qs={r.length}"
        return r
      let _ ← timed "rank: importChain per q" fun _ => do
        let g := parseGraph inp.imports
        let roots := BuiltRootsStream.rootsA (PathCache.lookup (BuiltRootsStream.cache bv)) files
        let direct := parseReads inp.reads
        let r := (qs.filter fun q => !roots.contains q && !direct.contains q).filterMap
          fun q => (importChain g roots q).map (q, ·)
        IO.println s!"chains={r.length}"
      let _ ← timed "rank: staleViaB alone (warm view)" fun _ => do
        let r := staleViaB inp files rep.1 rr
        IO.println s!"stale_via={r.length}"
      let _ ← timed "rank: withBuildReads alone" fun _ => do
        let r := withBuildReads true gr (fun _ _ _ _ => ([], [], exitOk)) rep.1 [] cc rr
        IO.println s!"buildreads actions={r.1.length} json={r.2.1.length}"
    if mode.contains "deep" then
      let v := rep.1.changeView rep.2.1.id
      let cc := rep.2.1
      let ss := Mochi.Forge.Thin.storeOfT rep.1
      let pp := inPastQ rep.1 cc.id (pastQ rep.1 (ordOK rep.1) cc.id)
      let sp := ResolveOwn.groupedSpans rep.1 ss cc pp
      let ds ← timed "deep: declarations" fun _ => do
        let r := declsV v
        IO.println s!"decls={r.length}"
        return r
      -- Is the declaration universe memoised per view, or reparsed on each ask?
      -- A second ask on the same view answers it.
      let _ ← timed "deep: declarations again (same view)" fun _ => do
        let r := declsV v
        IO.println s!"decls={r.length}"
      let _ ← timed "deep: touches (full-view scan)" fun _ =>
        IO.println s!"touches={DeclSkip.touches v cc}"
      let _ ← timed "deep: files with a touched id" fun _ => do
        let ids := Std.HashSet.ofList (touched cc)
        let hit := (livePairs v).filter fun (f, p) => Search.isLeanPath p &&
          ((v.fileLinesA f).getD []).any (fun x => ids.contains x.1)
        IO.println s!"lean_files={((livePairs v).filter fun (_, p) => Search.isLeanPath p).length} touched_files={hit.length} touched_ids={(touched cc).length}"
      let da := ds.toArray
      let t := Std.HashSet.ofList (touched cc)
      let written ← timed "deep: written" fun _ => do
        let r := (List.range ds.length).filter fun i => ((da[i]?).map fun d => d.ids.any t.contains).getD false
        IO.println s!"written={r.length}"
        return r
      let used ← timed "deep: uses" fun _ => do
        let byLast := Mochi.Search.groupByLast da
        let w := Std.HashSet.ofList written
        let r := (dedupH (written.flatMap (Mochi.Search.Index.usesIn da byLast))).filter fun j => !w.contains j
        IO.println s!"used={r.length} paths={((r.filterMap fun j => da[j]?.map (·.path)).eraseDups).length}"
        return r
      if mode.contains "spans" then
        let paths := ((written ++ used).filterMap fun j => da[j]?.map (·.path)).eraseDups
        let _ ← timed "spans: force preparation" fun _ => do
          for path in paths do
            if let some (_,th) := sp.find? (·.1 == path) then
              let start ← IO.monoNanosNow
              let pr := th.get
              let size := pr.1.map List.length
              let fallback := pr.2.length
              IO.println s!"SPAN {pathStr path} serial={size} fallback={fallback} ns={(← IO.monoNanosNow)-start}"
          IO.println s!"paths={paths.length}"
      let _ ← timed "deep: written spans" fun _ => do
        let r := written.flatMap fun i => ((da[i]?).map fun d => spanWith sp d.path d.ids).getD []
        IO.println s!"atoms={r.length}"
      -- `table`'s values are Thunk-backed readers, so building it should be cheap
      -- and the cost should sit in the lookups. Separate the two before assuming.
      let cache ← timed "deep: build line table" fun _ => do
        let t := DeclLinesCached.table v.fileLines (livePairs v)
        IO.println s!"table entries={t.size}"
        return t
      let uids ← timed "deep: used statement ids" fun _ => do
        let r := used.filterMap fun j => da[j]?.map fun e =>
          (e.path, if isThmKind e.kind then DeclLinesCached.stmt (DeclLinesCached.lineMap cache e.path) e else e.ids)
        IO.println s!"ids={r.foldl (fun n e => n+e.2.length) 0}"
        return r
      let _ ← timed "deep: used spans" fun _ => do
        let r := uids.flatMap fun (p, ids) => spanWith sp p ids
        IO.println s!"atoms={r.length}"
    let extra := fun st _ c r => ReplanDelta.landExtra inp files true gr fs st c r
    let aligned ← timed "current: report hunks" fun _ => do
      let r := ReplanAlign.report stored.2 rep.1 (srcWith rep.1 (Mochi.Forge.Thin.storeOfT rep.1)) rep.2.1 rep.2.2
      IO.println s!"hunks={r.1.1.length}/{r.1.2.length} chars={r.1.1.foldl (fun n e => n+e.2.length) 0 + r.1.2.foldl (fun n e => n+e.2.2.length) 0} memo={r.2.length}"
      return r
    let acts ← timed "current: reply remainder" fun _ => do
      -- Each sub-step binds AND forces inside its own timer. A `let` in a compiled
      -- do-block is strict, so a binding placed above the timer does its work above
      -- the timer: the first split left both bindings outside and reported 8 ms for
      -- a block that took 22 s.
      let a1 ← timed "  reply/1 noOut" fun _ => do
        let a1 := noOut true stored.1
        IO.println s!"noOut actions={a1.length} bytes={((Codec.list C.action).enc a1).length}"
        return a1
      let a2 ← timed "  reply/2 replyWith" fun _ => do
        let a2 := ReplanReplyFast.replyWith aligned.1 inp true ws dir st.nextChange extra pr.2 false (.ok rep)
        IO.println s!"reply actions={a2.length} bytes={((Codec.list C.action).enc a2).length}"
        return a2
      return a1 ++ a2
    let _ ← timed "current: retry guard" fun _ => do
      let r ← IO.ofExcept (st.extend (readLog (appendedTo objFile acts)) (readLog (appendedTo logFile acts)))
      IO.println s!"recognised={priorLandingWB r (preHint st r st.nextChange) ws it (.change (c.deps.headD 0)) files}"
    let _ ← timed "current: batch and guard" fun _ => do
      let r := RepairGate.guardB req S (ReplanMemo.actsPlan acts)
      let b := (encodePlan r).toByteArray
      IO.FS.writeBinFile (out++".guard.plan") b
      IO.println s!"plan={b.size}"
    return
  if mode == "whole-land-parts" then
    let inp := i.meta
    let on := c.deps.head?
    let ws := c.info.agent
    let dir := wsDir ws
    let _ ← timed "retry/precheck" fun _ => do
      let r := retryLandKPB true none ws (some ws) it reads true inp files
        ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st
      IO.println s!"retry={r.isSome}"
      return r
    let gr ← timed "buildReadsB" fun _ => do
      let r := buildReadsB inp files st on reads
      IO.println s!"graph reads={r.length}"
      return r
    let fs ← timed "fieldStatusB" fun _ => do
      let r := fieldStatusB st on files
      IO.println s!"fields={r.1.length}/{r.2.1.length}/{r.2.2.length}"
      return r
    let _ ← timed "undecided" fun _ => IO.println s!"undecided={(undecided st on []).length}"
    let pr ← timed "p4OnB" fun _ => do
      let r := p4OnB st files on
      IO.println s!"files={r.1.length} dropped={r.2.length}"
      return r
    let sa ← timed "landStoreOnKG (with TabI)" fun _ => do
      let r := landStoreOnKG tab ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st pr.1 dir ws it
        (reads ++ gr) on st.nextChange
      IO.println s!"store actions={r.length} bytes={((Codec.list C.action).enc r).length}"
      return r
    let st2 ← timed "afterOn" fun _ => do
      let some (.ok r) := afterOn st sa | throw (IO.userError "afterOn")
      IO.println s!"post main={r.main.size}"
      return r
    let report ← timed "reportDataOnH" fun _ => do
      let r ← IO.ofExcept (reportDataOnH st2 (HotIx.build st2) st.nextChange)
      IO.println s!"flags={r.2.2.flags.length}"
      return r
    let extra := withBuildReads true gr (withFieldsB inp files true fs.1 fs.2.1 fs.2.2
      fun _ _ _ _ => ([], [], exitOk))
    let _ ← timed "extra callback + encode" fun _ => do
      let r := extra report.1 [] report.2.1 report.2.2
      let b := encodePlan (ReplanMemo.actsPlan (r.1 ++ [outJ (.obj r.2.1), .exit r.2.2]))
      IO.println s!"extra bytes={b.length}"
    let acts ← timed "whole reply (with extra) + encode" fun _ => do
      let r := noOut true sa ++ landReplyOfO inp true ws dir st.nextChange extra pr.2 false (.ok report)
      IO.println s!"reply actions={r.length} bytes={((Codec.list C.action).enc r).length}"
      return r
    let _ ← timed "post-landing extend and retry guard" fun _ => do
      let r ← IO.ofExcept (st.extend (readLog (appendedTo objFile acts)) (readLog (appendedTo logFile acts)))
      IO.println s!"recognised={priorLandingWB r (preHint st r st.nextChange) ws it (.change (c.deps.headD 0)) files}"
    let p ← timed "Crash.batchOf + encode" fun _ => do
      let p := ReplanMemo.actsPlan acts
      let b := (encodePlan p).toByteArray
      IO.FS.writeBinFile (out++".raw.plan") b
      IO.println s!"plan bytes={b.size}"
      return p
    let _ ← timed "repair guard + encode" fun _ => do
      let b := (encodePlan (RepairGate.guardB req S p)).toByteArray
      IO.FS.writeBinFile (out++".guard.plan") b
      IO.println s!"guard bytes={b.size}"
    return
  if mode.contains "memo" then
    let _ ← timed "whole guarded memo planner + packet encode" fun _ => do
      let res := ReplanMemo.guarded [] true rows none tab 1729 req S
      let bytes := (ReplanAlign.packetCodec.enc res).toByteArray
      IO.FS.writeBinFile (out++".packet.bin") bytes
      IO.println s!"packet bytes={bytes.size} batch={res.1.batch.isSome} memo={res.2.length}"
      return bytes
    return
  let p ← timed "whole raw planner + plan encode" fun _ => do
    let p := mkOfResolveCT true rows none tab 1729 req S
    let bytes := (encodePlan p).toByteArray
    IO.FS.writeBinFile (out++".raw.plan") bytes
    IO.println s!"plan bytes={bytes.size} batch={p.batch.isSome}"
    return p
  let _ ← timed "repair guard + plan encode" fun _ => do
    let p := RepairGate.guardB req S p
    let bytes := (encodePlan p).toByteArray
    IO.FS.writeBinFile (out++".guard.plan") bytes
    IO.println s!"plan bytes={bytes.size} batch={p.batch.isSome}"
    return bytes
  return

def forceFiles (w : WorkspaceB) : IO Unit :=
  IO.println s!"files={w.length} bytes={w.foldl (fun n f => n+f.2.size) 0}"

def forceActs (acts : List Action) : IO Unit := do
  let bytes := acts.foldl (fun n a => n + match a with
    | .append _ b | .appendAfter _ b | .write _ b | .out b => b.length
    | .err s | .mkdir s | .rmtree s => s.length
    | .exit n => n) 0
  IO.println s!"actions={acts.length} forced-bytes={bytes}"

def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "."
  let target := (args.getD 1 "805").toNat!
  let mode := args.getD 2 "inspect"
  let o ← IO.FS.readBinFile (dir++"/.mochi/objects")
  let l ← IO.FS.readBinFile (dir++"/.mochi/log")
  if mode == "flags" then
    let _ ← timed "flags table (setup only)" fun _ => do
      let (s, rows) ← IO.ofExcept (loadRowsB o l)
      let lh := l.foldl (fun r a => mixHash r (hash a)) 7
      let body := String.join (rows.map fun (n, fs) => s!"{n} {String.join (fs.map fun f => match f with | .clean => "k" | .conflicted => "c" | .stale => "s")}\n")
      -- `landcost DIR TARGET flags [OUT]`: OUT is argument 3, not 4. It was read at
      -- index 4, so a path given as `landcost DIR TARGET flags /path` was ignored and
      -- the table went to /tmp silently.
      IO.FS.writeFile (args.getD 3 "/tmp/c27-land-whole.flags") (s!"mochi-flags 1 {l.size} {lh} {s.main.size}\n"++body)
      IO.println s!"main={s.main.size} rows={rows.length}"
    return
  let st ← timed "load (setup)" fun _ => do
    let s ← IO.ofExcept ((loadRowsTreeB o l).map Prod.fst)
    IO.println s!"main={s.main.size} next={s.nextChange} frontier={s.frontier}"
    return s
  if mode.startsWith "request-" then
    let body ← IO.FS.readBinFile (args.getD 3 "/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-land-size/current.request.bin")
    let some (.agent _ input) := decodeReqB body | throw (IO.userError "request decode")
    let raw ← IO.FS.readBinFile (args.getD 6 "/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-land-size/current.original.cobj")
    let some c := cobjC.decode raw.toList | throw (IO.userError "change decode")
    let c := if mode.contains "small" then { c with deps := [st.main.back!], reads := [] } else c
    IO.println s!"REQUEST files={input.files.length} original-edits={c.edits.length} reads={c.reads.length}"
    whole args ("whole-land-current-parts-" ++ (mode.drop 8).toString) o l st c input.files input.imports.toList
    return
  let source ← if st.changes.contains target then pure st else do
    let sl ← IO.FS.readBinFile ((args.getD 3 dir)++"/.mochi/log")
    IO.ofExcept ((loadRowsTreeB o sl).map Prod.fst)
  let some obj := source.changes[target]? | throw (IO.userError "missing target")
  let c := obj
  IO.println s!"target={target} deps={c.deps} agent={c.info.agent} edits={c.edits.length} reads={c.reads.length}"
  IO.println s!"change-object-bytes={(cobjC.enc obj).length}"
  if mode == "inspect" then return
  let files ← timed "viewFilesB target (setup)" fun _ => do
    let some w := viewFilesB (source.changeView target) | throw (IO.userError "target view is conflicted")
    forceFiles w
    return w
  let (c, files) ← if mode.contains "small" then do
    let b ← IO.FS.readBinFile (args.getD 6 "/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-land-size/small.request.bin")
    let some (.agent _ input) := decodeReqB b | throw (IO.userError "small request decode")
    pure ({ c with deps := [st.main.back!], reads := [] }, input.files)
    else pure (c, files)
  let on := c.deps.head?
  let imports ← timed "header graph (setup)" fun _ => do
    let g := HeaderGraph.render (HeaderGraph.headerGraphB files)
    IO.println s!"graph bytes={g.length}"
    return g
  let inp : Input := { base := (Base.render (.change (on.getD 0))).toUTF8.toList, imports := imports }
  if mode.startsWith "whole" || mode.startsWith "capture" then
    if mode.endsWith "mt" then
      let task ← timed "publish inputs to dedicated task (setup)" fun _ =>
        IO.asTask (prio := .dedicated) (whole args mode o l st c files imports)
      IO.ofExcept (← IO.wait task)
    else whole args mode o l st c files imports
    return
  let tops := ((st.changeView (on.getD 0)).get treePath).treeOps.toList
  let some tree := TreeK.flatten ⟨tops⟩ | throw (IO.userError "base tree does not flatten")
  let tm := firstMap tree
  let reads := c.reads.filterMap fun k => match k with
    | ["f", n] => n.toNat?.bind fun f => pathOfM tm (tree.length+1) (.inode f)
    | _ => none
  unless readKeysIndexed tops reads == c.reads do
    throw (IO.userError "stored read keys do not reconstruct exactly")
  IO.println s!"restored stored reads={reads.length}; partial phases omit graph reads and extra callback"
  let _ ← timed "priorLandingWB" fun _ => do
    let r := priorLandingWB st (preSt st) "profile-kraken" "reconstructed kraken-land7" (.change (on.getD 0)) files
    IO.println s!"prior={r}"
    return r
  let _ ← timed "buildReadsB" fun _ => do
    let r := buildReadsB inp files st on []
    IO.println s!"build reads={r.length}"
    return r
  let _ ← timed "fieldStatusB" fun _ => do
    let r := fieldStatusB st on files
    IO.println s!"field conflicts={r.1.length} unparsed={r.2.1.length} merged={r.2.2.length}"
    return r
  let _ ← timed "undecided" fun _ => do
    let r := undecided st on []
    IO.println s!"undecided={r.length}"
    return r
  let pr ← timed "p4OnB" fun _ => do
    let pr := p4OnB st files on
    forceFiles pr.1
    IO.println s!"dropped={pr.2.length}"
    return pr
  let sa ← timed "landStoreOnKB snapshot+merge" fun _ => do
    let sa := landStoreOnKB (Thunk.mk fun _ => o.toList) (Thunk.mk fun _ => l.toList) st pr.1
      "ws/prof" "profile-kraken" "reconstructed kraken-land7" reads on st.nextChange
    forceActs sa
    return sa
  let st2 ← timed "afterOn" fun _ => do
    let some r := afterOn st sa | throw (IO.userError "afterOn absent")
    let st2 ← IO.ofExcept r
    IO.println s!"main={st2.main.size} changes={st2.storeOrder.size}"
    return st2
  let ix ← timed "HotIx.build" fun _ => do
    let ix := HotIx.build st2
    IO.println s!"positions={ix.lin.size}"
    return ix
  let report ← timed "reportDataOnH" fun _ => do
    let r ← IO.ofExcept (reportDataOnH st2 ix st.nextChange)
    IO.println s!"flags={r.2.2.flags.length} stale={r.2.2.staleBy.length} conflicts={r.2.2.conflicts.length}"
    return r
  if mode == "replycompare" then
    let run (label : String) (original : Bool) := timed label fun _ => do
      let acts := if original then
        C27LandBaseline.reply inp true "profile" "ws/prof" st.nextChange
          (fun _ _ _ _ => ([],[],exitOk)) pr.2 false (.ok report)
        else landReplyOfO inp true "profile" "ws/prof" st.nextChange
          (fun _ _ _ _ => ([],[],exitOk)) pr.2 false (.ok report)
      forceActs acts
      return acts
    let before ← run "reply: original compiled reader" true
    let after ← run "reply: indexed reader" false
    let repeated ← run "reply: original compiled reader (repeat)" true
    let enc := (Codec.list Mochi.Remote.C.action).enc
    let b := enc (sa ++ before)
    let a := enc (sa ++ after)
    let r := enc (sa ++ repeated)
    let mismatches := if b == a && b == r then 0 else 1
    IO.println s!"actions-bytes={a.length} mismatches {mismatches}"
    unless mismatches == 0 do throw (IO.userError "landing replies differ")
    if let some out := args[4]? then
      IO.FS.writeBinFile (System.FilePath.mk out) a.toByteArray
      IO.FS.writeBinFile (System.FilePath.mk (out++".before")) b.toByteArray
    return
  if mode == "readers" then
    let c := report.2.1
    let S := Mochi.Forge.Thin.storeOfT st2
    let P := inPastQ st2 c.id (pastQ st2 (ordOK st2) c.id)
    let old ← timed "declReads: original compiled reader" fun _ => do
      let sp := spanTabH st2 S c P
      let rs := C27LandBaseline.reads (st2.changeView c.id) c (spanWith sp)
      IO.println s!"reads={rs.length} forced={rs.foldl (fun n x => n+x.1+x.2.utf8ByteSize) 0}"
      return rs
    let indexed ← timed "declReads: indexed reader" fun _ => do
      let sp := spanTabH st2 S c P
      let rs := declReadsIndexed (st2.changeView c.id) c (spanWith sp)
      IO.println s!"reads={rs.length} forced={rs.foldl (fun n x => n+x.1+x.2.utf8ByteSize) 0}"
      return rs
    let mismatches := if old == indexed then 0 else 1
    IO.println s!"mismatches {mismatches}"
    unless mismatches == 0 do throw (IO.userError "declaration readers differ")
    return
  if mode == "replyparts" || mode == "declparts" || mode == "spanparts" then
    let c := report.2.1
    let r := report.2.2
    let S ← timed "reply: thin store" fun _ => do
      let S := Mochi.Forge.Thin.storeOfT st2
      IO.println s!"changes={S.length}"
      return S
    let src := srcWith st2 S
    let P ← timed "reply: past" fun _ => do
      let P := inPastQ st2 c.id (pastQ st2 (ordOK st2) c.id)
      IO.println s!"past={(S.filter fun d => P d.id).length}"
      return P
    let sp ← timed "reply: spanTabH" fun _ => do
      let sp := spanTabH st2 S c P
      IO.println s!"spans={sp.length}"
      return sp
    let ds ← timed "reply: declarations" fun _ => do
      let ds := declsV (st2.changeView c.id)
      IO.println s!"decls={ds.length}"
      return ds
    if mode == "declparts" || mode == "spanparts" then
      let da := ds.toArray
      let t := Std.HashSet.ofList (touched c)
      let written ← timed "decl: written" fun _ => do
        let w := (List.range ds.length).filter fun i =>
          ((da[i]?).map fun d => d.ids.any t.contains).getD false
        IO.println s!"written={w.length}"
        return w
      let used ← timed "decl: uses" fun _ => do
        let byLast := Mochi.Search.groupByLast da
        let w := Std.HashSet.ofList written
        let u := (Mochi.Impl.Agent.dedupH (written.flatMap (Mochi.Search.Index.usesIn da byLast))).filter fun j => !w.contains j
        IO.println s!"used={u.length}"
        return u
      let _ ← timed "decl: written spans" fun _ => do
        let r := (written.filterMap fun i => da[i]?.map fun d => (spanWith sp d.path d.ids).map (·, nameStr d.name)).flatten
        IO.println s!"read atoms={r.length}"
      let uids ← timed "decl: used statement ids" fun _ => do
        let r := used.filterMap fun j => da[j]?.map fun e =>
          (e.path, if isThmKind e.kind then stmtIds (linesOfV (st2.changeView c.id) e.path) e else e.ids)
        IO.println s!"used ids={r.foldl (fun n x => n+x.2.length) 0}"
        return r
      if mode == "spanparts" then
        let v := st2.changeView c.id
        let fs := livePairs v
        let past := (S.filter fun d => d.id == c.id || P d.id).map fun d => groupEdits d.edits
        for p in (uids.map (·.1)).eraseDups do
          let some (f,_) := fs.find? (·.2 == p) | continue
          let ops ← timed "span: select ops" fun _ => do
            let ops := past.flatMap fun g => lopsIn g (fileKey f)
            IO.println s!"selected ops={ops.length}"
            return ops
          IO.println s!"FILE {pathStr p} ops={ops.length}"
          let sr ← timed "span: placeRun" fun _ => do
            let sr := LinesS.placeRun ops []
            IO.println s!"serial={sr.map List.length}"
            return sr
          if let some state := sr then
            let _ ← timed "span: fwdOK" fun _ => do
              IO.println s!"forward={fwdOK ops (state.map (·.1))}"
          if let some (_,th) := sp.find? (·.1 == p) then
            let pr ← timed "span: actual thunk" fun _ => do
              let pr := th.get
              IO.println s!"prepared={pr.1.map List.length}, fallback={pr.2.length}"
              return pr
            let _ ← timed "span: use" fun _ => do
              let r := (uids.filter (·.1 == p)).flatMap fun (_,ids) => spanUse pr ids
              IO.println s!"atoms={r.length}"
        return
      let _ ← timed "decl: used spans" fun _ => do
        let r := uids.flatMap fun (p, ids) => spanWith sp p ids
        IO.println s!"read atoms={r.length}"
      return
    let rs ← timed "reply: declReadsV" fun _ => do
      let rs := declReadsV (st2.changeView c.id) c (spanWith sp)
      IO.println s!"reads={rs.length}"
      return rs
    let _ ← timed "reply: witnesses" fun _ => do
      IO.println s!"witnesses={(declWitnessesH S (inMainBut st2 c.id) c P rs).length}"
    let _ ← timed "reply: droppedOwn" fun _ => do
      IO.println s!"dropped={(droppedOwn src c).length}"
    let _ ← timed "reply: hunks" fun _ => do
      let (a,b) := reportHunks st2 src c r
      IO.println s!"hunks={a.length}+{b.length} bytes={a.foldl (fun n x => n+x.2.utf8ByteSize) 0 + b.foldl (fun n x => n+x.2.2.utf8ByteSize) 0}"
    let _ ← timed "reply: reportJ+events" fun _ => do
      IO.println s!"fields={(reportJ src S c r).length}"
      forceActs (landEvents 0 "profile" src S c r)
    return
  let reply ← timed "landReplyOfO" fun _ => do
    let acts := landReplyOfO inp true "profile" "ws/prof" st.nextChange
      (fun _ _ _ _ => ([],[],exitOk)) pr.2 false (.ok report)
    forceActs acts
    return acts
  if let some out := args[4]? then
    IO.FS.writeBinFile (System.FilePath.mk out) ((Codec.list Mochi.Remote.C.action).enc (sa ++ reply)).toByteArray
  let _ ← timed "post-landing retry guard" fun _ => do
    let r := priorLandingWB st2 (preHint st st2 st.nextChange)
      "profile-kraken" "reconstructed kraken-land7" (.change (on.getD 0)) files
    IO.println s!"recognised={r}"
    return r
  IO.println "profile completed"
