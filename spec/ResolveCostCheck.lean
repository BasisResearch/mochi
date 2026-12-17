import Mochi.Remote.ResolveC
import Mochi.Remote.WireB

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
/-! A test oracle retaining the old list workspace and afterOn replays.
Metadata enumeration/reporting uses proved memoized variants, with unconditional equality. -/
namespace ResolveReference
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge Mochi.Forge.Json

def withLand (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Extra) (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnK o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (ResolveReach.report st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem withLand_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Extra) (pr : List (List String × Bytes) × List (List String × String)) :
    withLand inp json ws o l st dir ag it rd on cid extra pr =
      landWithOnHK inp json ws o l st dir ag it rd on cid extra pr := by
  unfold withLand landWithOnHK
  simp only [ResolveReach.report_eq]
  rfl

def checked (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Extra) : List Action :=
  let pr := p4FilesOn st inp.files on
  let acts := withLand inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem checked_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId)
    (cid : ChangeId) (extra : Extra) :
    checked inp json ws o l st dir ag it rd b on cid extra =
      landCheckedOnHK inp json ws o l st dir ag it rd b on cid extra := by
  let check : List Action → List Action := fun acts =>
    let x := appendedTo objFile acts
    let y := appendedTo logFile acts
    if x.isEmpty && y.isEmpty then acts else
    match st.extend (readLog x) (readLog y) with
    | .ok st2 =>
      let mode := modeStep st acts inp ag it
      if mode.isEmpty then
        (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
         else failA json "internal error: a retry would not recognise this landing; nothing was changed")
      else
        match st.extend (readLog (appendedTo objFile (acts ++ mode)))
            (readLog (appendedTo logFile (acts ++ mode))) with
        | .ok st3 =>
          if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
          else failA json "internal error: a retry would not recognise this landing; nothing was changed"
        | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
    | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  change check (withLand inp json ws o l st dir ag it rd on cid extra (p4FilesOn st inp.files on)) =
    check (landWithOnHK inp json ws o l st dir ag it rd on cid extra (p4FilesOn st inp.files on))
  exact congrArg check (withLand_eq inp json ws o l st dir ag it rd on cid extra _)

theorem checked_fun_eq : @checked = @landCheckedOnHK := by
  funext inp json ws o l st dir ag it rd b on cid extra
  exact checked_eq inp json ws o l st dir ag it rd b on cid extra

theorem items_fun_eq : @ResolveItems.items = @itemsC := by
  funext rows st
  exact ResolveItems.items_eq rows st

theorem extra_fun_eq : @ResolveItems.extra = @resolveExtraT := by
  funext rows m now ws ids
  exact (ResolveItems.extra_eq rows m now ws ids).trans
    (ResolveReach.resolveExtra_eq rows m now ws ids)

private def runWith
    (call : Input → Bool → String → Thunk Bytes → Thunk Bytes → FState →
      String → String → String → List (List String) → Base → Option ChangeId →
      ChangeId → Extra → List Action)
    (items : List (ChangeId × List Flag) → FState → Except String (List Item))
    (extra : List (ChangeId × List Flag) → Nat → Nat → String → List String → Extra)
(hot : Bool) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (o l : Thunk Bytes) (st : FState) : List Action :=
  if !hot then runAOnGRR hot rows (.resolve ids ws it rd json) inp o l st else
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some b =>
    let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
    match priorLanding st (wsId ws) rit b inp.files with
    | some c => retryActs inp json (wsId ws) dir o.get l.get b c (resolveExtra inp.now (wsId ws) ids)
    | none =>
    match items rows st with
    | .error e => failA json e
    | .ok its =>
    match ids.find? fun id => !its.any (·.id == id) with
    | some id => failA json s!"unknown conflict {id} (see mochi conflicts)"
    | none =>
    if !(baseOn st b).2 then
      failA json "main has moved since this workspace was checked out from the head; make a new workspace"
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReads inp st (baseOn st b).1 rd
      let fs := fieldStatus st (baseOn st b).1 inp.files
      let us := undecided st (baseOn st b).1 ids
      if !us.isEmpty then failA json (undecidedMsg us) else
      call inp json (wsId ws) o l st dir (wsId ws) rit (rd ++ gr) b (baseOn st b).1 st.nextChange
        (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2
          (extra rows (mainOf st).length inp.now (wsId ws) ids)))

def run (hot : Bool) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (o l : Thunk Bytes) (st : FState) : List Action :=
  if !hot then runAOnGRR hot rows (.resolve ids ws it rd json) inp o l st else
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some b =>
    let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
    match priorLanding st (wsId ws) rit b inp.files with
    | some c => retryActs inp json (wsId ws) dir o.get l.get b c (resolveExtra inp.now (wsId ws) ids)
    | none =>
    match ResolveItems.items rows st with
    | .error e => failA json e
    | .ok its =>
    match ids.find? fun id => !its.any (·.id == id) with
    | some id => failA json s!"unknown conflict {id} (see mochi conflicts)"
    | none =>
    if !(baseOn st b).2 then
      failA json "main has moved since this workspace was checked out from the head; make a new workspace"
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReads inp st (baseOn st b).1 rd
      let fs := fieldStatus st (baseOn st b).1 inp.files
      let us := undecided st (baseOn st b).1 ids
      if !us.isEmpty then failA json (undecidedMsg us) else
      checked inp json (wsId ws) o l st dir (wsId ws) rit (rd ++ gr) b (baseOn st b).1 st.nextChange
        (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2
          (ResolveItems.extra rows (mainOf st).length inp.now (wsId ws) ids)))

set_option maxHeartbeats 2000000 in
private theorem runWith_core (hot : Bool) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (o l : Thunk Bytes) (st : FState) :
    runWith landCheckedOnHK itemsC resolveExtraT hot rows ids ws it rd json inp o l st =
      runAOnGRR hot rows (.resolve ids ws it rd json) inp o l st := by
  cases hot with
  | false => rfl
  | true =>
    dsimp only [runWith, runAOnGRR, runAOnGRK, ACmd.json]
    repeat' (split <;> simp_all only [])
    all_goals rfl

theorem run_eq (hot : Bool) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (o l : Thunk Bytes) (st : FState) :
    run hot rows ids ws it rd json inp o l st =
      runAOnGRR hot rows (.resolve ids ws it rd json) inp o l st := by
  calc
    run hot rows ids ws it rd json inp o l st =
      runWith checked ResolveItems.items ResolveItems.extra hot rows ids ws it rd json inp o l st := rfl
    _ = runWith landCheckedOnHK itemsC resolveExtraT hot rows ids ws it rd json inp o l st := by
      rw [checked_fun_eq, items_fun_eq, extra_fun_eq]
    _ = _ := runWith_core hot rows ids ws it rd json inp o l st

def agent (prov : Bool) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input) (S : SnapB) : List Action :=
  match S.st with
  | .error e => failA json e
  | .ok st => run (prov && hotGate st) rows ids ws it rd json inp
      ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

theorem agent_eq (prov : Bool) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input) (S : SnapB) :
    agent prov rows ids ws it rd json inp S = agentOnBRR prov rows (.resolve ids ws it rd json) inp S := by
  unfold agent agentOnBRR
  cases S.st with
  | error e => rfl
  | ok st => exact run_eq _ _ _ _ _ _ _ _ _ _ _

def base (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input) (S : SnapB) : Plan :=
  let (b, msgs) := Crash.batchOf (agent prov rows ids ws it rd json {inp with now} S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

theorem base_eq (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input) (S : SnapB) :
    base prov rows now ids ws it rd json inp S =
      planOnBRR prov rows now (.agent (.resolve ids ws it rd json) inp) S := by
  unfold base planOnBRR
  rw [agent_eq]

def plan (prov : Bool) (rows : List (ChangeId × List Flag)) (kept : Option PreK) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (i : InputB) (S : SnapB) : Plan :=
  fixPlanKP prov (some rows) kept (.resolve ids ws it rd json) {i.toInput with now} S
    (fun _ => base prov rows now ids ws it rd json i.toInput S)

theorem plan_eq (prov : Bool) (rows : List (ChangeId × List Flag)) (kept : Option PreK) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (i : InputB) (S : SnapB) :
    plan prov rows kept now ids ws it rd json i S =
      planOnXKP prov (some rows) kept (planOnBRR prov rows) now (.agent (.resolve ids ws it rd json) i.toInput) S := by
  unfold plan planOnXKP
  simp only [base_eq]

#print axioms plan_eq
end ResolveReference

namespace ResolveCheck

structure Frozen where
  batch : Option (List Bytes × List Bytes)
  server : ByteArray
  reply : ByteArray
  exitCode : Nat

def freeze (p : Plan) : Frozen :=
  ⟨p.batch.map (fun b => (b.objs, b.recs)),
    respForB version (.acts p.server), respForB version p.reply,
    match p.reply with
    | .acts a => ((a.filterMap fun a => match a with | .exit n => some n | _ => none).getLast?).getD 1
    | _ => 1⟩

def same (a b : Frozen) : Bool :=
  a.batch == b.batch && eqB a.server b.server && eqB a.reply b.reply

def fixture : List CObj :=
  [⟨1, [], [], ⟨"seed", "two files"⟩,
    [.tree 1 (.mk .root "a.txt" .file), .tree 2 (.mk .root "b.txt" .file),
     .line "f" ["1"] 3 (.ins .start .stop), .line "f" ["2"] 4 (.ins .start .stop)],
    [(3, "a".toUTF8), (4, "b".toUTF8)]⟩,
   ⟨2, [1], [fileKey 2], ⟨"left", "edit a"⟩,
    [.line "f" ["1"] 5 (.ins (.atom 3) .stop)], [(5, "left".toUTF8)]⟩,
   ⟨3, [1], [fileKey 1], ⟨"right", "edit b"⟩,
    [.line "f" ["2"] 6 (.ins (.atom 4) .stop)], [(6, "right".toUTF8)]⟩]

def disk (cs : List CObj) : ByteArray × ByteArray :=
  ((frames (cs.map cobjC.enc)).toByteArray,
    (writeRecords Codec.bytes (cs.flatMap fun c => [.submit (objHash (cobjC.enc c)), .land c.id])).toByteArray)

def candidate (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) : Plan :=
  planResolveXKCT prov rows kept now ids ws it rd j i
    ⟨Thunk.pure S.o, ByteArray.empty, S.l, S.st⟩

def check (label : String) (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (ids : List String) (ws : String) (json : Bool)
    (i : InputB) (S : SnapB) : IO (Nat × Plan) := do
  let rd := match S.st with
    | .error _ => []
    | .ok st => match ACmd.withFlagReads st i.meta (.resolve ids ws "resolvecheck" [] json) with
      | .resolve _ _ _ rd _ => rd
      | _ => []
  let got := candidate prov rows kept 270901 ids ws "resolvecheck" rd json i S
  let actual ← IO.mkRef (freeze got)
  let expected ← IO.mkRef (freeze (planOnXKP prov (some rows) kept (planOnBRR prov rows)
    270901 (.agent (.resolve ids ws "resolvecheck" rd json) i.toInput) S))
  let reference ← IO.mkRef (freeze (ResolveReference.plan prov rows kept 270901 ids ws "resolvecheck" rd json i S))
  unless same (← reference.get) (← expected.get) do throw (IO.userError s!"{label}: certified reference differs")
  let ok := same (← actual.get) (← expected.get)
  IO.println s!"{label}: {if ok then "ok" else "MISMATCH"}; batch {got.batch.isSome}"
  return (if ok then 0 else 1, got)

def conflictChecks : IO Nat := do
  let cs : List CObj :=
    [⟨1, [], [], ⟨"seed", "conflict"⟩,
      [.tree 1 (.mk .root "tiny.txt" .file), .line "f" ["1"] 2 (.ins .start .stop)],
      [(2, "base".toUTF8)]⟩,
     ⟨2, [1], [fileKey 1], ⟨"left", "branch"⟩,
      [.line "f" ["1"] 3 (.ins (.atom 2) .stop)], [(3, "left".toUTF8)]⟩,
     ⟨3, [1], [fileKey 1], ⟨"right", "branch"⟩,
      [.line "f" ["1"] 4 (.ins (.atom 2) .stop)], [(4, "right".toUTF8)]⟩]
  let (ob, lb) := disk cs
  let .ok st := FState.loadB ob lb | throw (IO.userError "conflict fixture load failed")
  let some files := viewFilesB (st.changeView 2) | throw (IO.userError "missing conflict side")
  let rows := [(3, [Flag.stale, Flag.conflicted])]
  let .ok its := itemsC rows st | throw (IO.userError "conflict items failed")
  unless its.any (fun i => i.id == "F1" && i.isOpen) do
    throw (IO.userError "file conflict was not open")
  let mut bad := 0
  for json in [false, true] do
    for base in [Base.head st.frontier, Base.change 2] do
      let input : InputB := { files, base := base.render.toUTF8 }
      for ids in [["F1"], ["F1", "L3"], ["L3"]] do
        let (n, p) ← check s!"file-conflict/{ids}/json={json}/head={base == Base.head st.frontier}"
          true rows none ids "conflictcheck" json input ⟨ob, lb, .ok st⟩
        if ids == ["F1", "L3"] && base == Base.head st.frontier && p.batch.isNone then
          throw (IO.userError "decided head conflict made no batch")
        bad := bad + n
  return bad

def small : IO UInt32 := do
  let (ob, lb) := disk fixture
  let .ok st := FState.loadB ob lb | throw (IO.userError "fixture load failed")
  let S : SnapB := ⟨ob, lb, .ok st⟩
  let rows := [(1, []), (2, []), (3, [Flag.stale])]
  let some files := viewFilesB st.headView | throw (IO.userError "fixture head conflicted")
  let i : InputB := { files := files, base := (Base.head st.frontier).render.toUTF8 }
  let mut bad := 0
  let mut count := 0
  for json in [false, true] do
    for prov in [false, true] do
      let (n, p) ← check s!"fresh/json={json}/hot={prov}" prov rows none ["L3"] "check" json i S
      bad := bad + n
      count := count + 1
      let some b := p.batch | throw (IO.userError "fresh resolve produced no batch")
      unless (freeze p).exitCode == 0 do throw (IO.userError "fresh resolve did not close L3 cleanly")
      if prov && json then
        let rd := match ACmd.withFlagReads st i.meta (.resolve ["L3"] "check" "resolvecheck" [] true) with
          | .resolve _ _ _ rd _ => rd
          | _ => []
        let lazyObjects : Thunk Bytes := ⟨fun _ =>
          dbg_trace "ERROR optimized fresh resolve forced object bytes"
          ob.toList⟩
        let oldObjects : Thunk Bytes := ⟨fun _ =>
          dbg_trace "expected legacy fresh resolve forced object bytes"
          ob.toList⟩
        let logs : Thunk Bytes := ⟨fun _ => lb.toList⟩
        let a := ResolveSelect.run rows ["L3"] "check" "resolvecheck" rd true
          i.meta i.files lazyObjects logs st
        let b := runAOnGRR true rows (.resolve ["L3"] "check" "resolvecheck" rd true)
          i.toInput oldObjects logs st
        let x ← IO.mkRef (respForB version (.acts a))
        let y ← IO.mkRef (respForB version (.acts b))
        unless eqB (← x.get) (← y.get) do throw (IO.userError "traced fresh resolve differs")
        count := count + 1
      let ob2 := ob ++ (frames b.objs).toByteArray
      let lb2 := lb ++ (frames b.recs).toByteArray
      let .ok st2 := FState.loadB ob2 lb2 | throw (IO.userError "resolved state load failed")
      let rows2 := extendRows st2 st.main.size rows
      for kept in [none, PreK.ofSnap S b] do
        let (n, retry) ← check s!"retry/json={json}/hot={prov}/kept={kept.isSome}"
          prov rows2 kept ["L3"] "check" json i ⟨ob2, lb2, .ok st2⟩
        unless retry.batch.isNone do throw (IO.userError "retry made a second batch")
        if prov && json && kept.isSome then
          let lazyObjects : Thunk Bytes := ⟨fun _ =>
            dbg_trace "ERROR optimized latest retry forced object bytes"
            ob2.toList⟩
          let oldObjects : Thunk Bytes := ⟨fun _ =>
            dbg_trace "expected legacy latest retry forced object bytes"
            ob2.toList⟩
          let logs : Thunk Bytes := ⟨fun _ => lb2.toList⟩
          let got := retryResolveKPB true rows2 kept ["L3"] "check" "resolvecheck" [] true
            i.meta i.files lazyObjects logs st2
          let want := retryFixKP true (some rows2) kept (.resolve ["L3"] "check" "resolvecheck" [] true)
            i.toInput oldObjects logs st2
          let some a := got | throw (IO.userError "optimized retry was not recognized")
          let some b := want | throw (IO.userError "legacy retry was not recognized")
          let x ← IO.mkRef (respForB version (.acts a))
          let y ← IO.mkRef (respForB version (.acts b))
          unless eqB (← x.get) (← y.get) do throw (IO.userError "traced retry differs")
        bad := bad + n
        count := count + 1
    for (label, ids, ws, input) in
        [("unknown", ["L999"], "check", i),
         ("bad-base", ["L3"], "check", {i with base := "bad".toUTF8}),
         ("moved-head", ["L3"], "check", {i with base := (Base.head [1]).render.toUTF8}),
         ("invalid-directory", ["L3"], ".mochi/invalid", i)] do
      let (n, _) ← check label true rows none ids ws json input S
      bad := bad + n
      count := count + 1
  bad := bad + (← conflictChecks)
  count := count + 12
  IO.println s!"comparisons {count}; mismatches {bad}"
  return if bad == 0 then 0 else 1
def memoryKB : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith "VmRSS:" then
      return ((line.drop 6).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

def measure (f : Unit → Plan) : IO (Frozen × Nat × Nat) := do
  let before ← memoryKB
  let peak ← IO.mkRef before
  let running ← IO.mkRef true
  let sampler ← IO.asTask (do
    while ← running.get do
      peak.set (max (← peak.get) (← memoryKB))
      IO.sleep 2) .dedicated
  let start ← IO.monoMsNow
  let value ← IO.mkRef (freeze (f ()))
  let result ← value.get
  let after ← memoryKB
  let elapsed := (← IO.monoMsNow) - start
  running.set false
  let .ok () ← IO.wait sampler | throw (IO.userError "sampler failed")
  return (result, max after (← peak.get) - before, elapsed)

def appendLand (st : FState) (o : CObj) : Option FState := do
  let (h, objs) ← st.objs.putObj cobjC o
  let submitted ← ({st with objs} : FState).submit o
  let landed ← submitted.land o.id
  return {landed with log := st.log ++ [.submit h, .land o.id]}

def cove (dir mode out : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  IO.println "loading Cove oracle"
  (← IO.getStdout).flush
  let .ok initial := FState.loadB ob lb | throw (IO.userError "Cove load failed")
  let some a := (viewFilesB initial.headView).bind (fun fs => fs.find? (fun f => f.1 == [".clang-format"]))
    | throw (IO.userError "missing .clang-format")
  let some b := (viewFilesB initial.headView).bind (fun fs => fs.find? (fun f => f.1 == [".editorconfig"]))
    | throw (IO.userError "missing .editorconfig")
  let paths := liveOf initial.headView (initial.head.get []).treeOps.toList initial.headView.fileLines
  let some fa := (paths.find? fun e => e.2.1 == a.1).map (·.1)
    | throw (IO.userError "missing first inode")
  let some fb := (paths.find? fun e => e.2.1 == b.1).map (·.1)
    | throw (IO.userError "missing second inode")
  let some base := initial.main.toList.getLast? | throw (IO.userError "empty main")
  let some aa := FL.flatten initial.env (initial.head.get (fileKey fa)).asLines
    | throw (IO.userError "first file conflicted")
  let some bb := FL.flatten initial.env (initial.head.get (fileKey fb)).asLines
    | throw (IO.userError "second file conflicted")
  let left : CObj := ⟨initial.nextChange, [base], [fileKey fb], ⟨"resolvecheck-left", "fork"⟩,
    [.line "f" [toString fa] initial.nextId (.ins (aa.getLast?.map Lines.Anchor.atom |>.getD .start) .stop)],
    [(initial.nextId, "resolvecheck left".toUTF8)]⟩
  let right : CObj := ⟨initial.nextChange + 1, [base], [fileKey fa], ⟨"resolvecheck-right", "fork"⟩,
    [.line "f" [toString fb] (initial.nextId + 1) (.ins (bb.getLast?.map Lines.Anchor.atom |>.getD .start) .stop)],
    [(initial.nextId + 1, "resolvecheck right".toUTF8)]⟩
  let some st1 := appendLand initial left | throw (IO.userError "left refused")
  let some st := appendLand st1 right | throw (IO.userError "right refused")
  let (dx, dy) := disk [left, right]
  let S : SnapB := ⟨ob ++ dx, lb ++ dy, .ok st⟩
  let some files := viewFilesB st.headView | throw (IO.userError "fork conflicted")
  let rows := [(right.id, [Flag.stale])]
  let ids := [s!"L{right.id}"]
  let input : InputB := {files, base := (Base.head st.frontier).render.toUTF8}
  IO.println s!"loaded {st.storeOrder.size} changes; {files.length} files; resolving {ids}"
  let rd := match ACmd.withFlagReads st input.meta (.resolve ids "covecheck" "resolvecheck" [] true) with
    | .resolve _ _ _ rd _ => rd
    | _ => []
  unless !rd.isEmpty do throw (IO.userError "Cove resolve did not inherit the stale read")
  IO.println s!"oracle RSS {← memoryKB} kB; planning {mode}"
  (← IO.getStdout).flush
  let (result, peak, elapsed) ← measure fun _ =>
    if mode == "new" then candidate true rows none 270901 ids "covecheck" "resolvecheck" rd true input S
    else if mode == "ref" then ResolveReference.plan true rows none 270901 ids "covecheck" "resolvecheck" rd true input S
    else planOnXKP true (some rows) none (planOnBRR true rows) 270901
      (.agent (.resolve ids "covecheck" "resolvecheck" rd true) input.toInput) S
  unless result.batch.isSome do throw (IO.userError "Cove resolve produced no batch")
  unless result.exitCode == 0 do throw (IO.userError s!"Cove resolve failed to close the stale landing: exit {result.exitCode}")
  let bytes := (Codec.option (Codec.prod (Codec.list Codec.bytes) (Codec.list Codec.bytes))).enc result.batch
  IO.FS.writeBinFile s!"{out}.batch" bytes.toByteArray
  IO.FS.writeBinFile s!"{out}.server" result.server
  IO.FS.writeBinFile s!"{out}.reply" result.reply
  IO.println s!"{mode}: plan+encode {elapsed} ms; sampled RSS increase {peak} kB; batch true; reply {result.reply.size} bytes"
  return 0
end ResolveCheck

def main (args : List String) : IO UInt32 := do
  match args with
  | ["cove", dir, mode, out] => ResolveCheck.cove dir mode out
  | _ => ResolveCheck.small
