import Mochi.Foot.Reply
import Mochi.Hot.ResolvePost
import Mochi.Hot.ResolveReach
import Mochi.Hot.ResolveOwnS

/-! P5's per-key reply reads for resolve's concrete store-independent callback.
Actual FViews retain the old behavior even on arbitrary malformed states;
no new invariant premise is needed for this transitional loaded-state supplier. -/
namespace Mochi.Foot.ResolveReply
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge Mochi.Forge.Json

abbrev Extra0 := FState → Change R → Report → List Action × List (String × J) × Nat

def stateRd (st : FState) : Rd :=
  let w := writersIx st
  { Rd.ofState st with writers := fun p => w.getD p [] }

theorem stateRd_agrees (st : FState) : (stateRd st).Agrees st := ofState_agrees st

/-- Cache the past of each settling candidate before scanning the writers. -/
def settlingPreds (R2 : Rd) (f : Nat) : List ResolveReach.PastCache :=
  let ms := Std.HashSet.ofList R2.main.toList
  let es := ReplyRd.edges R2
  (ReplyRd.idsWhere R2 fun d => ms.contains d.id &&
    (removesB d f || (resolvedIds d).contains s!"F{f}")).map fun i =>
      ResolveReach.cache es (R2.storeOrder.size + 1) i

theorem settlingPreds_eq (R2 : Rd) (f : Nat) (c : Change R) :
    (settlingPreds R2 f).any (fun q => q.get c.id) = ReplyRd.settled R2 f c := by
  unfold settlingPreds ReplyRd.settled
  simp only [List.any_map, ResolveReach.cache_get_eq, ReplyRd.idsWhere_eq,
    ReplyRd.anyScan_eq, List.any_filter]
  simp only [Bool.and_assoc, Function.comp_def, ResolveReach.cache_get_eq]
  try rfl

def droppedByMemo (R2 : Rd) (f : Nat) : List ChangeId :=
  let ms := Std.HashSet.ofList R2.main.toList
  let qs := settlingPreds R2 f
  ReplyRd.scan R2 fun c =>
    if ms.contains c.id && decide (fileKey f ∈ c.writes) && !qs.any (fun q => q.get c.id)
    then some c.id else none

theorem droppedByMemo_eq (R2 : Rd) (f : Nat) :
    droppedByMemo R2 f = ReplyRd.droppedBy R2 f := by
  simp only [droppedByMemo, ReplyRd.droppedBy, settlingPreds_eq]

def droppedOnMemo (R2 : Rd) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  (ReplyRd.written R2 q).filterMap fun f =>
    if gone (ReplyRd.src R2 []) f then match droppedByMemo R2 f with
      | [] => none
      | cs => some (f, cs)
    else none

theorem droppedOnMemo_eq (R2 : Rd) (q : Nat → Bool) :
    droppedOnMemo R2 q = ReplyRd.droppedOn R2 q := by
  simp only [droppedOnMemo, ReplyRd.droppedOn, droppedByMemo_eq]
  rfl

/-- Data, rather than a returned function, keeps these sets shared at runtime. -/
structure OwnCache where
  writes : Std.HashSet Path
  removes : Std.HashSet Nat

def removedInodes (c : Change R) : List Nat :=
  (c.opsAt treePath).filterMap fun (o : Tree.Op) => match o.raw with
    | .rm f => some f
    | _ => none

theorem any_remove_eq (f : Nat) : ∀ os : List Tree.Op,
    (os.any fun o => o.raw == .rm f) =
      (os.filterMap fun o => match o.raw with | .rm g => some g | _ => none).contains f
  | [] => rfl
  | ⟨id, raw, past⟩ :: os => by
    have ih := any_remove_eq f os
    cases raw with
    | rm g =>
      simp only [List.any_cons, List.filterMap_cons, List.contains_cons, ih]
      by_cases h : f = g
      · subst h; simp
      · have h1 : (Tree.Raw.rm g == Tree.Raw.rm f) = false := by
          rw [beq_eq_false_iff_ne]; intro e; cases e; exact h rfl
        have h2 : (f == g) = false := by rw [beq_eq_false_iff_ne]; exact h
        rw [h1, h2]
    | mk p n k => simp only [List.any_cons, List.filterMap_cons, ih]; simp
    | mv g p n => simp only [List.any_cons, List.filterMap_cons, ih]; simp
    | chmod g p n k => simp only [List.any_cons, List.filterMap_cons, ih]; simp

theorem removesB_eq_removed (c : Change R) (f : Nat) :
    removesB c f = (removedInodes c).contains f := any_remove_eq f (c.opsAt treePath)

def ownCache (c : Change R) : OwnCache :=
  ⟨Std.HashSet.ofList c.writes, Std.HashSet.ofList (removedInodes c)⟩

def OwnCache.get (q : OwnCache) (f : Nat) : Bool :=
  q.writes.contains (fileKey f) || q.removes.contains f

theorem ownCache_get_eq (c : Change R) : (ownCache c).get = ownInode c := by
  funext f
  simp only [ownCache, OwnCache.get, ownInode, Std.HashSet.contains_ofList,
    removesB_eq_removed]
  simp

def droppedOwnMemo (R2 : Rd) (c : Change R) : List (Nat × List ChangeId) :=
  let q := ownCache c
  droppedOnMemo R2 q.get

theorem droppedOwnMemo_eq (R2 : Rd) (c : Change R) :
    droppedOwnMemo R2 c = ReplyRd.droppedOn R2 (ownInode c) := by
  simp only [droppedOwnMemo, droppedOnMemo_eq, ownCache_get_eq]

@[nospecialize] def reply (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : Extra0)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let R2 := stateRd st
    let q := ReplyRd.pastQ R2 c.id
    let P := ReplyRd.inPastScan R2 c.id q
    let src := ReplyRd.src R2 []
    let (xev, xj, xcode) := extra st c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := ReplyRd.declReadsV (ReplyRd.ofView (st.changeView c.id)) c (spanWith (ReplyRd.spanTabW R2 (ReplyRd.ofView (st.changeView c.id)) c P))
    let M' := R2.main.toList.filter (· != c.id)
    let dwit := ReplyRd.witnesses R2 (Agent.inMainBut st c.id) c P rs
    let dstale := !dwit.isEmpty
    -- C17: the elaborated-facts gate (P1-P3), from the facts `leanfacts` wrote.
    -- The workspace's base is `WS/.mochi/base`, which is what `leanfacts write WS`
    -- labels its facts with; a workspace on the head is labelled with `main`'s tip.
    let wsBase : Option ChangeId := match Base.parse inp.base with
      | some (.change n) => some n
      | _ => M'.getLast?
    -- and the statement fingerprints' flags added to P1 (`withFp`, never weaker)
    -- (`leanfacts statements` writes them after the workspace's facts: `parseWsFacts`)
    let (wsf, fpf) := Facts.parseWsFacts inp.wsFacts
    let gv0 := Facts.gateVerdict (Facts.parsePolicy inp.pinned) (Facts.parseFactsFile inp.facts)
      wsf (M'.getLast?) wsBase r.flags
    let gv := Facts.withFp gv0 fpf wsBase
    let gvF := gv.fields ++ [("fingerprint", .bool (Facts.fpApplies gv0 fpf wsBase).isSome)]
    let lost := (droppedOwnMemo R2 c).filter fun (f, cs) => removesB c f || cs.contains c.id
    let treeBad := decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty
    let code := max (max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
      (if gv.flagged then exitFlagged else exitOk)) (if lost.isEmpty && !treeBad then exitOk else exitFlagged)
    let lostText : List String := lost.map fun (f, cs) =>
      if cs.contains c.id then
        s!"dropped: your edits to {pathOrInode src f} are in no file on main: another landing removed or re-created it without them; they are open as F{f} (mochi conflicts)"
      else
        s!"dropped: this landing removed or re-created {pathOrInode src f} without the edits of " ++
          ", ".intercalate (cs.map (ReplyRd.label R2)) ++ s!", which it had not seen; they are open as F{f}: put them back, then mochi resolve F{f} --workspace {ws}"
    let lostJ : Json.J := .arr (lost.map fun (f, cs) => .obj [("id", .str s!"F{f}"), ("path", .str (pathOrInode src f)),
      ("changes", .arr (cs.map .num))])
    let treeText : List String := if treeBad then
      [s!"tree conflict: " ++ ", ".intercalate (((treeConflicts src.tree).eraseDups.map fun f => s!"F{f} {pathOrInode src f}")) ++
        " (mochi conflicts; a workspace on main shows a second entry at one path as NAME~F<inode>)"] else []
    let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (ReplyRd.agent R2 j)),
      ("decls", .arr (ds.map .str))])
    -- C14 P4: resolve proof-irrelevant conflicts on `main`
    let p4J : Json.J := .arr (dropped.map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
    (if dropped.isEmpty || retry then [] else [event inp.now "p4" [("workspace", .str ws), ("change", .num c.id),
      ("dropped", p4J)]]) ++
    let (chg, sds) := Agent.reportHunks st src c r
    let chgJ : Json.J := .arr (chg.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])
    let sdsJ : Json.J := .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
      ("workspace", .str (ReplyRd.agent R2 i)), ("diff", .str d)])
    (if json then [outJ (.obj ([("ok", .bool true), ("workspace", .str ws)] ++ ReplyRd.reportJ src R2 c r ++
      [("changed", chgJ), ("sides", sdsJ)] ++
      [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gvF), ("dropped", lostJ),
        ("tree_conflicts", .arr ((if treeBad then (treeConflicts src.tree).eraseDups else []).map fun f => .str s!"F{f}"))] ++ xj ++
      replyTail code))]
     else ReplyRd.reportLines src R2 r ++ (lostText ++ treeText).map (fun t => say (t ++ "\n")) ++
      chg.map (fun (p, d) => say s!"--- {pathStr p}: changed on main since you read it (your file -> main)\n{d}\n") ++
      sds.map (fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {ReplyRd.label R2 i}'s side\n{d}\n") ++
      gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
      say s!"decl-stale: {ReplyRd.label R2 j} changed {", ".intercalate ds}, which this change uses\n") ++
      dropped.map fun (p, n) =>
        say s!"p4: kept main's proof of {n} ({pathStr p}); this change's proof of the same statement was dropped\n") ++
    (if dstale && !retry then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id), ("flag", .str "decl-stale"),
      ("decl_stale", dwJ)]] else []) ++
    (if gv.how.ran then [event inp.now "gate" ([("workspace", .str ws),
      ("change", .num c.id)] ++ gv.fields)] else []) ++
    (if gv.flagged then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id),
      ("flag", .str "gate"), ("gate", .obj gvF)]] else []) ++
    [safeWrite (baseFile dir) (Base.change cid).render.toUTF8.toList, safeWrite (readsFile dir) []] ++ landedModes dir inp ++
    -- the next landing's captured reads start at this one's barrier
    (if inp.mark.isEmpty then [] else [safeWrite (startFile dir) (inp.mark ++ "\n").toUTF8.toList]) ++
    (if retry then [event inp.now "land_retry" [("workspace", .str ws), ("change", .num c.id)]]
     else ReplyRd.landEvents inp.now ws src R2 c r ++ xev ++
       (if lost.isEmpty then [] else [event inp.now "dropped" [("workspace", .str ws), ("change", .num c.id),
         ("dropped", lostJ)]])) ++ [.exit code]

theorem reportHunks_store (st : FState) (c : Change R) (r : Report) :
    Agent.reportHunks st (srcWith st []) c r =
      Agent.reportHunks st (srcWith st (Forge.Thin.storeOfT st)) c r := rfl

theorem reply_eq (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra0) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    reply inp json ws dir cid extra dropped retry rep =
      landReplyOfO inp json ws dir cid (fun st _ c r => extra st c r) dropped retry rep := by
  cases rep with
  | error e => rfl
  | ok v =>
    obtain ⟨st, c, r⟩ := v
    have hR := stateRd_agrees st
    have hs : showKey (srcWith st []) = showKey (srcWith st (Forge.Thin.storeOfT st)) := rfl
    have hp : pathOrInode (srcWith st []) = pathOrInode (srcWith st (Forge.Thin.storeOfT st)) := rfl
    rw [landReplyOfO_eq_V]
    unfold reply landReplyOfOV
    simp only [ReplyRd.spanTabW_eq hR, ReplyRd.inPastScan_eq, ReplyRd.witnesses_eq,
      droppedOwnMemo_eq, ReplyRd.droppedOn_eq, ReplyRd.reportLines_eq, ReplyRd.reportJ_eq,
      ReplyRd.landEvents_eq, ReplyRd.agent_eq_fun, ReplyRd.label_eq_fun,
      reportLines, reportJ, staleJ, landEvents, hs, hp, reportHunks_store,
      ReplyRd.inPast_full_eq, ReplyRd.pastQ_eq hR, ReplyRd.spanTab_ofView,
      ReplyRd.declReadsV_ofView, ReplyRd.src_eq hR, ReplyRd.store_eq hR, hR.main, mainOf]
    rfl

/-- The existing indexed reply when the supplier already owns the full state. -/
@[nospecialize] def indexedReply (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra0) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  Agent.ResolveOwnS.reply inp json ws dir cid (fun st _ c r => extra st c r) dropped retry rep

theorem indexedReply_eq (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra0) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    indexedReply inp json ws dir cid extra dropped retry rep =
      reply inp json ws dir cid extra dropped retry rep :=
by
  rw [indexedReply, Agent.ResolveOwnS.reply_eq, reply_eq]


/-- P5's reply reads after the snapshot state has already been computed. -/
def withLand (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Extra0)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let (sa, post) := ResolvePost.landResult st pr.1 ag it rd on cid
  match post with
  | none => landWithOnHKB inp json ws o l st dir ag it rd on cid (fun st _ c r => extra st c r) pr
  | some st2 =>
    if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
    noOut json sa ++ reply inp json ws dir cid extra pr.2 false
      (ResolveReach.report st2 (HotIx.build st2) cid)

theorem withLand_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Extra0)
    (pr : WorkspaceB × List (List String × String)) :
    withLand inp json ws o l st dir ag it rd on cid extra pr =
      ResolvePost.withLand inp json ws o l st dir ag it rd on cid (fun st _ c r => extra st c r) pr := by
  unfold withLand ResolvePost.withLand
  simp only [reply_eq, ResolveReach.report_eq]
  rfl

/-- Retain the already proved post-state for the retry-recognition guard.
An arbitrary callback may append records, so retain it only if the reply
adds no object or log bytes. -/
def withLandState (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Extra0)
    (pr : WorkspaceB × List (List String × String)) : List Action × Option FState :=
  let (sa, post) := ResolvePost.landResult st pr.1 ag it rd on cid
  match post with
  | none => (landWithOnHKB inp json ws o l st dir ag it rd on cid (fun st _ c r => extra st c r) pr, none)
  | some st2 =>
    if !snapAppends (sa.take 3) then (noOut json sa ++ failA json (errText sa), none) else
    let ta := indexedReply inp json ws dir cid extra pr.2 false
      (ResolveReach.report st2 (HotIx.build st2) cid)
    (noOut json sa ++ ta,
      if (appendedTo objFile ta).isEmpty && (appendedTo logFile ta).isEmpty then some st2 else none)

theorem withLandState_acts (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Extra0)
    (pr : WorkspaceB × List (List String × String)) :
    (withLandState inp json ws o l st dir ag it rd on cid extra pr).1 =
      withLand inp json ws o l st dir ag it rd on cid extra pr := by
  unfold withLandState withLand
  simp only [indexedReply_eq]
  cases ResolvePost.landResult st pr.1 ag it rd on cid with
  | mk sa post =>
    cases post with
    | none => rfl
    | some s => dsimp only; split <;> rfl

theorem withLandState_after (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Extra0)
    (pr : WorkspaceB × List (List String × String)) {st2 : FState}
    (hr : (withLandState inp json ws o l st dir ag it rd on cid extra pr).2 = some st2) :
    st.extend (readLog (appendedTo objFile (withLandState inp json ws o l st dir ag it rd on cid extra pr).1))
      (readLog (appendedTo logFile (withLandState inp json ws o l st dir ag it rd on cid extra pr).1)) = .ok st2 := by
  unfold withLandState at hr ⊢
  cases hres : ResolvePost.landResult st pr.1 ag it rd on cid with
  | mk sa post =>
    rw [hres] at hr
    cases post with
    | none => cases hr
    | some s =>
      dsimp only at hr ⊢
      split at hr
      · cases hr
      · next hsnap =>
        simp only [hsnap, ↓reduceIte]
        split at hr
        · next hk =>
          have hh := hk
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hh
          cases hr
          exact ResolvePost.extend_noOut_append json
            (ResolvePost.landResult_after pr.1 ag it rd on cid hres) hh.1 hh.2
        · cases hr

def checked (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Extra0) : List Action :=
  let pr := p4OnB st files on
  let acts := withLand inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem checked_eq (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Extra0) :
    checked inp files json ws o l st dir ag it rd b on cid extra =
      ResolvePost.checked inp files json ws o l st dir ag it rd b on cid (fun st _ c r => extra st c r) := by
  unfold checked ResolvePost.checked
  simp only [withLand_eq]
  rfl

/-- The guard checks the existing post-state, replaying only when a callback
changed the store appends or the snapshot path did not yield a state. -/
def checkedState (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Extra0) : List Action :=
  let pr := p4OnB st files on
  let (acts, post) := withLandState inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  let result : Except String FState := match post with
    | some st2 => .ok st2
    | none => st.extend (readLog x) (readLog y)
  match result with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem checkedState_eq (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Extra0) :
    checkedState inp files json ws o l st dir ag it rd b on cid extra =
      checked inp files json ws o l st dir ag it rd b on cid extra := by
  unfold checkedState checked
  dsimp only
  rw [← withLandState_acts inp json ws o l st dir ag it rd on cid extra]
  cases hr : withLandState inp json ws o l st dir ag it rd on cid extra (p4OnB st files on) with
  | mk acts post =>
    dsimp only
    split
    · rfl
    · cases post with
      | none => rfl
      | some st2 =>
        have hh : (withLandState inp json ws o l st dir ag it rd on cid extra (p4OnB st files on)).2 = some st2 := by
          rw [hr]
        have he := withLandState_after inp json ws o l st dir ag it rd on cid extra (p4OnB st files on) hh
        rw [hr] at he
        dsimp only at he
        rw [he]

#print axioms reply_eq
#print axioms checked_eq
#print axioms checkedState_eq

end Mochi.Foot.ResolveReply
