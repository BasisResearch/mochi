import Mochi.Hot.ReplyShapePlan
import Mochi.Foot.LandDropsShared
import Mochi.Hot.OwnStoreScan

/-! Report from bounded scans of the loaded compact objects, retaining no
second store of historical line markers. All output bytes remain equal. -/
set_option maxHeartbeats 2000000
namespace Mochi.Impl.Agent.ReplyStoreScan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json
open ReplanAlign ResolveOwn ReplanReplyFast DeclWitnessLazy
open Mochi.Foot

 theorem empty_valid (R : Rd) : (⟨{}⟩ : KeyCache).Valid R := by
  intro i m h
  simp at h

 theorem own_eq (st : FState) (c : Change R) :
    OwnStoreScan.own st c =
      ResolveOwn.ownCheap (srcWith st (Thin.storeOfT st)) c := by
  rw [OwnStoreScan.own_eq,LandDrops.own_eq,ReplyRd.droppedOwnKeys_eq _ _ (empty_valid _),ReplyRd.droppedOn_eq,
    ReplyRd.store_eq (ofState_agrees st),ReplyRd.src_eq (ofState_agrees st),
    ResolveOwn.ownCheap_eq,ResolveOwn.own_eq,droppedOwn_eq_S]
  simp only [droppedOwnS,droppedOn_eq_F,←ownInode_sets]

def ready (hh : HunkPair) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId) (extra : ReplyShapeWith.Extra0)
    (dropped : List (List String × String)) (retry : Bool)
    (st : FState) (c : Change R) (r : Report) : List Action :=
let q := pastQ st (ordOK st) c.id
let P := inPastQ st c.id q
let src := srcWith st []
let (xev, xj, xcode) := extra st c r
-- C14 P5: declaration-level staleness, through the engine on footprints
let M' := (mainOf st).filter (· != c.id)
let dwit : List (ChangeId × List String) := []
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
let lost := (OwnStoreScan.own st c).filter fun (f, cs) => removesB c f || cs.contains c.id
let treeBad := decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty
let code := max (max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
  (if gv.flagged then exitFlagged else exitOk)) (if lost.isEmpty && !treeBad then exitOk else exitFlagged)
let lostText : List String := lost.map fun (f, cs) =>
  if cs.contains c.id then
    s!"dropped: your edits to {pathOrInode src f} are in no file on main: another landing removed or re-created it without them; they are open as F{f} (mochi conflicts)"
  else
    s!"dropped: this landing removed or re-created {pathOrInode src f} without the edits of " ++
      ", ".intercalate (cs.map (Mochi.Foot.ReplyRd.label (Mochi.Foot.Rd.ofState st))) ++ s!", which it had not seen; they are open as F{f}: put them back, then mochi resolve F{f} --workspace {ws}"
let lostJ : Json.J := .arr (lost.map fun (f, cs) => .obj [("id", .str s!"F{f}"), ("path", .str (pathOrInode src f)),
  ("changes", .arr (cs.map .num))])
let treeText : List String := if treeBad then
  [s!"tree conflict: " ++ ", ".intercalate (((treeConflicts src.tree).eraseDups.map fun f => s!"F{f} {pathOrInode src f}")) ++
    " (mochi conflicts; a workspace on main shows a second entry at one path as NAME~F<inode>)"] else []
let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (Mochi.Foot.ReplyRd.agent (Mochi.Foot.Rd.ofState st) j)),
  ("decls", .arr (ds.map .str))])
-- C14 P4: resolve proof-irrelevant conflicts on `main`
let p4J : Json.J := .arr (dropped.map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
(if dropped.isEmpty || retry then [] else [event inp.now "p4" [("workspace", .str ws), ("change", .num c.id),
  ("dropped", p4J)]]) ++
let (chg, sds) := hh
let chgJ : Json.J := .arr (chg.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])
let sdsJ : Json.J := .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
  ("workspace", .str (Mochi.Foot.ReplyRd.agent (Mochi.Foot.Rd.ofState st) i)), ("diff", .str d)])
(if json then [outJ (.obj ([("ok", .bool true), ("workspace", .str ws)] ++ Mochi.Foot.ReplyRd.reportJ src (Mochi.Foot.Rd.ofState st) c r ++
  [("changed", chgJ), ("sides", sdsJ)] ++
  [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gvF), ("dropped", lostJ),
    ("tree_conflicts", .arr ((if treeBad then (treeConflicts src.tree).eraseDups else []).map fun f => .str s!"F{f}"))] ++ xj ++
  replyTail code))]
 else Mochi.Foot.ReplyRd.reportLines src (Mochi.Foot.Rd.ofState st) r ++ (lostText ++ treeText).map (fun t => say (t ++ "\n")) ++
  chg.map (fun (p, d) => say s!"--- {pathStr p}: changed on main since you read it (your file -> main)\n{d}\n") ++
  sds.map (fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {Mochi.Foot.ReplyRd.label (Mochi.Foot.Rd.ofState st) i}'s side\n{d}\n") ++
  gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
  say s!"decl-stale: {Mochi.Foot.ReplyRd.label (Mochi.Foot.Rd.ofState st) j} changed {", ".intercalate ds}, which this change uses\n") ++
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
 else Mochi.Foot.ReplyRd.landEvents inp.now ws src (Mochi.Foot.Rd.ofState st) c r ++ xev ++
   (if lost.isEmpty then [] else [event inp.now "dropped" [("workspace", .str ws), ("change", .num c.id),
     ("dropped", lostJ)]])) ++ [.exit code]

 theorem ready_eq (hh : HunkPair) (inp : Input) (json : Bool) (ws dir : String)
    (cid : ChangeId) (extra : ReplyShapeWith.Extra0) (dropped : List (List String × String))
    (retry : Bool) (st : FState) (c : Change R) (r : Report)
    (h : ((Thin.storeOfT st).filter fun d => inMainBut st c.id d.id && d.id != c.id &&
      !inPastQ st c.id (pastQ st (ordOK st) c.id) d.id) = []) :
    ready hh inp json ws dir cid extra dropped retry st c r =
      ReplyShapeWith.ready (Thin.storeOfT st) hh inp json ws dir cid extra dropped retry st c r := by
  have hp : pathOrInode (srcWith st []) = pathOrInode (srcWith st (Thin.storeOfT st)) := rfl
  unfold ready ReplyShapeWith.ready
  simp only [ReplyShapeWith.witnesses_empty _ _ _ _ _ h,own_eq,
    ReplyRd.reportJ_eq,ReplyRd.reportLines_eq,ReplyRd.landEvents_eq,
    ReplyRd.label_eq_fun,ReplyRd.agent_eq_fun,ReplyRd.store_eq (ofState_agrees st),
    reportJ,reportLines,staleJ,landEvents,hp]
  rfl

 def reply (m : Memo) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : ReplyShapeWith.Extra0) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action × Memo :=
  match rep with
  | .ok (st,c,r) =>
    if !c.edits.isEmpty && r.conflicts.isEmpty && r.staleBy.isEmpty && ReplyShapePlan.covered st c then
      (ready ([],[]) inp json ws dir cid extra dropped retry st c r,bound m)
    else ReplyShapePlan.reply m inp json ws dir cid extra dropped retry rep
  | .error _ => ReplyShapePlan.reply m inp json ws dir cid extra dropped retry rep

 theorem reply_eq (m : Memo) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : ReplyShapeWith.Extra0) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    reply m inp json ws dir cid extra dropped retry rep = ReplyShapePlan.reply m inp json ws dir cid extra dropped retry rep := by
  cases rep with
  | error e => rfl
  | ok rep =>
    obtain ⟨st,c,r⟩ := rep
    unfold reply
    dsimp only
    split
    · next h =>
      have hc := ReplyShapePlan.covered_sound st c ((Bool.and_eq_true _ _).mp h).2
      rw [ready_eq _ _ _ _ _ _ _ _ _ _ _ _ hc]
      unfold ReplyShapePlan.reply
      simp only [h,↓reduceIte,ReplyShape.store_eq,ReplyShapeWith.ready_shape _ _ _ _ _ _ _ _ _ _ _ _ _ hc]
    · rfl

#print axioms own_eq
#print axioms ready_eq
#print axioms reply_eq
end Mochi.Impl.Agent.ReplyStoreScan
