import Mochi.Hot.ReplyShape
import Mochi.Hot.ReplyShapeBorrowed
import Mochi.Hot.DeclWitnessLazy

namespace Mochi.Impl.Agent.ReplyShapeWith
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json
open ReplanAlign ResolveOwn ReplanReplyFast DeclWitnessLazy
abbrev Extra0 := FState → Change R → Report → List Action × List (String × J) × Nat

def ready (S : List (Change R)) (hh : HunkPair) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId) (extra : Extra0)
    (dropped : List (List String × String)) (retry : Bool)
    (st : FState) (c : Change R) (r : Report) : List Action :=
let q := pastQ st (ordOK st) c.id
let P := inPastQ st c.id q
let src := srcWith st S
let (xev, xj, xcode) := extra st c r
-- C14 P5: declaration-level staleness, through the engine on footprints
let rs := Thunk.mk fun _ => DeclSkip.reads (st.changeView c.id) c (spanWith (groupedSpans st S c P))
let M' := (mainOf st).filter (· != c.id)
let dwit := witnesses S (inMainBut st c.id) c P rs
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
let lost := (ownCheap src c).filter fun (f, cs) => removesB c f || cs.contains c.id
let treeBad := decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty
let code := max (max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
  (if gv.flagged then exitFlagged else exitOk)) (if lost.isEmpty && !treeBad then exitOk else exitFlagged)
let lostText : List String := lost.map fun (f, cs) =>
  if cs.contains c.id then
    s!"dropped: your edits to {pathOrInode src f} are in no file on main: another landing removed or re-created it without them; they are open as F{f} (mochi conflicts)"
  else
    s!"dropped: this landing removed or re-created {pathOrInode src f} without the edits of " ++
      ", ".intercalate (cs.map (changeLabel S)) ++ s!", which it had not seen; they are open as F{f}: put them back, then mochi resolve F{f} --workspace {ws}"
let lostJ : Json.J := .arr (lost.map fun (f, cs) => .obj [("id", .str s!"F{f}"), ("path", .str (pathOrInode src f)),
  ("changes", .arr (cs.map .num))])
let treeText : List String := if treeBad then
  [s!"tree conflict: " ++ ", ".intercalate (((treeConflicts src.tree).eraseDups.map fun f => s!"F{f} {pathOrInode src f}")) ++
    " (mochi conflicts; a workspace on main shows a second entry at one path as NAME~F<inode>)"] else []
let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (agentOf S j)),
  ("decls", .arr (ds.map .str))])
-- C14 P4: resolve proof-irrelevant conflicts on `main`
let p4J : Json.J := .arr (dropped.map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
(if dropped.isEmpty || retry then [] else [event inp.now "p4" [("workspace", .str ws), ("change", .num c.id),
  ("dropped", p4J)]]) ++
let (chg, sds) := hh
let chgJ : Json.J := .arr (chg.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])
let sdsJ : Json.J := .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
  ("workspace", .str (agentOf S i)), ("diff", .str d)])
(if json then [outJ (.obj ([("ok", .bool true), ("workspace", .str ws)] ++ reportJ src S c r ++
  [("changed", chgJ), ("sides", sdsJ)] ++
  [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gvF), ("dropped", lostJ),
    ("tree_conflicts", .arr ((if treeBad then (treeConflicts src.tree).eraseDups else []).map fun f => .str s!"F{f}"))] ++ xj ++
  replyTail code))]
 else reportLines src S r ++ (lostText ++ treeText).map (fun t => say (t ++ "\n")) ++
  chg.map (fun (p, d) => say s!"--- {pathStr p}: changed on main since you read it (your file -> main)\n{d}\n") ++
  sds.map (fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabel S i}'s side\n{d}\n") ++
  gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
  say s!"decl-stale: {changeLabel S j} changed {", ".intercalate ds}, which this change uses\n") ++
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
 else landEvents inp.now ws src S c r ++ xev ++
   (if lost.isEmpty then [] else [event inp.now "dropped" [("workspace", .str ws), ("change", .num c.id),
     ("dropped", lostJ)]])) ++ [.exit code]

theorem ready_old (hh : HunkPair) (inp : Input) (json : Bool) (ws dir : String)
    (cid : ChangeId) (extra : Extra0) (dropped : List (List String × String)) (retry : Bool)
    (st : FState) (c : Change R) (r : Report) :
    ready (Thin.storeOfT st) hh inp json ws dir cid extra dropped retry st c r =
      DeclWitnessLazy.replyWith hh inp json ws dir cid (fun st _ c r => extra st c r)
        dropped retry (.ok (st,c,r)) := rfl

theorem candidates (S : List (Change R)) (test : ChangeId → Bool) :
    ((S.map ReplyShape.shape).filter fun d => test d.id) =
      (S.filter fun d => test d.id).map ReplyShape.shape := by
  simp only [List.filter_map, Function.comp_def, ReplyShape.id]

theorem witnesses_empty (S : List (Change R)) (im : ChangeId → Bool) (c : Change R)
    (P : ChangeId → Bool) (rs : Thunk (List (Nat × String)))
    (h : (S.filter fun d => im d.id && d.id != c.id && !P d.id) = []) :
    witnesses S im c P rs = [] := by
  simp only [witnesses, h, List.isEmpty_nil, ↓reduceIte]

set_option maxHeartbeats 2000000 in
 theorem ready_shape (S : List (Change R)) (hh : HunkPair) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId) (extra : Extra0)
    (dropped : List (List String × String)) (retry : Bool)
    (st : FState) (c : Change R) (r : Report)
    (h : (S.filter fun d => inMainBut st c.id d.id && d.id != c.id &&
      !inPastQ st c.id (pastQ st (ordOK st) c.id) d.id) = []) :
    ready (S.map ReplyShape.shape) hh inp json ws dir cid extra dropped retry st c r =
      ready S hh inp json ws dir cid extra dropped retry st c r := by
  have hh' : ((S.map ReplyShape.shape).filter fun d => inMainBut st c.id d.id && d.id != c.id &&
      !inPastQ st c.id (pastQ st (ordOK st) c.id) d.id) = [] := by
    simpa only [h, List.map_nil] using candidates S (fun i => inMainBut st c.id i && i != c.id &&
      !inPastQ st c.id (pastQ st (ordOK st) c.id) i)
  have hl : changeLabel (S.map ReplyShape.shape) = changeLabel S :=
    funext (ReplyShape.changeLabel_eq S)
  unfold ready
  dsimp only
  simp only [witnesses_empty _ _ _ _ _ h, witnesses_empty _ _ _ _ _ hh',
    ReplyShape.source_with, ReplyShape.own, ReplyShape.labels, ReplyShape.changeLabel_eq,
    ReplyShape.pathOrInode_eq, ReplyShape.reportJ_eq, ReplyShape.reportLines_eq, ReplyShape.events_eq, hl]
  rfl

end Mochi.Impl.Agent.ReplyShapeWith
