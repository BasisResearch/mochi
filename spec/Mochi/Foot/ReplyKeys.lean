import Mochi.Foot.RetryKeys
import Mochi.Foot.Reply
import Mochi.Foot.ReplyEarly
import Mochi.Foot.DeclTouched
namespace Mochi.Foot.ReplyRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem thinEdit_key (ed : CEdit) : (Mochi.Forge.Thin.thinEdit ed).path = ed.key := by
  cases ed <;> rfl

theorem thinWrites (o : CObj) : (Mochi.Forge.Thin.expandT o).writes = o.edits.map (·.key) := by
  simp only [Mochi.Forge.Thin.expandT,Change.writes,List.map_map]
  congr 1
  funext ed
  cases ed <;> rfl

def pastKeys (cache : KeyCache) (R : Rd) (c : ChangeId) : Option (Std.HashSet ChangeId) :=
  let deps := cachedDeps cache R
  if ordGo deps {} R.storeOrder.toList then some (pastOf deps R.storeOrder.toList c) else none

theorem pastKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : pastKeys cache R = pastQ R := by
  funext c
  rw [pastKeys,cachedDeps_eq cache R h]
  rfl

def writtenKeys (cache : KeyCache) (R : Rd) (q : Nat → Bool) : List Nat :=
  let ms := Std.HashSet.ofList R.main.toList
  dedupH (R.storeOrder.toList.flatMap fun i => match readKeysCache R.obj cache i with
    | none => []
    | some m => if ms.contains m.id then ((expandWriteRuns m.writes).filterMap keyInode).filter q else [])

theorem writtenKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (q) : writtenKeys cache R q = written R q := by
  unfold writtenKeys written flatScan
  rw [KeyCache.read_eq cache R h]
  dsimp only
  congr 1
  apply Mochi.Impl.Fast.flatMap_congr'
  intro i hi
  cases ho : R.obj i <;> simp only [Option.map_none,Option.map_some,changeKeys,expandWriteRuns_eq,thinWrites,Mochi.Forge.Thin.expandT,Change.writes,List.map_map,Function.comp_def,thinEdit_key] <;> rfl

def droppedOnKeys (cache : KeyCache) (R : Rd) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  (writtenKeys cache R q).filterMap fun f =>
    if gone (src R []) f then match droppedBy R f with | [] => none | cs => some (f,cs) else none

theorem droppedOnKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (q) :
    droppedOnKeys cache R q = droppedOn R q := by
  rw [droppedOnKeys,writtenKeys_eq cache R h]
  rfl

/-- Share the change's own-key and removal sets across all written files. -/
def droppedOwnKeys (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) :
    List (Nat × List ChangeId) :=
  let written : Std.HashSet Path := Std.HashSet.ofList c.writes
  let removed : Std.HashSet Nat := Std.HashSet.ofList (rmInodes c)
  droppedOnKeys cache R fun f => written.contains (fileKey f) || removed.contains f

theorem droppedOwnKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (c : Change Mochi.Impl.R) :
    droppedOwnKeys cache R c = droppedOn R (ownInode c) := by
  rw [droppedOwnKeys, droppedOnKeys_eq cache R h, ← ownInode_sets]
end Mochi.Foot.ReplyRd
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge Mochi.Forge.Json
@[nospecialize] def replyKeys (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let q := ReplyRd.pastKeys cache R2 c.id
    let P := ReplyRd.inPastScan R2 c.id q
    let src := ReplyRd.src R2 []
    let (xev, xj, xcode) := extra st [] c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := ReplyRd.declReadsV (ReplyRd.view R2 (some c.id)) c (spanWith (ReplyRd.spanTabW R2 (ReplyRd.view R2 (some c.id)) c P))
    let M' := R2.main.toList.filter (· != c.id)
    let mainSet := Std.HashSet.ofList R2.main.toList
    let dwit := ReplyRd.witnesses R2 (fun i => mainSet.contains i && i != c.id) c P rs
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
    let lost := (ReplyRd.droppedOwnKeys cache R2 c).filter fun (f, cs) => removesB c f || cs.contains c.id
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
    let (chg, sds) := ReplyRd.reportHunksW R2 src c r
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


theorem replyKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R)
    (inp json ws dir cid extra dropped retry rep) :
    replyKeys cache R inp json ws dir cid extra dropped retry rep =
      replyF R inp json ws dir cid extra dropped retry rep := by
  simp only [replyKeys,replyF,ReplyRd.pastKeys_eq cache R h,ReplyRd.droppedOwnKeys_eq cache R h]
  rfl
#print axioms replyKeys_eq
end Mochi.Foot
