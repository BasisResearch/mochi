import Mochi.Hot.DeclSkipVerts
import Mochi.Hot.DeclSkip
import Mochi.Hot.ReplanAlign
import Mochi.Hot.ResolveOwnS
import Mochi.Hot.OwnSparse

namespace Mochi.Impl.Agent.ReplanReplyFast
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json
open ReplanAlign ResolveOwn

abbrev HunkPair := List (List String × String) × List (List String × ChangeId × String)

@[nospecialize] def replyWith (hh : HunkPair) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let S := Forge.Thin.storeOfT st
    let q := pastQ st (ordOK st) c.id
    let P := inPastQ st c.id q
    let src := srcWith st S
    let (xev, xj, xcode) := extra st S c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := DeclSkip.reads (st.changeView c.id) c (spanWith (groupedSpans st S c P))
    let M' := (mainOf st).filter (· != c.id)
    let dwit := declWitnessesH S (inMainBut st c.id) c P rs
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

theorem replyWith_eq (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra) (dropped : List (List String × String)) (retry : Bool)
    (st : FState) (c : Change R) (r : Report) (hh : HunkPair)
    (he : hh = reportHunks st (srcWith st (Forge.Thin.storeOfT st)) c r) :
    replyWith hh inp json ws dir cid extra dropped retry (.ok (st, c, r)) =
      ResolveOwn.reply inp json ws dir cid extra dropped retry (.ok (st, c, r)) := by
  unfold replyWith ResolveOwn.reply
  rw [he]
  simp only [DeclSkip.reads_eq]
  rfl

def reply (m : Memo) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action × Memo :=
  match rep with
  | .error e => (failA json e, m)
  | .ok (st, c, r) =>
    if c.edits.isEmpty then
      (ResolveOwnS.reply inp json ws dir cid extra dropped retry rep, m)
    else
      let res := ReplanAlign.report m st (srcWith st (Forge.Thin.storeOfT st)) c r
      (replyWith res.1 inp json ws dir cid extra dropped retry rep, bound (res.2 ++ m))

theorem reply_eq {m : Memo} (h : Sound m) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId) (extra : Extra)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    (reply m inp json ws dir cid extra dropped retry rep).1 =
      landReplyOfO inp json ws dir cid extra dropped retry rep := by
  cases rep with
  | error e => rfl
  | ok x =>
    obtain ⟨st, c, r⟩ := x
    unfold reply
    dsimp only
    split
    · simpa only using (ResolveOwnS.reply_eq inp json ws dir cid extra dropped retry (.ok (st, c, r)))
    · exact (replyWith_eq inp json ws dir cid extra dropped retry st c r _
        (ReplanAlign.report_eq h st _ c r)).trans (ResolveOwn.reply_eq ..)

theorem reply_sound {m : Memo} (h : Sound m) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId) (extra : Extra)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    Sound (reply m inp json ws dir cid extra dropped retry rep).2 := by
  cases rep with
  | error e => exact h
  | ok x =>
    obtain ⟨st, c, r⟩ := x
    unfold reply
    dsimp only
    split
    · exact h
    · exact bound_sound (append_sound (report_sound h st _ c r) h)

#print axioms reply_eq
#print axioms reply_sound
end Mochi.Impl.Agent.ReplanReplyFast
