import Mochi.Hot.ReplyHot
import Mochi.Hot.ReplyF
import Mochi.Hot.SpanCached

/-!
# C27: the landing reply's dropped-file check on the landing's own files

`droppedH` checks every file ever written (5.5 s on Cove for the list alone).
`landReplyOfO` is `landReplyOfH` with that check on the files the landing
writes or removes only (`droppedOn src (ownInode c)`, its written-inode list
built with a hash set, `writtenInodesH_eq`). The reply only reports dropped
files the landing removes or that list it as dropping them, and with unique
change ids such a file is one it writes (`lost_on`, `lost_hw`); so the reply is
the same (`landReplyOfO_eq`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `landReplyOfH` with the dropped-file check on the landing's own files. -/
def landReplyOfO (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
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
    let rs := declReads (Search.fastSource st (st.changeView c.id)) c (spanWith (spanTabH st S c P))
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
    let lost := (droppedOwn src c).filter fun (f, cs) => removesB c f || cs.contains c.id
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
    let (chg, sds) := reportHunks st src c r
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

theorem lost_hw {st : FState} {c : Change R} (hu : ((storeOf st).map (·.id)).Nodup) (hcS : c ∈ storeOf st)
    (f : Nat) (h : (droppedByH (srcWith st (Forge.Thin.storeOfT st)) f).contains c.id = true) :
    fileKey f ∈ c.writes := by
  unfold droppedByH at h
  simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨x, ⟨hxl, hxw, -⟩, hxid⟩ := h
  have hxS : x ∈ Forge.Thin.storeOfT st := (List.mem_filter.1 hxl).1
  rw [storeOfT_storeOf] at hxS
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxS
  have hyc : y = c := Version.nodup_map_inj hu hy hcS hxid
  subst hyc
  rwa [Forge.Thin.writes_thin] at hxw

theorem landReplyOfO_eq_H (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool) (st : FState) (c : Change R) (r : Report)
    (h4 : ∀ f, (droppedByH (srcWith st (Forge.Thin.storeOfT st)) f).contains c.id = true → fileKey f ∈ c.writes) :
    landReplyOfO inp json ws dir cid extra dropped retry (.ok (st, c, r)) =
      landReplyOfH inp json ws dir cid extra dropped retry (.ok (st, c, r)) := by
  unfold landReplyOfO landReplyOfH
  simp only [lost_on _ c h4]; rfl

theorem landReplyOfO_error (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId) extra dropped retry
    (e : String) :
    landReplyOfO inp json ws dir cid extra dropped retry (.error e) =
      landReplyOf inp json ws dir cid extra dropped retry (.error e) := rfl

/-- **The reply with the own-file check is the current one**, on a store built
by `mochi` commands. -/
theorem landReplyOfO_eq {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {c : Change R} (hcS : c ∈ storeOf st) (hlast : (mainOf st).getLast? = some c.id) (r : Report)
    (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (hx : ∀ st c r, extra st (Forge.Thin.storeOfT st) c r = extra st (storeOf st) c r)
    (dropped : List (List String × String)) (retry : Bool) :
    landReplyOfO inp json ws dir cid extra dropped retry (.ok (st, c, r)) =
      landReplyOf inp json ws dir cid extra dropped retry (.ok (st, c, r)) := by
  obtain ⟨cs, -, hb, -, -, hS, -⟩ := storeOf_twin h hl
  obtain ⟨hiB, -⟩ := built_inv hb
  rw [hS] at hcS
  have hu : ((storeOf st).map (·.id)).Nodup := hS ▸ hiB.ids
  rw [← hS] at hcS
  rw [landReplyOfO_eq_H inp json ws dir cid extra dropped retry st c r (lost_hw hu hcS)]
  exact landReplyOfH_eq h hl hcS hlast r inp json ws dir cid extra hx dropped retry

end Mochi.Impl.Agent
