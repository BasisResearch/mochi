import Mochi.Impl.Agent.Cli
import Mochi.Forge.Thin
import Mochi.Impl.Agent.FastReport

/-!
# C27: the landing reply from a thin store

`landReplyOfT` is `landReplyOf` with its store expanded thin
(`Forge.Thin.storeOfT`: no op's past). Every part of the reply reads only
what `thin` keeps, so the two replies are equal (`landReplyOfT_eq`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json
open Mochi.Forge.Thin (thin thinL thinE thinSrc storeOfT storeOfT_eq)

def landReplyOfT (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let S := Forge.Thin.storeOfT st
    let src := srcWith st S
    let (xev, xj, xcode) := extra st S c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := declReads (Search.fastSource st (st.changeView c.id)) c (spanWith (spanTab st S c))
    let M' := (mainOf st).filter (· != c.id)
    let dflags := (declFlags S M' c (rs.map (·.1))).toOption.getD []
    let dwit := declWitnesses S M' c rs
    let dstale := Flag.stale ∈ dflags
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
    let lost := (Mochi.Impl.Agent.dropped src).filter fun (f, cs) => removesB c f || cs.contains c.id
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

/-! ## Invariance under thinning -/

theorem storeOfT_storeOf (st : FState) : storeOfT st = (storeOf st).map thin := storeOfT_eq st

theorem srcWith_thin (st : FState) (S : List (Change R)) :
    srcWith st (S.map thin) = thinSrc (srcWith st S) := rfl

theorem showKey_thin (src : Repo.Src) : showKey (thinSrc src) = showKey src := rfl

theorem keyPath_thin (src : Repo.Src) : keyPath (thinSrc src) = keyPath src := rfl

theorem pathOrInode_thin (src : Repo.Src) : pathOrInode (thinSrc src) = pathOrInode src := rfl

theorem agentOf_thin (S : List (Change R)) (i : ChangeId) : agentOf (S.map thin) i = agentOf S i := by
  simp only [agentOf, List.find?_map, Option.map_map]
  rfl

theorem changeLabel_thin (S : List (Change R)) (i : ChangeId) :
    changeLabel (S.map thin) i = changeLabel S i := by
  simp only [changeLabel, List.find?_map]
  show (match (List.find? (fun x => x.id == i) S).map thin with
    | some c => _ | none => _) = _
  cases S.find? (fun x => x.id == i) <;> rfl

theorem changeLabel_thin' (S : List (Change R)) : changeLabel (S.map thin) = changeLabel S :=
  funext (changeLabel_thin S)

theorem thinSrc_tree (src : Repo.Src) : (thinSrc src).tree = src.tree := rfl

theorem staleJ_thin (src : Repo.Src) (S : List (Change R)) (wit : List (ChangeId × List Path)) :
    staleJ (thinSrc src) (S.map thin) wit = staleJ src S wit := by
  simp only [staleJ, showKey_thin, agentOf_thin]

theorem reportJ_thin (src : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) :
    reportJ (thinSrc src) (S.map thin) c r = reportJ src S c r := by
  simp only [reportJ, showKey_thin, staleJ_thin]

theorem reportLines_thin (src : Repo.Src) (S : List (Change R)) (r : Report) :
    reportLines (thinSrc src) (S.map thin) r = reportLines src S r := by
  simp only [reportLines, showKey_thin, changeLabel_thin]

theorem landEvents_thin (now : Nat) (ws : String) (src : Repo.Src) (S : List (Change R)) (c : Change R)
    (r : Report) : landEvents now ws (thinSrc src) (S.map thin) c r = landEvents now ws src S c r := by
  simp only [landEvents, showKey_thin, staleJ_thin, reportJ_thin]

theorem reportHunks_thin (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    reportHunks st (thinSrc src) c r = reportHunks st src c r := rfl

/-! ### Spans -/

theorem place_thinL (o : Lines.Op) (s : Mochi.Lines.State) : LinesS.place (thinL o) s = LinesS.place o s := rfl

theorem placeRun_thin (ops : List Lines.Op) (s : Mochi.Lines.State) :
    LinesS.placeRun (ops.map thinL) s = LinesS.placeRun ops s := by
  simp only [LinesS.placeRun, List.foldlM_map]; rfl

theorem inserted_thin (ops : List Lines.Op) : Lines.inserted (ops.map thinL) = Lines.inserted ops := by
  simp only [Lines.inserted, List.filterMap_map]; rfl

theorem edges_thin (ops : List Lines.Op) :
    (Lines.edges (ops.map thinL)).map (fun e => (e.src, e.dst)) =
      (Lines.edges ops).map (fun e => (e.src, e.dst)) := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, Lines.edges, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    obtain ⟨i, raw, past⟩ := o
    cases raw <;> rfl

theorem fwdOK_thin (ops : List Lines.Op) (st : List Nat) : fwdOK (ops.map thinL) st = fwdOK ops st := by
  unfold fwdOK
  have h := edges_thin ops
  generalize (.start :: (st.map .atom ++ [.stop]) : List Lines.Anchor) = full
  have key : ∀ (E : List Lines.Edge), E.all (fun e => full.contains e.src && full.contains e.dst &&
      decide (full.idxOf e.src < full.idxOf e.dst)) =
      (E.map fun e => (e.src, e.dst)).all fun e => full.contains e.1 && full.contains e.2 &&
        decide (full.idxOf e.1 < full.idxOf e.2) := by
    intro E; simp only [List.all_map]; rfl
  rw [key, key, h]

theorem spanPrep_thin (ops : List Lines.Op) : spanPrep (ops.map thinL) = spanPrep ops := by
  unfold spanPrep
  rw [placeRun_thin, inserted_thin]
  split
  · rw [fwdOK_thin]
  · rfl

theorem spanTab_thin (st : FState) (S : List (Change R)) (c : Change R) :
    spanTab st (S.map thin) c = spanTab st S c := by
  unfold spanTab
  simp only [depPairs_thin, List.filter_map, List.map_map]
  split
  · rfl
  · congr 1; funext x
    obtain ⟨f, p⟩ := x
    simp only [List.flatMap_map, Function.comp_def, lopsIn_group, Forge.Thin.lopsAt_thin]
    rw [← List.map_flatMap, spanPrep_thin]
    rfl

/-! ### Declaration staleness -/

theorem touched_thin (c : Change R) : touched (thin c) = touched c := by
  simp only [touched, thin, List.flatMap_map]
  congr 1; funext e
  obtain ⟨q, o⟩ := e
  cases q <;> rfl

theorem fpChange_thin (X : List Nat) (c : Change R) : fpChange X (thin c) = fpChange X c := by
  simp only [fpChange, touched_thin]; rfl

theorem fpStore_thin (S : List (Change R)) (c : Change R) (X : List Nat) :
    fpStore (S.map thin) c X = fpStore S c X := by
  simp only [fpStore, List.map_map]
  congr 1; funext d
  exact fpChange_thin _ d

theorem declFlags_thin (S : List (Change R)) (M : List ChangeId) (c : Change R) (X : List Nat) :
    declFlags (S.map thin) M c X = declFlags S M c X := by
  simp only [declFlags, fpStore_thin]

theorem declWitnesses_thin (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (rs : List (Nat × String)) : declWitnesses (S.map thin) M c rs = declWitnesses S M c rs := by
  simp only [declWitnesses, depPairs_thin, List.filter_map, List.filterMap_map, Function.comp_def,
    touched_thin]
  rfl

/-! ### Dropped edits -/

theorem removesB_thin (c : Change R) (f : Nat) : removesB (thin c) f = removesB c f := by
  simp only [removesB, thin, Change.opsAt, List.filterMap_map]
  induction c.edits with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨q, o⟩ := e
    cases q with
    | nil => exact congrArg (fun b => ((o : Tree.Op).raw == Tree.Raw.rm f) || b) ih
    | cons k ks => simpa [List.filterMap_cons, thinE, treePath] using ih

theorem settles_thin (src : Repo.Src) (f : Nat) (c r : Change R) :
    settles (thinSrc src) f (thin c) (thin r) = settles src f c r := by
  simp only [settles, thinSrc, depPairs_thin, removesB_thin]; rfl

theorem droppedBy_thin (src : Repo.Src) (f : Nat) : droppedBy (thinSrc src) f = droppedBy src f := by
  simp only [droppedBy, Forge.Thin.landed_thin, List.filter_map, List.map_map, List.any_map,
    Function.comp_def, Forge.Thin.writes_thin, settles_thin]
  rfl

theorem writtenInodes_thin (src : Repo.Src) : writtenInodes (thinSrc src) = writtenInodes src := by
  simp only [writtenInodes, Forge.Thin.landed_thin, List.flatMap_map, Forge.Thin.writes_thin]

theorem dropped_thin (src : Repo.Src) : dropped (thinSrc src) = dropped src := by
  simp only [dropped, writtenInodes_thin, droppedBy_thin]; rfl

/-! ## The reply -/

/-- **The reply from the thin store is the reply.** -/
theorem landReplyOfT_eq (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (hx : ∀ st c r, extra st (Forge.Thin.storeOfT st) c r = extra st (storeOf st) c r)
    (dropped : List (List String × String)) (retry : Bool) (rep : Except String (FState × Change R × Report)) :
    landReplyOfT inp json ws dir cid extra dropped retry rep = landReplyOf inp json ws dir cid extra dropped retry rep := by
  cases rep with
  | error e => rfl
  | ok x =>
    obtain ⟨st, c, r⟩ := x
    have hx' := hx st c r
    unfold landReplyOfT landReplyOf
    simp only [hx']
    rw [storeOfT_storeOf]
    generalize storeOf st = S
    simp only [srcWith_thin, spanTab_thin, declFlags_thin, declWitnesses_thin, dropped_thin,
      reportHunks_thin, pathOrInode_thin, changeLabel_thin, agentOf_thin, reportJ_thin, reportLines_thin,
      landEvents_thin, changeLabel_thin', thinSrc_tree]
    rfl

end Mochi.Impl.Agent
