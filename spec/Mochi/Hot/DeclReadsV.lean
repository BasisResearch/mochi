import Mochi.Hot.ReplyOwn

/-!
# C27-S3: a landing's declaration reads without the whole search source

`declReads (Search.fastSource st v) c span` builds the search source of the
view, every live file's lines and every change's inserted ids (1 GB on Cove,
as byte lists), and the search index over it, the uses of every declaration.
It reads only the declarations of the Lean files, the uses of the ones the
landing writes, and the lines of the files of the theorems those use.
`declReadsV` reads just that: each Lean file's declarations parsed from its
lines one file at a time, the uses of the written ones only, and a file's lines
again where a used theorem's statement is cut from them.
`declReadsV_eq`: the same reads.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- The live files of a view, with their paths (`Search.fastFiles`'s, without their lines). -/
def livePairs (v : FView) : List (Tree.Inode × List String) :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t => liveFiles tops t

theorem fastFiles_pairs (v : FView) :
    Search.fastFiles v = (livePairs v).filterMap fun (f, p) => (v.fileLines f).map (p, ·) := by
  unfold Search.fastFiles livePairs
  dsimp only
  generalize TreeK.flatten _ = T
  cases T <;> rfl

/-- The declarations of the view's Lean files, each file's lines read only while it is parsed. -/
def declsV (v : FView) : List Search.Decl :=
  (livePairs v).flatMap fun (f, p) =>
    if Search.isLeanPath p then ((v.fileLines f).map (Search.fileDecls p)).getD [] else []

theorem decls_pairs (L : List (Tree.Inode × List String)) (g : Tree.Inode → Option (List (Nat × Bytes))) :
    (L.filterMap fun (f, p) => (g f).map (p, ·)).flatMap
        (fun f => if Search.isLeanPath f.1 then Search.fileDecls f.1 f.2 else []) =
      L.flatMap fun (f, p) => if Search.isLeanPath p then ((g f).map (Search.fileDecls p)).getD [] else [] := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨f, p⟩ := x
    simp only [List.filterMap_cons, List.flatMap_cons]
    cases g f with
    | none => simp only [Option.map_none]; rw [ih]; split <;> rfl
    | some ls => simp only [Option.map_some, List.flatMap_cons]; rw [ih]; split <;> rfl

theorem decls_fast (st : FState) (v : FView) : (Search.fastSource st v).decls = declsV v := by
  unfold Search.Source.decls declsV Search.fastSource
  dsimp only
  rw [fastFiles_pairs, decls_pairs]

/-- The lines of the first live file at `p` (`Source.files`' first at `p`). -/
def linesOfV (v : FView) (p : List String) : List (Nat × Bytes) :=
  ((livePairs v).findSome? fun (f, q) => if q == p then v.fileLines f else none).getD []

theorem find_pairs (L : List (Tree.Inode × List String)) (g : Tree.Inode → Option (List (Nat × Bytes)))
    (p : List String) :
    ((L.filterMap fun (f, q) => (g f).map (q, ·)).find? (·.1 == p)).map (·.2) =
      L.findSome? fun (f, q) => if q == p then g f else none := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨f, q⟩ := x
    simp only [List.filterMap_cons, List.findSome?_cons]
    cases hg : g f with
    | none =>
      simp only [Option.map_none]
      rw [ih]
      split <;> simp_all
    | some ls =>
      simp only [Option.map_some, List.find?_cons]
      by_cases h : (q == p) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem linesOf_fast (st : FState) (v : FView) (p : List String) :
    (((Search.fastSource st v).files.find? (·.1 == p)).map (·.2)).getD [] = linesOfV v p := by
  unfold linesOfV Search.fastSource
  dsimp only
  rw [fastFiles_pairs, find_pairs]

theorem uses_build (src : Search.Source) (i : Nat) :
    (Search.Index.build src).uses i =
      Search.Index.usesIn src.decls.toArray (Search.groupByLast src.decls.toArray) i := by
  unfold Search.Index.uses Search.Index.build
  dsimp only
  by_cases h : i < src.decls.toArray.size
  · rw [Array.getElem?_ofFn]
    have h' : i < src.decls.length := by simpa using h
    simp [h']
  · rw [Array.getElem?_ofFn]
    simp only [h, ↓reduceDIte, Option.getD_none]
    unfold Search.Index.usesIn
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem uses_build_fun (src : Search.Source) :
    (Search.Index.build src).uses =
      Search.Index.usesIn src.decls.toArray (Search.groupByLast src.decls.toArray) := by
  funext i; exact uses_build src i

/-- `declReads` on the view's source, reading only what it uses. -/
def declReadsV (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    List (Nat × String) :=
  let t := touched c
  let ds := declsV v
  let da := ds.toArray
  let byLast := Search.groupByLast da
  let idx := List.range ds.length
  let written := idx.filter fun i => ((ds[i]?).map fun d => d.ids.any (· ∈ t)).getD false
  let used := (written.flatMap (Search.Index.usesIn da byLast)).eraseDups.filter (· ∉ written)
  let linesOf (p : List String) : List (Nat × Bytes) := linesOfV v p
  (written.filterMap fun i => ds[i]?.map fun d => (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => ds[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmtIds (linesOf e.path) e else e.ids)).map (·, nameStr e.name)).flatten

/-- **The same reads.** -/
theorem declReadsV_eq (st : FState) (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    declReads (Search.fastSource st v) c span = declReadsV v c span := by
  unfold declReads declReadsV
  dsimp only
  rw [uses_build_fun]
  simp only [decls_fast, linesOf_fast]

/-- `landReplyOfO` with the declaration reads from `declReadsV`. -/
@[nospecialize] def landReplyOfOV (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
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
    let rs := declReadsV (st.changeView c.id) c (spanWith (spanTabH st S c P))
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

/-- **The same reply**; the compiled code uses `landReplyOfOV`. -/
@[csimp] theorem landReplyOfO_eq_V : @landReplyOfO = @landReplyOfOV := by
  funext inp json ws dir cid extra dropped retry rep
  unfold landReplyOfO landReplyOfOV
  cases rep with
  | error e => rfl
  | ok x =>
    obtain ⟨st, c, r⟩ := x
    simp only [declReadsV_eq]
    rfl

end Mochi.Impl.Agent
