import Mochi.Hot.SpanRanks
import Mochi.Hot.ReportPaths
import Mochi.Hot.DeclReadsIndex
import Mochi.Hot.ResolveDrops
import Mochi.Hot.DeclReadsV

/-! Reuse the dropped-file writer index for the reply's own-file predicate.
The peer-owned per-file `droppedByF` and its optimizations stay unchanged. -/
namespace Mochi.Impl.Agent.ResolveOwn
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def indexed (src : Mochi.Forge.Repo.Src) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  let L := landedF src
  let W := ResolveDrops.writers L
  let es := depPairs src.store
  let adj := adjOf es
  let n := src.store.length + 1
  let rs : List (ChangeId × Std.HashSet Nat × List String) :=
    L.map fun r => (r.id, Std.HashSet.ofList (rmInodes r), resolvedIds r)
  (writtenInodesF src q).filterMap fun f =>
    if gone src f then
      let ss := ((rs.filter (settlesOwn f)).map (·.1)).map fun a => (a, pastF adj n a)
      match ((W.getD (fileKey f) []).filter fun c =>
          !ss.any fun (a, p) => reachOf es a p c.id).map (·.id) with
      | [] => none
      | cs => some (f, cs)
    else none

theorem droppedOnF_eq_indexed : @droppedOnF = @indexed := by
  funext src q
  unfold droppedOnF indexed droppedByF
  simp only [ResolveDrops.writers_get, List.filter_filter, settles_any, Bool.and_comm]
  rfl

def own (src : Repo.Src) (c : Change R) : List (Nat × List ChangeId) :=
  let w : Std.HashSet Path := Std.HashSet.ofList c.writes
  let rm : Std.HashSet Nat := Std.HashSet.ofList (rmInodes c)
  indexed src fun f => w.contains (fileKey f) || rm.contains f

theorem own_eq (src : Repo.Src) (c : Change R) : own src c = droppedOwn src c := by
  rw [droppedOwn_eq_S]
  unfold own droppedOwnS
  rw [droppedOnF_eq_indexed]

theorem own_empty (src : Repo.Src) (c : Change R) (h : c.edits = []) : own src c = [] := by
  rw [own_eq, droppedOwn_eq_S]
  have hw : c.writes = [] := by simp [Change.writes, h]
  have hr : rmInodes c = [] := by simp [rmInodes, Change.opsAt, h]; rfl
  simp [droppedOwnS, droppedOnF, writtenInodesF, hw, hr, dedupH_eq]

def ownCheap (src : Repo.Src) (c : Change R) : List (Nat × List ChangeId) :=
  if c.edits.isEmpty then [] else own src c

theorem ownCheap_eq (src : Repo.Src) (c : Change R) : ownCheap src c = own src c := by
  unfold ownCheap
  split
  · exact (own_empty src c (List.isEmpty_iff.1 ‹_›)).symm
  · rfl

theorem declReads_empty (v : FView) (c : Change R) (span : List String → List Nat → List Nat)
    (h : c.edits = []) : declReadsV v c span = [] := by
  have hz (i : Nat) : (((declsV v)[i]?).map fun d =>
      d.ids.any (fun x => decide (x ∈ touched c))).getD false = false := by
    cases (declsV v)[i]? <;> simp [touched, h, List.any_eq_false]
  unfold declReadsV
  dsimp only
  simp only [hz]
  simp

def declReadsCheap (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    List (Nat × String) :=
  if c.edits.isEmpty then [] else declReadsV v c span

theorem declReadsCheap_eq (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    declReadsCheap v c span = declReadsV v c span := by
  unfold declReadsCheap
  split
  · exact (declReads_empty v c span (List.isEmpty_iff.1 ‹_›)).symm
  · rfl

/-- One lazy grouped past shared by all declaration paths. Resolves often
read hundreds of Lean files; grouping the same edits for each file dominates
that workload. The cache is a thunk so replies with no declaration spans do
not construct it. -/
def groupedSpans (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  let v := st.changeView c.id
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t =>
    let past := Thunk.mk fun _ => (S.filter fun d => d.id == c.id || P d.id).map fun d => groupEdits d.edits
    (liveFiles tops t).map fun (f, p) =>
      (p, Thunk.mk fun _ => spanPrep (past.get.flatMap fun g => lopsIn g (fileKey f)))

theorem groupedSpans_eq (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    groupedSpans st S c P = spanTabH st S c P := rfl

@[nospecialize] def reply (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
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
    let rs := declReadsCheap (st.changeView c.id) c (spanWith (groupedSpans st S c P))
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

theorem reply_eq (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    reply inp json ws dir cid extra dropped retry rep =
      landReplyOfO inp json ws dir cid extra dropped retry rep := by
  rw [landReplyOfO_eq_V]
  cases rep with
  | error e => rfl
  | ok v =>
    obtain ⟨st, c, r⟩ := v
    unfold reply landReplyOfOV
    dsimp only
    simp only [ownCheap_eq, own_eq, declReadsCheap_eq, groupedSpans_eq]
    rfl

#print axioms droppedOnF_eq_indexed
#print axioms reply_eq
#print axioms declReadsCheap_eq
#print axioms ownCheap_eq
end Mochi.Impl.Agent.ResolveOwn
