import Mochi.Hot.Reply
import Mochi.Hot.ReplyH
import Mochi.Hot.ReplayOk
import Mochi.Hot.StoreOrd

/-!
# C27 E4b: the landing reply with no history scan

`landReplyOfH` is `landReplyOfT` (the reply over the thin store, equal to
`landReplyOf`: `landReplyOfT_eq`) with `c`'s past computed once (`pastQ`), the
declaration-level witnesses from it and `main`'s hash set (`declWitnessesH`),
the declaration-stale bit read off the witnesses instead of replaying the
footprint store (`declWitnesses_ne_nil_iff`, `declFlags_ok`, `landFlags_isOk`),
and the dropped-edit check testing removals before reachability (`droppedH`).
`landReplyOfH_eq`: on a store built by `mochi` commands it is `landReplyOf`.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def landReplyOfH (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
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
    let lost := (droppedH src).filter fun (f, cs) => removesB c f || cs.contains c.id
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

/-- `landReplyOfH` is `landReplyOfT` when its three hot pieces agree. -/
theorem landReplyOfH_eq_T (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool) (st : FState) (c : Change R) (r : Report)
    (h1 : spanTabH st (Forge.Thin.storeOfT st) c (inPastQ st c.id (pastQ st (ordOK st) c.id)) = spanTab st (Forge.Thin.storeOfT st) c)
    (h2 : ∀ rs, declWitnessesH (Forge.Thin.storeOfT st) (inMainBut st c.id) c (inPastQ st c.id (pastQ st (ordOK st) c.id)) rs =
      declWitnesses (Forge.Thin.storeOfT st) ((mainOf st).filter (· != c.id)) c rs)
    (h3 : ∀ rs, (!(declWitnesses (Forge.Thin.storeOfT st) ((mainOf st).filter (· != c.id)) c rs).isEmpty) =
      decide (Flag.stale ∈ ((declFlags (Forge.Thin.storeOfT st) ((mainOf st).filter (· != c.id)) c
        (rs.map (·.1))).toOption.getD [])))
    :
    landReplyOfH inp json ws dir cid extra dropped retry (.ok (st, c, r)) =
      landReplyOfT inp json ws dir cid extra dropped retry (.ok (st, c, r)) := by
  have h3' : ∀ rs, (Flag.stale ∈ ((declFlags (Forge.Thin.storeOfT st) ((mainOf st).filter (· != c.id)) c
        (rs.map (·.1))).toOption.getD [])) ↔
      ((!(declWitnesses (Forge.Thin.storeOfT st) ((mainOf st).filter (· != c.id)) c rs).isEmpty) = true) := by
    intro rs; rw [h3 rs]; simp
  unfold landReplyOfH landReplyOfT
  simp only [h1, h2, h3', Bool.decide_eq_true, droppedH_eq]
  rfl

theorem filter_ne_last {M : List ChangeId} {x : ChangeId} (hn : M.Nodup) (hl : M.getLast? = some x) :
    M.filter (· != x) = M.dropLast := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl
  rw [List.nodup_append] at hn
  have hx : x ∉ ys := fun h => hn.2.2 _ h _ (List.mem_singleton_self _) rfl
  rw [List.filter_append, List.dropLast_concat]
  simp only [List.filter_cons, List.filter_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]
  rw [List.filter_eq_self]
  intro a ha
  simp only [bne_iff_ne, ne_eq]
  rintro rfl; exact hx ha

/-- **The hot pieces agree on a store built by `mochi` commands**, for the
last landing `c` of `main`. -/
theorem hot_pieces {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {c : Change R} (hcS : c ∈ storeOf st) (hlast : (mainOf st).getLast? = some c.id) :
    spanTabH st (Forge.Thin.storeOfT st) c (inPastQ st c.id (pastQ st (ordOK st) c.id)) = spanTab st (Forge.Thin.storeOfT st) c ∧
    (∀ rs, declWitnessesH (Forge.Thin.storeOfT st) (inMainBut st c.id) c (inPastQ st c.id (pastQ st (ordOK st) c.id)) rs =
      declWitnesses (Forge.Thin.storeOfT st) ((mainOf st).filter (· != c.id)) c rs) ∧
    (∀ rs, (!(declWitnesses (Forge.Thin.storeOfT st) ((mainOf st).filter (· != c.id)) c rs).isEmpty) =
      decide (Flag.stale ∈ ((declFlags (Forge.Thin.storeOfT st) ((mainOf st).filter (· != c.id)) c
        (rs.map (·.1))).toOption.getD []))) := by
  obtain ⟨st₁, cs₁, hl₁, -, -, I, -, -⟩ := twin_inv h
  rw [hl] at hl₁; cases hl₁
  obtain ⟨cs, -, hb, -, -, hS, hMcs⟩ := storeOf_twin h hl
  obtain ⟨hiB, hoB⟩ := built_inv hb
  have hrepo : cs.store.repo = (⟨storeOf st, mainOf st⟩ : Mochi.Repo R) := by rw [hS, hMcs]
  rw [hrepo] at hiB hoB
  -- c's id is in the store order
  have hall : ∀ i ∈ st.storeOrder.toList, ∃ o, st.changes[i]? = some o ∧ o.id = i := by
    intro i hi
    have hc := (I.ordMem i).1 hi
    cases ho : st.changes[i]? with
    | none => simp [Std.HashMap.contains_eq_isSome_getElem?, ho] at hc
    | some o => exact ⟨o, rfl, I.chgId i o ho⟩
  have hids : ((storeOf st).map (·.id)) = st.storeOrder.toList := (storeOf_pos st _ hall).1
  have hcO : c.id ∈ st.storeOrder.toList := by rw [← hids]; exact List.mem_map_of_mem hcS
  have hP := pastQ_eq I hcO
  refine ⟨by rw [hP]; rfl, fun rs => by rw [hP]; exact declWitnessesH_eq _ _ _ (inMainBut_eq I c.id) c rs, ?_⟩
  intro rs
  let Sf := storeOf st
  let M' := (mainOf st).filter (· != c.id)
  have hM' : M' = (mainOf st).dropLast := filter_ne_last hiB.main hlast
  have hmain : mainOf st = M' ++ [c.id] := by
    rw [hM']; obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hlast; simp [hys]
  rw [storeOfT_storeOf]
  rw [declWitnesses_thin]
  rw [declFlags_thin]
  -- the footprint replay succeeds
  have hfpids : ((fpStore Sf c (rs.map (·.1))).map (·.id)).Nodup := by
    simpa [fpStore, fpChange, List.map_map, Function.comp_def] using hiB.ids
  have hnd : M'.Nodup := by rw [hM']; exact hiB.main.sublist (List.dropLast_sublist _)
  obtain ⟨fs, hfs⟩ := Generic.landFlags_isOk fpB (fpStore Sf c (rs.map (·.1))) M'
    (fpChange (rs.map (·.1)) c) hfpids hnd
    (fun x hx => by
      obtain ⟨d0, hd0, he⟩ := hiB.mainIn x (by rw [hmain]; exact List.mem_append_left _ hx)
      exact ⟨_, List.mem_map_of_mem hd0, he⟩)
    (fun k hk d hd he e he' => by
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
      have hk' : k < (mainOf st).length := by rw [hmain]; simp; omega
      have hmk : (mainOf st)[k] = d0.id := by
        rw [List.getElem_of_eq hmain hk', List.getElem_append_left hk]; exact he.symm
      have := hoB d0 hd0 k hk' hmk e he'
      rwa [hmain, List.take_append_of_le_length (Nat.le_of_lt hk)] at this)
    (List.mem_map.2 ⟨c, hcS, by simp⟩)
    (by show c.id ∉ M'; intro hm; simp [M'] at hm)
    (fun e he => by
      have hk : M'.length < (mainOf st).length := by rw [hmain]; simp
      have hmk : (mainOf st)[M'.length] = c.id := by
        rw [List.getElem_of_eq hmain]; simp
      have := hoB c hcS _ hk hmk e he
      rwa [hmain, List.take_left] at this)
  have hdf : declFlags Sf M' c (rs.map (·.1)) = .ok fs := hfs
  obtain ⟨-, hst⟩ := declFlags_ok hiB.ids hcS hdf
  rw [hdf]
  simp only [Except.toOption, Option.getD_some]
  apply Bool.eq_iff_iff.2
  constructor
  · intro hne
    exact decide_eq_true (hst.2 ((declWitnesses_ne_nil_iff _ _ _ _).1 (by simpa [List.isEmpty_iff] using hne)))
  · intro hd
    have := (declWitnesses_ne_nil_iff _ _ _ _).2 (hst.1 (of_decide_eq_true hd))
    simpa [List.isEmpty_iff] using this

/-- **The hot reply is the reply.** On a store built by `mochi` commands, for
the last landing `c` of `main`, `landReplyOfH` (no expanded store, no
quadratic scan, no footprint replay) is `landReplyOf`. -/
theorem landReplyOfH_eq {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {c : Change R} (hcS : c ∈ storeOf st) (hlast : (mainOf st).getLast? = some c.id) (r : Report)
    (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (hx : ∀ st c r, extra st (Forge.Thin.storeOfT st) c r = extra st (storeOf st) c r)
    (dropped : List (List String × String)) (retry : Bool) :
    landReplyOfH inp json ws dir cid extra dropped retry (.ok (st, c, r)) =
      landReplyOf inp json ws dir cid extra dropped retry (.ok (st, c, r)) := by
  obtain ⟨h1, h2, h3⟩ := hot_pieces h hl hcS hlast
  rw [landReplyOfH_eq_T inp json ws dir cid extra dropped retry st c r h1 h2 h3]
  exact landReplyOfT_eq inp json ws dir cid extra hx dropped retry _

end Mochi.Impl.Agent
