import Mochi.Impl.Fast.Proof.CliSnap

/-!
# `sim_snapshot`: coverage and the reference snapshot

On a store built by `mochi`, the view a snapshot is taken on holds, at every
key, exactly the ops of the new change's strict ancestors there (coverage:
every landed change is a frontier change or an ancestor of one), so the
sorted view ids are the expansion's base. The id counters agree with the
reference ones.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapBuild Mochi.Impl.SnapMain Mochi.Impl.Cli

/-! ## Lists -/

theorem foldl_max_le_of : ∀ (l : List Nat) (a m : Nat), (∀ x ∈ l, x ≤ m) → l.foldl max a ≤ max a m
  | [], a, m, _ => Nat.le_max_left _ _
  | y :: l, a, m, h => by
    rw [List.foldl_cons]
    refine Nat.le_trans (foldl_max_le_of l _ m fun x hx => h x (.tail _ hx)) ?_
    have := h y (.head _)
    simp only [Nat.max_def]; split <;> split <;> omega

theorem foldl_max_congr {l₁ l₂ : List Nat} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.foldl max 0 = l₂.foldl max 0 := by
  apply Nat.le_antisymm
  · have := foldl_max_le_of l₁ 0 (l₂.foldl max 0) fun x hx => (Cli.foldl_max_le l₂ 0).2 x ((h x).1 hx)
    simpa using this
  · have := foldl_max_le_of l₂ 0 (l₁.foldl max 0) fun x hx => (Cli.foldl_max_le l₁ 0).2 x ((h x).2 hx)
    simpa using this

theorem treeSet_nodup (t : NSet) : t.toList.Nodup :=
  (Std.TreeSet.distinct_toList (t := t)).imp fun h e => h (by subst e; exact Nat.compare_eq_eq.2 rfl)

theorem flatMap_nodup_of {α β} {f : α → List β} : ∀ {L : List α}, L.Nodup → (∀ a ∈ L, (f a).Nodup) →
    (∀ a ∈ L, ∀ b ∈ L, ∀ x, x ∈ f a → x ∈ f b → a = b) → (L.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: L, hn, h1, h2 => by
    rw [List.flatMap_cons]
    have hn' := List.nodup_cons.1 hn
    refine List.nodup_append.2 ⟨h1 a (.head _), flatMap_nodup_of hn'.2 (fun b hb => h1 b (.tail _ hb))
      (fun b hb c hc => h2 b (.tail _ hb) c (.tail _ hc)), fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hy
    have := h2 a (.head _) b (.tail _ hb) x hx hxb
    subst this; exact hn'.1 hb

/-! ## Ids of an expanded change -/

def idsOfE (e : CEdit) : List Nat :=
  match e with
  | .tree i r => [i] ++ (match r with
    | .mk p _ _ => match p with | .inode d => [d] | .root => []
    | .mv f p _ => f :: (match p with | .inode d => [d] | .root => [])
    | .rm f => [f]
    | .chmod f p _ _ => f :: (match p with | .inode d => [d] | .root => []))
  | .line _ _ i _ => [i]

theorem idsOf_eq (o : CObj) : FState.idsOf o = o.edits.flatMap idsOfE := rfl

theorem editIds_expand (o : CObj) (base : Path → List Nat) (x : Nat) : ∀ (done es : List CEdit),
    x ∈ (o.expandEdits base done es).flatMap BuiltBase.editIds ↔ x ∈ es.flatMap idsOfE
  | _, [] => by simp [CObj.expandEdits]
  | done, e :: es => by
    simp only [CObj.expandEdits, List.flatMap_cons, List.mem_append]
    rw [editIds_expand o base x (done ++ [e]) es]
    apply or_congr_left
    cases e with
    | tree i r =>
      cases r with
      | mk p n k => cases p <;> simp [BuiltBase.editIds, idsOfE, Tree.Op.inode, Tree.Op.effect]
      | mv f p n => cases p <;> simp [BuiltBase.editIds, idsOfE, Tree.Op.inode, Tree.Op.effect]
      | rm f => simp [BuiltBase.editIds, idsOfE, Tree.Op.inode, Tree.Op.effect]
      | chmod f p n k => cases p <;> simp [BuiltBase.editIds, idsOfE, Tree.Op.inode, Tree.Op.effect]
    | line k ks i r => simp [BuiltBase.editIds, idsOfE]

namespace FState

variable {st : FState} (I : st.Inv)
include I

theorem Inv.nextId_ref {s : EStore} (hr : st.SRel s) : BuiltBase.nidOf s.repo.store = st.nextId := by
  rw [I.nextId, BuiltBase.nidOf]
  congr 1
  apply foldl_max_congr
  intro x
  rw [hr.store]
  simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff, allUsed]
  constructor
  · rintro ⟨c', ⟨c, hc, oc, hoc, rfl⟩, hx⟩
    refine ⟨c, hc, ?_⟩
    rw [hoc]; simp only [Option.map_some, Option.getD_some]
    rw [idsOf_eq, ← editIds_expand oc (st.base oc.id) x [] oc.edits]
    exact List.mem_flatMap.2 hx
  · rintro ⟨c, hc, hx⟩
    obtain ⟨oc, hoc⟩ := get_of_contains ((I.ordMem c).1 hc)
    rw [hoc] at hx; simp only [Option.map_some, Option.getD_some] at hx
    rw [idsOf_eq, ← editIds_expand oc (st.base oc.id) x [] oc.edits] at hx
    exact ⟨_, ⟨c, hc, oc, hoc, rfl⟩, List.mem_flatMap.1 hx⟩

theorem Inv.nextChange_ref {s : EStore} (hr : st.SRel s) :
    (s.repo.store.map (·.id)).foldl max 0 + 1 = st.nextChange := by
  rw [I.store_ids hr, I.nextChange]

/-- The ids of a line snapshot's abstraction are its ops. -/
theorem Inv.absLines_ids {k : String} {ks : List String} {X : FRC} (hX : st.FOK (k :: ks) X) :
    (st.absRC (k :: ks) X).asLines.ops.map (·.id) = X.asLines.ops := by
  obtain ⟨⟨_, hnd⟩, hreg⟩ := hX
  have hids : (X.asLines.ops.filterMap (exId st.env (st.exLine (k :: ks)))).map (·.id) = X.asLines.ops := by
    have : ∀ L : List Nat, (∀ x ∈ L, ∃ c o, st.changes[c]? = some o ∧ x ∈ st.lineIds c (k :: ks)) →
        (L.filterMap (exId st.env (st.exLine (k :: ks)))).map (·.id) = L := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x L ih =>
        obtain ⟨c, o, hc, hx⟩ := hL x (.head _)
        obtain ⟨j, hj, _, ho⟩ := I.op_of_lineIds hc hx
        rw [List.filterMap_cons, exId, ho]
        simp only [Option.map_some, List.map_cons]
        rw [ih fun y hy => hL y (.tail _ hy)]
        rfl
    exact this _ hreg
  show (LSnap.apply (X.asLines.ops.filterMap (exId st.env (st.exLine (k :: ks)))) LSnap.empty).ops.map _ = _
  rw [EStore.lapply_ops _ _ (SnapList.nodup_of_map (hids ▸ hnd)) (fun _ _ h => absurd h List.not_mem_nil)]
  rw [List.map_append]
  exact hids

theorem Inv.treeIds_idsAt {c : ChangeId} (hc : st.changes.contains c = true) :
    st.treeIds.getD c [] = st.idsAt c [] := by
  obtain ⟨o, ho⟩ := get_of_contains hc
  rw [I.treeIds c o ho, idsAt_nil, I.treeOps c o ho, treeExp_ids]

/-- Ids of the store at a key, over a set of registered changes, without repetition. -/
theorem Inv.idsAt_flat_nodup (L : List ChangeId) (hn : L.Nodup) (hreg : ∀ a ∈ L, st.changes.contains a = true)
    (p : Path) : (L.flatMap (st.idsAt · p)).Nodup := by
  refine flatMap_nodup_of hn (fun a ha => ?_) (fun a ha b hb x hxa hxb => ?_)
  · obtain ⟨o, ho⟩ := get_of_contains (hreg a ha)
    cases p with
    | nil =>
      rw [idsAt_nil, I.treeOps a o ho, treeExp_ids]; exact atKey_nodup (I.edits_nodup ho) _
    | cons k ks => exact I.lineIds_nodup ho k ks
  · cases p with
    | nil => exact I.treeIds_uniq (hreg a ha) (hreg b hb) hxa hxb
    | cons k ks =>
      obtain ⟨o, ho⟩ := get_of_contains (hreg a ha)
      obtain ⟨o', ho'⟩ := get_of_contains (hreg b hb)
      exact I.lineIds_uniq ho ho' hxa hxb

end FState

open FState in
theorem sim_snapshot_core {st : FState} {s : EStore} (I : st.Inv) (hr : st.SRel s)
    {cs : Cli.State} (hb : Built cs) (hcs : cs.store = s) (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (W : Workspace) (info : Meta) (rd : List (List String)) (v : FView) (cv : View) (deps : List ChangeId)
    (hv : (v = st.headView ∧ cv = cs.headView ∧ deps = st.frontier) ∨
      (∃ i ∈ st.main.toList, v = st.changeView i ∧ cv = cs.changeView i ∧ deps = [i]))
    {st' : FState} (hsub : st.submit (v.snapshot W st.nextChange deps info st.nextId rd) = some st') :
    (v.snapshot W st.nextChange deps info st.nextId rd).expand (st'.base st.nextChange) =
      snapshot cv W cs.nextChange deps info cs.nextId rd := by
  have F := submit_facts hsub
  have hoid : (v.snapshot W st.nextChange deps info st.nextId rd).id = st.nextChange := rfl
  have hodeps : (v.snapshot W st.nextChange deps info st.nextId rd).deps = deps := rfl
  have hdeps : ∀ d ∈ (v.snapshot W st.nextChange deps info st.nextId rd).deps, st.changes.contains d = true := by
    rw [hodeps]
    rcases hv with ⟨_, _, rfl⟩ | ⟨i, hi, _, _, rfl⟩
    · intro d hd; exact I.mainReg d ((mem_frontier st d).1 hd).1
    · intro d hd; rw [List.mem_singleton] at hd; subst hd; exact I.mainReg d hi
  have hanc : ∀ a, a ∈ st'.env.anc.getD st.nextChange {} ↔ ∃ d ∈ deps, a = d ∨ a ∈ st.env.anc.getD d {} := by
    intro a; rw [← hoid, F.mem_anc_new a, hodeps]
  obtain ⟨hget, hvenv, hvtx, hcvtx, hfok, hOK, hmem⟩ :
      (∀ p, cv.get p = st.absRC p (v.get p)) ∧ v.env = st.env ∧ v.texts = st.texts ∧ cv.texts = cs.texts ∧
      (∀ p, st.FOK p (v.get p)) ∧ cv.OK cs.nextId ∧
      (∀ p x, x ∈ frcIds p (v.get p) ↔ ∃ a, a ∈ st'.env.anc.getD st.nextChange {} ∧ x ∈ st.idsAt a p) := by
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨i, hi, rfl, rfl, rfl⟩
    · refine ⟨fun p => by
        show cs.store.head.get p = st.absRC p (st.head.get p)
        rw [hcs]; exact hr.head p, rfl, rfl, rfl, I.head_fok, built_ok hb, fun p x => ?_⟩
      show x ∈ frcIds p (st.head.get p) ↔ _
      rw [I.headIds p x]
      constructor
      · rintro ⟨c, hc, hx⟩
        obtain ⟨f, hf, hcf⟩ := I.cover c hc
        exact ⟨c, (hanc c).2 ⟨f, hf, hcf⟩, hx⟩
      · rintro ⟨a, ha, hx⟩
        obtain ⟨d, hd, had⟩ := (hanc a).1 ha
        have hdm := ((mem_frontier st d).1 hd).1
        rcases had with rfl | had
        · exact ⟨a, hdm, hx⟩
        · exact ⟨a, I.mainAnc d hdm a had, hx⟩
    · refine ⟨fun p => by
        show cs.store.snapAt i p = st.absRC p (st.snapAt i p)
        rw [hcs]; exact hr.snap i p, rfl, rfl, rfl, fun p => I.snap_fok i p,
        built_change_ok hb (by rw [hcs, hr.main]; exact hi), fun p x => ?_⟩
      show x ∈ frcIds p (st.snapAt i p) ↔ _
      rw [I.snapIds i hi p x]
      constructor
      · rintro ⟨c, hc, hx⟩; exact ⟨c, (hanc c).2 ⟨i, .head _, hc⟩, hx⟩
      · rintro ⟨a, ha, hx⟩
        obtain ⟨d, hd, had⟩ := (hanc a).1 ha
        rw [List.mem_singleton] at hd; subst hd
        exact ⟨a, had, hx⟩
  have hreg : ∀ a ∈ (st'.env.anc.getD st.nextChange {}).toList, st.changes.contains a = true :=
    fun a ha => F.anc_new_reg I hdeps (by rw [hoid]; exact Std.TreeSet.mem_toList.1 ha)
  have hperm : ∀ p, (frcIds p (v.get p)).Perm
      ((st'.env.anc.getD st.nextChange {}).toList.flatMap (st.idsAt · p)) := by
    intro p
    refine (List.perm_ext_iff_of_nodup ?_ (I.idsAt_flat_nodup _ (treeSet_nodup _) hreg p)).2 fun x => ?_
    · cases p with
      | nil => exact (hfok []).1.2
      | cons k ks => exact (hfok (k :: ks)).1.2
    · rw [hmem, List.mem_flatMap]
      simp only [Std.TreeSet.mem_toList]
  have hT : (v.get treePath).treeOps.toList = sTops cv := by
    unfold sTops; rw [hget]; rfl
  have hF : ∀ f, v.fileLines f = fileLines cv f := by
    intro f
    rw [I.fileLines_eq hvenv f (hfok _)]
    unfold fileLines
    rw [hget]
    simp only [absView, toList_lookupL, hcvtx, htexts, hvtx]
  have hni : cs.nextId = st.nextId := by
    rw [BuiltBase.nextId_eq, hcs]; exact I.nextId_ref hr
  have hnc : cs.nextChange = st.nextChange := by
    unfold State.nextChange; rw [hcs]; exact I.nextChange_ref hr
  rw [hni, hnc]
  have hlt : ∀ e ∈ sKept cv W, e.1 < st.nextId := fun e he => hni ▸ sLive_lt hOK (mem_sKept.1 he).1
  have hcov : ∀ g, st'.base st.nextChange (fileKey g) = baseOf cv g := by
    intro g
    rw [show fileKey g = "f" :: [toString g] from rfl, ← hoid, F.base_new_lines I hdeps "f" [toString g], hoid]
    unfold baseOf
    rw [hget, show fileKey g = "f" :: [toString g] from rfl, I.absLines_ids (hfok _)]
    exact (sortIds_perm (hperm ("f" :: [toString g]))).symm
  have hcov0 : st'.base st.nextChange [] = sortIds ((sTops cv).map (·.id)) := by
    rw [← hoid, ← F.ancTree_eq I hdeps, ← hT]
    unfold ancTreeOf
    rw [← F.anc, hoid]
    rw [flatMap_congr' fun a ha => I.treeIds_idsAt (hreg a ha)]
    exact (sortIds_perm (hperm [])).symm
  exact snapshot_expand v cv W _ _ info _ _ hT hF hcov hcov0 hlt rd

open FState in
/-- **`sim_snapshot_core` for the folded snapshot** (C31-R-modes-fold): same argument, with the
folded object and `snapshotM_expand` at the end. -/
theorem sim_snapshotM_core {st : FState} {s : EStore} (I : st.Inv) (hr : st.SRel s)
    {cs : Cli.State} (hb : Built cs) (hcs : cs.store = s) (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (W : Workspace) (info : Meta) (rd : List (List String)) (v : FView) (cv : View) (deps : List ChangeId)
    (hv : (v = st.headView ∧ cv = cs.headView ∧ deps = st.frontier) ∨
      (∃ i ∈ st.main.toList, v = st.changeView i ∧ cv = cs.changeView i ∧ deps = [i]))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    {st' : FState} (hsub : st.submit (v.snapshotM W st.nextChange deps info st.nextId rd ms) = some st') :
    (v.snapshotM W st.nextChange deps info st.nextId rd ms).expand (st'.base st.nextChange) =
      snapshotM cv W cs.nextChange deps info cs.nextId rd ms := by
  have F := submit_facts hsub
  have hoid : (v.snapshotM W st.nextChange deps info st.nextId rd ms).id = st.nextChange := rfl
  have hodeps : (v.snapshotM W st.nextChange deps info st.nextId rd ms).deps = deps := rfl
  have hdeps : ∀ d ∈ (v.snapshotM W st.nextChange deps info st.nextId rd ms).deps, st.changes.contains d = true := by
    rw [hodeps]
    rcases hv with ⟨_, _, rfl⟩ | ⟨i, hi, _, _, rfl⟩
    · intro d hd; exact I.mainReg d ((mem_frontier st d).1 hd).1
    · intro d hd; rw [List.mem_singleton] at hd; subst hd; exact I.mainReg d hi
  have hanc : ∀ a, a ∈ st'.env.anc.getD st.nextChange {} ↔ ∃ d ∈ deps, a = d ∨ a ∈ st.env.anc.getD d {} := by
    intro a; rw [← hoid, F.mem_anc_new a, hodeps]
  obtain ⟨hget, hvenv, hvtx, hcvtx, hfok, hOK, hmem⟩ :
      (∀ p, cv.get p = st.absRC p (v.get p)) ∧ v.env = st.env ∧ v.texts = st.texts ∧ cv.texts = cs.texts ∧
      (∀ p, st.FOK p (v.get p)) ∧ cv.OK cs.nextId ∧
      (∀ p x, x ∈ frcIds p (v.get p) ↔ ∃ a, a ∈ st'.env.anc.getD st.nextChange {} ∧ x ∈ st.idsAt a p) := by
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨i, hi, rfl, rfl, rfl⟩
    · refine ⟨fun p => by
        show cs.store.head.get p = st.absRC p (st.head.get p)
        rw [hcs]; exact hr.head p, rfl, rfl, rfl, I.head_fok, built_ok hb, fun p x => ?_⟩
      show x ∈ frcIds p (st.head.get p) ↔ _
      rw [I.headIds p x]
      constructor
      · rintro ⟨c, hc, hx⟩
        obtain ⟨f, hf, hcf⟩ := I.cover c hc
        exact ⟨c, (hanc c).2 ⟨f, hf, hcf⟩, hx⟩
      · rintro ⟨a, ha, hx⟩
        obtain ⟨d, hd, had⟩ := (hanc a).1 ha
        have hdm := ((mem_frontier st d).1 hd).1
        rcases had with rfl | had
        · exact ⟨a, hdm, hx⟩
        · exact ⟨a, I.mainAnc d hdm a had, hx⟩
    · refine ⟨fun p => by
        show cs.store.snapAt i p = st.absRC p (st.snapAt i p)
        rw [hcs]; exact hr.snap i p, rfl, rfl, rfl, fun p => I.snap_fok i p,
        built_change_ok hb (by rw [hcs, hr.main]; exact hi), fun p x => ?_⟩
      show x ∈ frcIds p (st.snapAt i p) ↔ _
      rw [I.snapIds i hi p x]
      constructor
      · rintro ⟨c, hc, hx⟩; exact ⟨c, (hanc c).2 ⟨i, .head _, hc⟩, hx⟩
      · rintro ⟨a, ha, hx⟩
        obtain ⟨d, hd, had⟩ := (hanc a).1 ha
        rw [List.mem_singleton] at hd; subst hd
        exact ⟨a, had, hx⟩
  have hreg : ∀ a ∈ (st'.env.anc.getD st.nextChange {}).toList, st.changes.contains a = true :=
    fun a ha => F.anc_new_reg I hdeps (by rw [hoid]; exact Std.TreeSet.mem_toList.1 ha)
  have hperm : ∀ p, (frcIds p (v.get p)).Perm
      ((st'.env.anc.getD st.nextChange {}).toList.flatMap (st.idsAt · p)) := by
    intro p
    refine (List.perm_ext_iff_of_nodup ?_ (I.idsAt_flat_nodup _ (treeSet_nodup _) hreg p)).2 fun x => ?_
    · cases p with
      | nil => exact (hfok []).1.2
      | cons k ks => exact (hfok (k :: ks)).1.2
    · rw [hmem, List.mem_flatMap]
      simp only [Std.TreeSet.mem_toList]
  have hT : (v.get treePath).treeOps.toList = sTops cv := by
    unfold sTops; rw [hget]; rfl
  have hF : ∀ f, v.fileLines f = fileLines cv f := by
    intro f
    rw [I.fileLines_eq hvenv f (hfok _)]
    unfold fileLines
    rw [hget]
    simp only [absView, toList_lookupL, hcvtx, htexts, hvtx]
  have hni : cs.nextId = st.nextId := by
    rw [BuiltBase.nextId_eq, hcs]; exact I.nextId_ref hr
  have hnc : cs.nextChange = st.nextChange := by
    unfold State.nextChange; rw [hcs]; exact I.nextChange_ref hr
  rw [hni, hnc]
  have hlt : ∀ e ∈ sKept cv W, e.1 < st.nextId := fun e he => hni ▸ sLive_lt hOK (mem_sKept.1 he).1
  have hcov : ∀ g, st'.base st.nextChange (fileKey g) = baseOf cv g := by
    intro g
    rw [show fileKey g = "f" :: [toString g] from rfl, ← hoid, F.base_new_lines I hdeps "f" [toString g], hoid]
    unfold baseOf
    rw [hget, show fileKey g = "f" :: [toString g] from rfl, I.absLines_ids (hfok _)]
    exact (sortIds_perm (hperm ("f" :: [toString g]))).symm
  have hcov0 : st'.base st.nextChange [] = sortIds ((sTops cv).map (·.id)) := by
    rw [← hoid, ← F.ancTree_eq I hdeps, ← hT]
    unfold ancTreeOf
    rw [← F.anc, hoid]
    rw [flatMap_congr' fun a ha => I.treeIds_idsAt (hreg a ha)]
    exact (sortIds_perm (hperm [])).symm
  exact snapshotM_expand v cv W _ _ info _ _ hT hF hcov hcov0 hlt rd ms

open FState in
/-- The fast snapshot change's op ids are fresh and distinct (as `sim_submit` needs). -/
theorem snap_fresh {st : FState} {s : EStore} (I : st.Inv) (hr : st.SRel s)
    {cs : Cli.State} (hcs : cs.store = s) (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (W : Workspace) (info : Meta) (rd : List (List String)) (v : FView) (cv : View) (deps : List ChangeId)
    (hv : (v = st.headView ∧ cv = cs.headView ∧ deps = st.frontier) ∨
      (∃ i ∈ st.main.toList, v = st.changeView i ∧ cv = cs.changeView i ∧ deps = [i])) :
    (∀ e ∈ (v.snapshot W st.nextChange deps info st.nextId rd).edits, st.nextId ≤ e.id) ∧
      ((v.snapshot W st.nextChange deps info st.nextId rd).edits.map CEdit.id).Nodup := by
  obtain ⟨hget, hvenv, hvtx, hcvtx, hfok⟩ :
      (∀ p, cv.get p = st.absRC p (v.get p)) ∧ v.env = st.env ∧ v.texts = st.texts ∧ cv.texts = cs.texts ∧
      (∀ p, st.FOK p (v.get p)) := by
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨i, hi, rfl, rfl, rfl⟩
    · exact ⟨fun p => by
        show cs.store.head.get p = st.absRC p (st.head.get p)
        rw [hcs]; exact hr.head p, rfl, rfl, rfl, I.head_fok⟩
    · exact ⟨fun p => by
        show cs.store.snapAt i p = st.absRC p (st.snapAt i p)
        rw [hcs]; exact hr.snap i p, rfl, rfl, rfl, fun p => I.snap_fok i p⟩
  have hT : (v.get treePath).treeOps.toList = sTops cv := by
    unfold sTops; rw [hget]; rfl
  have hF : ∀ f, v.fileLines f = fileLines cv f := by
    intro f
    rw [I.fileLines_eq hvenv f (hfok _)]
    unfold fileLines
    rw [hget]
    simp only [absView, toList_lookupL, hcvtx, htexts, hvtx]
  exact snapshot_ids v cv W _ _ info _ hT hF rd

open FState in
/-- `snap_fresh` for the folded snapshot (C31-R-modes-fold). -/
theorem snap_freshM {st : FState} {s : EStore} (I : st.Inv) (hr : st.SRel s)
    {cs : Cli.State} (hcs : cs.store = s) (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (W : Workspace) (info : Meta) (rd : List (List String)) (v : FView) (cv : View) (deps : List ChangeId)
    (hv : (v = st.headView ∧ cv = cs.headView ∧ deps = st.frontier) ∨
      (∃ i ∈ st.main.toList, v = st.changeView i ∧ cv = cs.changeView i ∧ deps = [i]))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    (∀ e ∈ (v.snapshotM W st.nextChange deps info st.nextId rd ms).edits, st.nextId ≤ e.id) ∧
      ((v.snapshotM W st.nextChange deps info st.nextId rd ms).edits.map CEdit.id).Nodup := by
  obtain ⟨hget, hvenv, hvtx, hcvtx, hfok⟩ :
      (∀ p, cv.get p = st.absRC p (v.get p)) ∧ v.env = st.env ∧ v.texts = st.texts ∧ cv.texts = cs.texts ∧
      (∀ p, st.FOK p (v.get p)) := by
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨i, hi, rfl, rfl, rfl⟩
    · exact ⟨fun p => by
        show cs.store.head.get p = st.absRC p (st.head.get p)
        rw [hcs]; exact hr.head p, rfl, rfl, rfl, I.head_fok⟩
    · exact ⟨fun p => by
        show cs.store.snapAt i p = st.absRC p (st.snapAt i p)
        rw [hcs]; exact hr.snap i p, rfl, rfl, rfl, fun p => I.snap_fok i p⟩
  have hT : (v.get treePath).treeOps.toList = sTops cv := by
    unfold sTops; rw [hget]; rfl
  have hF : ∀ f, v.fileLines f = fileLines cv f := by
    intro f
    rw [I.fileLines_eq hvenv f (hfok _)]
    unfold fileLines
    rw [hget]
    simp only [absView, toList_lookupL, hcvtx, htexts, hvtx]
  exact snapshotM_ids v cv W _ _ info _ hT hF rd ms

end Mochi.Impl.Fast
