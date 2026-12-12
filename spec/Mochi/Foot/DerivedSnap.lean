import Mochi.Foot.DerivedOps
import Mochi.Impl.Fast.Proof.CkptInv
import Mochi.Hot.TabStable

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
open Mochi.Impl.Fast.FState

/-- Snapshot-map lookup is application to the dependency merge, also when the
key is absent from every dependency. -/
theorem applyOwn_no_write (s : FState) (i : Nat) (p : Path) (X : FRC)
    (hs : FState.ShapeOK p X) (hw : p ∉ s.writesOf i) : s.applyOwn i p X = X := by
  cases p with
  | nil =>
    obtain ⟨ops, has, rfl⟩ := hs
    have he : s.treeOps.getD i #[] = #[] := by
      unfold FState.writesOf at hw
      by_cases h : (s.treeOps.getD i #[]).isEmpty
      · exact Array.isEmpty_iff.1 h
      · simp [h] at hw
    simp [FState.applyOwn, he, FRC.applyTree]
  | cons k ks =>
    obtain ⟨ls, rfl⟩ := hs
    have he : ((s.lineOps.getD i []).lookup (k :: ks)).getD [] = [] := by
      have hn : k :: ks ∉ (s.lineOps.getD i []).map (·.1) := by
        intro hm; exact hw (by simp [FState.writesOf, hm])
      rw [List.lookup_eq_none_iff.2]
      · rfl
      · intro ent hmem
        apply bne_iff_ne.2
        intro he
        exact hn (List.mem_map.2 ⟨ent, hmem, he.symm⟩)
    simp [FState.applyOwn, he, FL.apply, FRC.asLines]

theorem merge_empty (s : FState) (p : Path) : ∀ ds,
    (∀ d ∈ ds, s.snapAt d p = FRC.empty p) → s.mergeSnaps p ds = FRC.empty p
  | [], _ => rfl
  | [d], h => h d (by simp)
  | d :: d' :: ds, h => by
    change FRC.join s.env p (s.snapAt d p) (s.mergeSnaps p (d' :: ds)) = _
    rw [h d (by simp), merge_empty s p (d' :: ds) (fun j hj => h j (by simp [hj]))]
    cases p <;> rfl

theorem landMap_at (s : FState) (hs : FState.Shape s) (i : Nat) (ds : List Nat) (p : Path) :
    (s.landMap i ds).get p = s.applyOwn i p (s.mergeSnaps p ds) := by
  unfold FState.landMap
  split
  · rename_i d
    rw [getD_foldl_insert]
    split
    · rfl
    · rename_i hw
      exact (applyOwn_no_write s i p _ (hs.2 d p) hw).symm
  · rw [getD_foldl_insert]
    split
    · rfl
    · rename_i hw
      have hn := hw
      rw [List.mem_eraseDups, List.mem_append, not_or, List.mem_flatMap, not_exists] at hn
      have he : ∀ d ∈ ds, s.snapAt d p = FRC.empty p := by
        intro d hd
        exact pmap_get_none (fun h => hn.1 d ⟨hd, h⟩)
      rw [merge_empty s p ds he, applyOwn_no_write s i p _ (FState.shapeOK_empty p) hn.2]
      exact FState.empty_get p

/-- A registered compact op identifies its key-local edit and position. -/
theorem objOps_mem {o : CObj} {co : COp} (h : co ∈ objOps o) :
    ∃ k ks j, ∃ hj : j < (atKey o.edits (k :: ks)).length,
      co = ⟨((atKey o.edits (k :: ks))[j]).id,
        ((atKey o.edits (k :: ks))[j]).lraw, o.id, j⟩ := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
  obtain ⟨⟨ir, j⟩, hj, rfl⟩ := List.mem_map.1 h
  have hpn := ((mem_keysOf o p).1 hp).1
  cases p with
  | nil => exact (hpn rfl).elim
  | cons k ks =>
    rw [List.mk_mem_zipIdx_iff_getElem?, lopsOf_eq, List.getElem?_map] at hj
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.1 he
    refine ⟨k, ks, j, hlt, ?_⟩
    simp only [hv]

theorem objOps_at (o : CObj) (k : String) (ks : List String) (j : Nat)
    (hj : j < (atKey o.edits (k :: ks)).length) :
    (⟨((atKey o.edits (k :: ks))[j]).id, ((atKey o.edits (k :: ks))[j]).lraw,
      o.id, j⟩ : COp) ∈ objOps o := by
  have he := List.getElem_mem hj
  have hp : k :: ks ∈ keysOf o := (mem_keysOf o _).2
    ⟨by simp, ⟨_, (atKey_sub he).1, (atKey_sub he).2⟩⟩
  apply List.mem_flatMap.2
  refine ⟨k :: ks, hp, List.mem_map.2 ⟨((_, _), j), ?_, rfl⟩⟩
  rw [List.mk_mem_zipIdx_iff_getElem?, lopsOf_eq]
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
  rfl

theorem objOps_ids (o : CObj) : (objOps o).map (·.id) = lineIdsOf o := by
  unfold objOps lineIdsOf
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  congr 1
  funext p
  exact (List.map_map.symm.trans (congrArg (List.map Prod.fst) (List.zipIdx_map_fst 0 (lopsOf o p))))

/-- Only the op registration facts needed for freezing snapshots' environment. -/
structure OpInv (s : FState) : Prop where
  reg : ∀ (c : Nat) (o : CObj), s.changes[c]? = some o → ∀ co ∈ objOps o, s.env.ops[co.id]? = some co
  prov : ∀ (x : Nat) (co : COp), s.env.ops[x]? = some co → ∃ (c : Nat) (o : CObj), s.changes[c]? = some o ∧ co ∈ objOps o

/-- Submission preserves op provenance and registration when the final store
has unique edit ids. No intermediate ancestor invariant is required. -/
theorem opInv_submit {s t fin : FState} (I : fin.Inv) (O : OpInv s)
    {o : CObj} (hs : s.submit o = some t) (g : Grow t fin) : OpInv t := by
  have F := Mochi.Impl.Fast.submit_facts hs
  have hon : t.changes[o.id]? = some o := by simp [F.changes]
  have hof := g.chg o.id o hon
  have nod : (lineIdsOf o).Nodup := by
    exact SubmitFacts.lineIdsOf_nodup (Mochi.Impl.Fast.submit_facts hs) (I.edits_nodup hof)
  have hn : ∀ (c : Nat) (oc : CObj), s.changes[c]? = some oc → ∀ co ∈ objOps oc, co.id ∉ lineIdsOf o := by
    intro c oc hc co hco hx
    obtain ⟨k, ks, j, hj, rfl⟩ := objOps_mem hco
    rw [← objOps_ids] at hx
    obtain ⟨cn, hcn, heq⟩ := List.mem_map.1 hx
    obtain ⟨l, ls, n, hn, rfl⟩ := objOps_mem hcn
    have hoc : fin.changes[c]? = some oc := g.chg c oc ((grow_submit hs).chg c oc hc)
    have hu := I.uniq hoc hof (atKey_sub (List.getElem_mem hj)).1
      (atKey_sub (List.getElem_mem hn)).1 heq.symm
    have hc' : s.changes.contains c = true := contains_iff_get.2 ⟨oc, hc⟩
    have := ne_of_fresh F.fresh hc'
    simp [hu.1] at this
  have hnew : ∀ co ∈ objOps o, t.env.ops[co.id]? = some co := by
    intro co hc
    obtain ⟨k, ks, j, hj, rfl⟩ := objOps_mem hc
    have hp : k :: ks ∈ keysOf o := (mem_keysOf o _).2
      ⟨by simp, ⟨_, (atKey_sub (List.getElem_mem hj)).1, (atKey_sub (List.getElem_mem hj)).2⟩⟩
    have hh := F.opsNew nod _ hp j (by simpa [lopsOf_eq] using hj)
    simpa only [lopsOf_eq, List.getElem_map] using hh
  refine ⟨?_, ?_⟩
  · intro c oc hc co hco
    rw [F.changes, Std.HashMap.getElem?_insert] at hc
    split at hc
    · cases hc; exact hnew co hco
    · rw [F.opsOld _ (hn c oc hc co hco)]
      exact O.reg c oc hc co hco
  · intro x co hc
    by_cases hx : x ∈ lineIdsOf o
    · rw [← objOps_ids] at hx
      obtain ⟨cn, hcn, rfl⟩ := List.mem_map.1 hx
      rw [hnew cn hcn] at hc
      cases hc
      exact ⟨o.id, o, hon, hcn⟩
    · rw [F.opsOld x hx] at hc
      obtain ⟨c, oc, hoc, hco⟩ := O.prov x co hc
      exact ⟨c, oc, (grow_submit hs).chg c oc hoc, hco⟩

/-- Every line graph refers only to registered ops. -/
def SnapRefs (s : FState) : Prop := ∀ i p,
  KeyEnv.Inv (fun x => (s.env.ops[x]?).isSome = true) (s.snapAt i p).asLines

theorem refs_mono {P Q : Nat → Prop} {ls : FL} (h : KeyEnv.Inv P ls)
    (hp : ∀ x, P x → Q x) : KeyEnv.Inv Q ls :=
  ⟨fun i hi => hp i (h.ops i hi), fun y q hq => hp q (h.dels y q hq),
    fun x e he => hp e.creator (h.inc x e he)⟩

theorem partialAgree {s fin : FState} (I : fin.Inv) (O : OpInv s)
    (ids : KeyEnv.EnvIds s.env) (g : Grow s fin) :
    KeyEnv.Agree (fun x => (s.env.ops[x]?).isSome = true) s.env fin.env := by
  have hp : ∀ (x : Nat) (co : COp), s.env.ops[x]? = some co → fin.env.ops[x]? = some co := by
    intro x co hx
    obtain ⟨c, o, ho, hco⟩ := O.prov x co hx
    have h := objOps_reg I (g.chg c o ho) co hco
    rwa [ids x co hx] at h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨co, hc⟩ := Option.isSome_iff_exists.1 hx
    rw [hc, hp x co hc]
  · intro x co hx hc
    rw [ids x co hc]
    exact hx
  · intro x y a b hx hy ha hb
    obtain ⟨c, o, ho, hco⟩ := O.prov y b hb
    obtain ⟨k, ks, j, hj, hco⟩ := objOps_mem hco
    have hchg : b.chg = c := by rw [hco]; exact I.chgId c o (g.chg c o ho)
    unfold Env.hb
    rw [g.anc b.chg (by rw [hchg]; exact contains_iff_get.2 ⟨o, ho⟩)]

theorem tops_replay {s t : FState} {r : Record Cli.Hash}
    (h : FState.replay s r = .ok t) :
    ∀ c, s.changes.contains c = true → t.treeOps.getD c #[] = s.treeOps.getD c #[] := by
  cases r with
  | submit hh =>
    unfold FState.replay at h
    cases ho : s.objs.getObj cobjC hh with
    | none => simp [ho] at h
    | some o =>
      simp only [ho] at h
      cases hs : s.submit o with
      | none => simp [hs] at h
      | some s1 =>
        simp only [hs] at h
        cases h
        intro c hc
        have F := Mochi.Impl.Fast.submit_facts hs
        rw [F.treeOps, Std.HashMap.getD_insert, ne_of_fresh F.fresh hc]
        rfl
  | land i =>
    unfold FState.replay at h
    cases hl : s.land i with
    | none => simp [hl] at h
    | some s1 =>
      simp only [hl] at h
      cases h
      obtain ⟨o, _, _, _, rfl⟩ := FState.land_facts hl
      intros; rfl

theorem tops_replays : ∀ (rs : List (Record Cli.Hash)) {s t : FState},
    rs.foldlM FState.replay s = .ok t →
      ∀ c, s.changes.contains c = true → t.treeOps.getD c #[] = s.treeOps.getD c #[]
  | [], s, t, h => by cases h; intros; rfl
  | r :: rs, s, t, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i s1 h1
      intro c hc
      rw [tops_replays rs h c ((grow_replay h1).1.contains hc), tops_replay h1 c hc]

theorem lids_present {s fin : FState} (I : fin.Inv) (O : OpInv s) (g : Grow s fin)
    {i : Nat} {o : CObj} (ho : s.changes[i]? = some o) (k : String) (ks : List String) :
    ∀ x ∈ s.lineIds i (k :: ks), (s.env.ops[x]?).isSome = true := by
  have hc := contains_iff_get.2 ⟨o, ho⟩
  have hl : s.lineIds i (k :: ks) = (atKey o.edits (k :: ks)).map (·.id) := by
    unfold FState.lineIds
    rw [← g.lops i hc]
    exact I.lineIds i o (g.chg i o ho) k ks
  intro x hx
  rw [hl] at hx
  obtain ⟨e, he, hx⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [← hx, O.reg i o ho _ (objOps_at o k ks j hj)]
  rfl

def mergeAt (E : Env) (p : Path) (get : Nat → FRC) : List Nat → FRC
  | [] => FRC.empty p
  | [d] => get d
  | d :: e :: ds => FRC.join E p (get d) (mergeAt E p get (e :: ds))

theorem merge_freeze {s fin : FState} (I : fin.Inv) (O : OpInv s)
    (ids : KeyEnv.EnvIds s.env) (g : Grow s fin) (H : SnapRefs s) (p : Path) : ∀ ds,
    s.mergeSnaps p ds = mergeAt fin.env p (fun d => s.snapAt d p) ds ∧
    KeyEnv.Inv (fun x => (s.env.ops[x]?).isSome = true) (s.mergeSnaps p ds).asLines
  | [] => by
    refine ⟨rfl, ?_⟩
    cases p <;> exact KeyEnv.empty_inv _
  | [d] => ⟨rfl, H d p⟩
  | d :: e :: ds => by
    obtain ⟨he, hi⟩ := merge_freeze I O ids g H p (e :: ds)
    have ha := H d p
    change FRC.join s.env p (s.snapAt d p) (s.mergeSnaps p (e :: ds)) = _ ∧ _
    cases p with
    | nil =>
      refine ⟨?_, KeyEnv.empty_inv _⟩
      change FRC.applyTree _ _ = _
      rw [he]
      rfl
    | cons k ks =>
      have hb : ∀ x ∈ (s.mergeSnaps (k :: ks) (e :: ds)).asLines.ops,
          (s.env.ops[x]?).isSome = true := by
        intro x hx
        exact hi.ops x (List.mem_reverse.1 hx)
      have hh := KeyEnv.apply_agree (partialAgree I O ids g) _ hb ha
      change FRC.lines (FL.join s.env (s.snapAt d (k :: ks)).asLines
        (s.mergeSnaps (k :: ks) (e :: ds)).asLines) =
        FRC.lines (FL.join fin.env (s.snapAt d (k :: ks)).asLines
          (mergeAt fin.env (k :: ks) (fun d => s.snapAt d (k :: ks)) (e :: ds)).asLines) ∧
        KeyEnv.Inv _ (FL.join s.env (s.snapAt d (k :: ks)).asLines
          (s.mergeSnaps (k :: ks) (e :: ds)).asLines)
      rw [← he]
      unfold FL.join
      split
      · exact ⟨rfl, ha⟩
      · exact ⟨congrArg FRC.lines hh.1, hh.2⟩

theorem own_freeze {s fin : FState} (I : fin.Inv) (O : OpInv s)
    (ids : KeyEnv.EnvIds s.env) (g : Grow s fin)
    (ht : ∀ c, s.changes.contains c = true → fin.treeOps.getD c #[] = s.treeOps.getD c #[])
    {i : Nat} {o : CObj} (ho : s.changes[i]? = some o) (p : Path) (X : FRC)
    (H : KeyEnv.Inv (fun x => (s.env.ops[x]?).isSome = true) X.asLines) :
    s.applyOwn i p X = fin.applyOwn i p X ∧
      KeyEnv.Inv (fun x => (s.env.ops[x]?).isSome = true) (s.applyOwn i p X).asLines := by
  have hc := contains_iff_get.2 ⟨o, ho⟩
  cases p with
  | nil =>
    refine ⟨?_, KeyEnv.empty_inv _⟩
    change FRC.applyTree _ _ = FRC.applyTree _ _
    rw [ht i hc]
  | cons k ks =>
    have h := KeyEnv.apply_agree (partialAgree I O ids g) _ (lids_present I O g ho k ks) H
    have hl : fin.lineIds i (k :: ks) = s.lineIds i (k :: ks) := by
      unfold FState.lineIds
      rw [g.lops i hc]
    change FRC.lines (FL.apply s.env (s.lineIds i (k :: ks)) X.asLines) = _ ∧ _
    exact ⟨by rw [h.1]; simp only [FState.applyOwn, ← hl]; rfl, h.2⟩

def frozenStep (fin : FState) (p : Path) (m : Std.HashMap Nat FRC) (i : Nat) : Std.HashMap Nat FRC :=
  m.insert i (fin.applyOwn i p (mergeAt fin.env p (fun d => m.getD d (FRC.empty p))
    (((fin.changes[i]?).map (·.deps)).getD [])))

def frozenSnaps (fin : FState) (p : Path) (main : Array Nat) : Std.HashMap Nat FRC :=
  main.toList.foldl (frozenStep fin p) {}

theorem opInv_land {s t : FState} (O : OpInv s) {i : Nat} (h : s.land i = some t) : OpInv t := by
  have he := KeyEnv.land_env h
  have hc := (Mochi.Disk.land_changes h).1
  constructor
  · intro c o ho co hm
    rw [he]
    exact O.reg c o (hc ▸ ho) co hm
  · intro x co ho
    rw [he] at ho
    obtain ⟨c, o, hc', hm⟩ := O.prov x co ho
    exact ⟨c, o, hc ▸ hc', hm⟩

theorem OpInv.with_log {s : FState} (O : OpInv s) (lg : List (Record Cli.Hash)) :
    OpInv {s with log := lg} := ⟨O.reg, O.prov⟩

theorem grow_beforeLog {s t : FState} {lg : List (Record Cli.Hash)}
    (g : Grow {s with log := lg} t) : Grow s t :=
  ⟨g.ord, g.main, g.chg, g.anc, g.tids, g.lops⟩

theorem refs_submit {s t : FState} (O : OpInv s) (O2 : OpInv t)
    (ids : KeyEnv.EnvIds s.env) (H : SnapRefs s) {o : CObj} (h : s.submit o = some t) : SnapRefs t := by
  have F := Mochi.Impl.Fast.submit_facts h
  intro i p
  have hh : t.snapAt i p = s.snapAt i p := by unfold FState.snapAt; rw [F.snaps]
  rw [hh]
  apply refs_mono (H i p)
  intro x hx
  obtain ⟨co, hco⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨c, oc, hoc, hm⟩ := O.prov x co hco
  rw [← ids x co hco, O2.reg c oc ((grow_submit h).chg c oc hoc) co hm]
  rfl

theorem refs_land {s t fin : FState} (I : fin.Inv) (O : OpInv s)
    (ids : KeyEnv.EnvIds s.env) (g : Grow s fin) (H : SnapRefs s) (S : FState.Shape s)
    (ht : ∀ c, s.changes.contains c = true → fin.treeOps.getD c #[] = s.treeOps.getD c #[])
    {i : Nat} (hl : s.land i = some t) : SnapRefs t := by
  obtain ⟨o, ho, _, _, rfl⟩ := FState.land_facts hl
  intro j p
  change KeyEnv.Inv _ (((s.snaps.insert i (s.landMap i o.deps)).getD j {}).get p).asLines
  rw [Std.HashMap.getD_insert]
  split
  · rw [landMap_at s S i o.deps p]
    exact (own_freeze I O ids g ht ho p _ (merge_freeze I O ids g H p o.deps).2).2
  · exact H j p

/-- Replay snapshots using the final environment. Future submissions do not
change any op or happens-before fact used by a snapshot already computed. -/
theorem frozen_replays (fin : FState) (I : fin.Inv) (p : Path) :
    ∀ (rs : List (Record Cli.Hash)) (s : FState), rs.foldlM FState.replay s = .ok fin →
    OpInv s → KeyEnv.EnvIds s.env → FState.Shape s → SnapRefs s →
    (∀ i, (frozenSnaps fin p s.main).getD i (FRC.empty p) = s.snapAt i p) →
    ∀ i, (frozenSnaps fin p fin.main).getD i (FRC.empty p) = fin.snapAt i p
  | [], s, h, _, _, _, _, eq => by cases h; exact eq
  | r :: rs, s, h, O, ids, S, H, eq => by
    have ht := tops_replays (r :: rs) h
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hr : FState.replay s r with
    | error e => rw [hr] at h; cases h
    | ok t =>
      rw [hr] at h
      have gt := grow_replays rs h
      have gs := (grow_replay hr).1.trans gt
      have ids2 := KeyEnv.replay_ids ids hr
      cases r with
      | submit hh =>
        unfold FState.replay at hr
        cases ho : s.objs.getObj cobjC hh with
        | none => simp [ho] at hr
        | some o =>
          simp only [ho] at hr
          cases hs : s.submit o with
          | none => simp [hs] at hr
          | some s1 =>
            simp only [hs] at hr
            cases hr
            have O2 := opInv_submit I O hs (grow_beforeLog gt)
            apply frozen_replays fin I p rs _ h (O2.with_log _) ids2 (show FState.Shape s1 from FState.Shape.submit S hs)
              (show SnapRefs s1 from refs_submit O O2 ids H hs)
            intro i
            have F := Mochi.Impl.Fast.submit_facts hs
            change (frozenSnaps fin p s1.main).getD i _ = s1.snapAt i p
            rw [F.main]
            change _ = (s1.snaps.getD i {}).get p
            rw [F.snaps]
            exact eq i
      | land i =>
        unfold FState.replay at hr
        cases hl : s.land i with
        | none => simp [hl] at hr
        | some s1 =>
          simp only [hl] at hr
          cases hr
          apply frozen_replays fin I p rs _ h ((opInv_land O hl).with_log _) ids2 (show FState.Shape s1 from FState.Shape.land S hl)
            (show SnapRefs s1 from refs_land I O ids gs H S ht hl)
          obtain ⟨o, ho, _, _, he⟩ := FState.land_facts hl
          have hof := gs.chg i o ho
          intro j
          rw [he]
          change (frozenSnaps fin p (s.main.push i)).getD j _ =
            ((s.snaps.insert i (s.landMap i o.deps)).getD j {}).get p
          unfold frozenSnaps
          rw [Array.toList_push, List.foldl_append]
          change ((frozenStep fin p (frozenSnaps fin p s.main) i).getD j _) = _
          unfold frozenStep
          rw [hof]
          simp only [Option.map_some, Option.getD_some, Std.HashMap.getD_insert]
          split
          · rw [landMap_at s S i o.deps p]
            have hg : (fun d => (frozenSnaps fin p s.main).getD d (FRC.empty p)) =
                (fun d => s.snapAt d p) := funext eq
            rw [hg, ← (merge_freeze I O ids gs H p o.deps).1,
              ← (own_freeze I O ids gs ht ho p _ (merge_freeze I O ids gs H p o.deps).2).1]
          · exact eq j

/-- The final-environment replay is the stored snapshot, with exact concrete
graph equality. Only the final state's invariant is assumed. -/
theorem frozen_load {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (p : Path) (i : Nat) :
    (frozenSnaps st p st.main).getD i (FRC.empty p) = st.snapAt i p := by
  rw [loadB_eq] at hl
  unfold FState.load at hl
  rcases hf : readFrames ob.toList with ⟨fs, tail⟩
  rcases hr : readRecords Codec.bytes lb.toList with ⟨rs?, ok⟩
  simp only [hf, hr] at hl
  cases ht : tail.isEmpty <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at hl
  · cases hl
  cases ho : fs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} with
  | none => simp [ho] at hl
  | some os =>
    simp only [ho] at hl
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl
    · cases hl
    cases hrs : rs? with
    | none => simp [hrs] at hl
    | some rs =>
      simp only [hrs] at hl
      apply frozen_replays st I p rs _ hl _ _ _ _ _ i
      · constructor
        · intro c o ho
          change ({} : Std.HashMap Nat CObj)[c]? = some o at ho
          simp at ho
        · intro x co ho
          change ({} : Std.HashMap Nat COp)[x]? = some co at ho
          simp at ho
      · intro x co ho
        change ({} : Std.HashMap Nat COp)[x]? = some co at ho
        simp at ho
      · constructor
        · intro q
          change FState.ShapeOK q (({} : PMapF).get q)
          rw [FState.empty_get]; exact FState.shapeOK_empty q
        · intro c q
          change FState.ShapeOK q ((({} : Std.HashMap Nat PMapF).getD c {}).get q)
          simp only [Std.HashMap.getD_empty, FState.empty_get]
          exact FState.shapeOK_empty q
      · intro c q
        change KeyEnv.Inv _ ((({} : Std.HashMap Nat PMapF).getD c {}).get q).asLines
        simp only [Std.HashMap.getD_empty, FState.empty_get]
        cases q <;> exact KeyEnv.empty_inv _
      · intro c
        change (frozenSnaps st p #[]).getD c _ = (({} : Std.HashMap Nat PMapF).getD c {}).get p
        simp [frozenSnaps, FState.empty_get]

end Mochi.Foot
