import Mochi.Impl.Proof.BuiltInv
import Mochi.Impl.Proof.Settle

/-!
# Views of stores satisfying `Good` are well formed

`ok_of_good`/`change_ok_of_good`: the head view and the view of any landed
change are `View.OK` at `nextId`. `good_snapshot`: `doSnapshot` (on the
head or on a landed change) preserves `Good`, via `snapshot_facts`,
`good_submit` and `good_land`.
-/

namespace Mochi.Impl.BuiltMain

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli Mochi.Impl.BuiltBase Mochi.Impl.EStore
  Mochi.Impl.BuiltInv

section
variable {s : EStore} (G : Good s)
include G

theorem ok_of {g : Path → RC} (hk : ∀ p, Kinded p (g p)) (hinv : ∀ p, (g p).asLines.Inv)
    (hhist : ∀ f, Lines.Hist (g (fileKey f)).asLines.ops)
    (hsubT : ∀ o ∈ (g []).asTree.ops, o ∈ (s.head.get []).asTree.ops)
    (hsubL : ∀ k ks, ∀ o ∈ (g (k :: ks)).asLines.ops, o ∈ (s.head.get (k :: ks)).asLines.ops)
    (texts : List (Nat × Bytes)) : (⟨g, texts⟩ : View).OK (nidOf s.repo.store) where
  inv := hinv
  hist := hhist
  tree_ids o ho := by
    obtain ⟨c, hc, ho'⟩ := G.headT o (hsubT o ho)
    exact tree_lt hc ho'
  line_ids p o ho := by
    cases p with
    | nil =>
      obtain ⟨t, ht⟩ := hk []
      have : o ∈ (g []).asLines.ops := ho
      rw [ht] at this
      exact absurd this List.not_mem_nil
    | cons k ks =>
      obtain ⟨c, hc, _, ho'⟩ := G.headL k ks o (hsubL k ks o ho)
      exact lines_lt hc ho'
  fresh_keys f hf := by
    refine List.eq_nil_iff_forall_not_mem.2 fun o ho => ?_
    obtain ⟨c, hc, _, ho'⟩ := G.headL "f" [toString f] o (hsubL _ _ o ho)
    have := G.keyB c hc f o ho'
    omega

theorem ok_of_good (texts : List (Nat × Bytes)) :
    (⟨s.head.get, texts⟩ : View).OK (nidOf s.repo.store) :=
  ok_of G G.sinv.hk (head_inv G.run) G.histH (fun _ h => h) (fun _ _ _ h => h) texts

theorem change_ok_of_good {i : ChangeId} (hi : i ∈ s.repo.main) (texts : List (Nat × Bytes)) :
    (⟨s.snapAt i, texts⟩ : View).OK (nidOf s.repo.store) :=
  ok_of G (G.sinv.sk i) (G.snapInv i) (G.histS i hi) (G.sinv.subT i []) (fun k ks => G.sinv.subL i (k :: ks))
    texts

end

/-! ## `doSnapshot` -/

theorem doSnapshot_cases {st st' : State} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {acts : List Action} (h : doSnapshot st W on ag it rd = .ok (st', acts)) :
    (on = none ∧ ∃ s1, st.store.submit
        (snapshot st.headView W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd).change = some s1 ∧
        s1.land st.nextChange = some st'.store) ∨
    (∃ i, on = some i ∧ i ∈ st.store.repo.main ∧ st.store.submit
        (snapshot (st.changeView i) W st.nextChange [i] ⟨ag, it⟩ st.nextId rd).change = some st'.store) := by
  unfold doSnapshot at h
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at h
    split at h
    next =>
      split at h
      next s hs =>
        split at h
        next => cases h
        next _ v hv =>
          cases h
          have hl : EStore.land st.nextChange s = some v := by
            split at hv
            next s2 hs2 => cases hv; exact hs2
            next => cases hv
          exact .inl ⟨rfl, s, hs, hl⟩
      next => cases h
    next => cases h
  | some i =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next hi =>
      split at h
      next =>
        split at h
        next s hs =>
          cases h
          exact .inr ⟨i, rfl, hi, hs⟩
        next => cases h
      next => cases h
    next => cases h

/-- The folded twin of `doSnapshot_cases`: the same case split, stated about the object the
folded snapshot actually builds (C31-R-modes-fold). Getting this object wrong is what made
the earlier attempt diverge -- the unifier was asked to equate two ChangeObjs. -/
theorem doSnapshotFolded_cases {st st' : State} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {acts : List Action}
    (h : doSnapshotFolded st W on ag it rd ms = .ok (st', acts)) :
    (on = none ∧ ∃ s1, st.store.submit
        (snapshotM st.headView W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd ms).change = some s1 ∧
        s1.land st.nextChange = some st'.store) ∨
    (∃ i, on = some i ∧ i ∈ st.store.repo.main ∧ st.store.submit
        (snapshotM (st.changeView i) W st.nextChange [i] ⟨ag, it⟩ st.nextId rd ms).change = some st'.store) := by
  unfold doSnapshotFolded at h
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at h
    split at h
    next =>
      split at h
      next s hs =>
        split at h
        next => cases h
        next _ v hv =>
          cases h
          have hl : EStore.land st.nextChange s = some v := by
            split at hv
            next s2 hs2 => cases hv; exact hs2
            next => cases hv
          exact .inl ⟨rfl, s, hs, hl⟩
      next => cases h
    next => cases h
  | some i =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next hi =>
      split at h
      next =>
        split at h
        next s hs =>
          cases h
          exact .inr ⟨i, rfl, hi, hs⟩
        next => cases h
      next => cases h
    next => cases h

theorem good_snapshot {st st' : State} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)}
    {acts : List Action} (G : Good st.store) (hW : W.WF) (h : doSnapshot st W on ag it rd = .ok (st', acts)) :
    Good st'.store := by
  have hge : ∀ (c : Change R), (∀ k ks, ∀ x ∈ (c.opsAt (k :: ks) : List Lines.Op), st.nextId ≤ x.id) →
      ∀ p, ∀ o ∈ lopsAt c p, nidOf st.store.repo.store ≤ o.id := by
    intro c hc p o ho
    cases p with
    | nil => exact absurd ho List.not_mem_nil
    | cons k ks => exact hc k ks o ho
  have hnd : ∀ (c : Change R), (∀ k ks, ((c.opsAt (k :: ks) : List Lines.Op).map (·.id)).Nodup) →
      ∀ p, ((lopsAt c p).map (·.id)).Nodup := by
    intro c hc p
    cases p with
    | nil => exact List.nodup_nil
    | cons k ks => exact hc k ks
  rcases doSnapshot_cases h with ⟨_, s1, hs, hl⟩ | ⟨i, _, hi, hs⟩
  · have hv : st.headView.OK st.nextId := ok_of_good G st.texts
    obtain ⟨f1, f2, f3, f4⟩ := BuiltSnap.snapshot_facts hv hW st.nextChange st.frontier ⟨ag, it⟩ rd
    refine good_land (good_submit G hs (fun d hd => (mem_front.1 hd).1) (hge _ f1) (hnd _ f2) f3
      fun f => ⟨_, f4 f, fun o ho => ?_⟩) hl
    obtain ⟨j, hj, hoj⟩ := G.cover "f" [toString f] o ho
    exact mem_mergeSnaps.2 ⟨j, hj, hoj⟩
  · have hv : (st.changeView i).OK st.nextId := change_ok_of_good G hi st.texts
    obtain ⟨f1, f2, f3, f4⟩ := BuiltSnap.snapshot_facts hv hW st.nextChange [i] ⟨ag, it⟩ rd
    refine good_submit G hs (fun d hd => by rw [List.mem_singleton.1 hd]; exact hi) (hge _ f1)
      (hnd _ f2) f3 fun f => ⟨_, f4 f, fun o ho => ?_⟩
    exact mem_mergeSnaps.2 ⟨i, List.mem_singleton_self _, ho⟩

/-- The folded twin of `good_snapshot` (C31-R-modes-fold). -/
theorem good_snapshotFolded {st st' : State} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)}
    {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {acts : List Action} (G : Good st.store) (hW : W.WF)
    (h : doSnapshotFolded st W on ag it rd ms = .ok (st', acts)) :
    Good st'.store := by
  have hge : ∀ (c : Change R), (∀ k ks, ∀ x ∈ (c.opsAt (k :: ks) : List Lines.Op), st.nextId ≤ x.id) →
      ∀ p, ∀ o ∈ lopsAt c p, nidOf st.store.repo.store ≤ o.id := by
    intro c hc p o ho
    cases p with
    | nil => exact absurd ho List.not_mem_nil
    | cons k ks => exact hc k ks o ho
  have hnd : ∀ (c : Change R), (∀ k ks, ((c.opsAt (k :: ks) : List Lines.Op).map (·.id)).Nodup) →
      ∀ p, ((lopsAt c p).map (·.id)).Nodup := by
    intro c hc p
    cases p with
    | nil => exact List.nodup_nil
    | cons k ks => exact hc k ks
  rcases doSnapshotFolded_cases h with ⟨_, s1, hs, hl⟩ | ⟨i, _, hi, hs⟩
  · have hv : st.headView.OK st.nextId := ok_of_good G st.texts
    obtain ⟨f1, f2, f3, f4⟩ := BuiltSnap.snapshotM_facts hv hW st.nextChange st.frontier ⟨ag, it⟩ rd ms
    refine good_land (good_submit G hs (fun d hd => (mem_front.1 hd).1) (hge _ f1) (hnd _ f2) f3
      fun f => ⟨_, f4 f, fun o ho => ?_⟩) hl
    obtain ⟨j, hj, hoj⟩ := G.cover "f" [toString f] o ho
    exact mem_mergeSnaps.2 ⟨j, hj, hoj⟩
  · have hv : (st.changeView i).OK st.nextId := change_ok_of_good G hi st.texts
    obtain ⟨f1, f2, f3, f4⟩ := BuiltSnap.snapshotM_facts hv hW st.nextChange [i] ⟨ag, it⟩ rd ms
    refine good_submit G hs (fun d hd => by rw [List.mem_singleton.1 hd]; exact hi) (hge _ f1)
      (hnd _ f2) f3 fun f => ⟨_, f4 f, fun o ho => ?_⟩
    exact mem_mergeSnaps.2 ⟨i, List.mem_singleton_self _, ho⟩

theorem good_merge {st : State} {c : ChangeId} {s' : EStore} (G : Good st.store)
    (hl : st.store.land c = some s') : Good s' := good_land G hl


/-- The change `merge-heads` lands, every head as a dependency. -/
def mhObj (st : State) (ag it : String) : ChangeObj := st.mergeObj ⟨ag, it⟩

theorem doMergeHeads_eq {st st' : State} {ag it : String} {acts : List Action}
    (h : doMergeHeads st ag it = .ok (st', acts)) :
    ∃ hh objs s1, ObjStore.putObj objHash changeObjC (mhObj st ag it) st.objs = some (hh, objs) ∧
      st.store.submit (mhObj st ag it).change = some s1 ∧ s1.land st.nextChange = some st'.store ∧
      st' = ⟨objs, st.log ++ [.submit hh, .land st.nextChange], st'.store, (mhObj st ag it).texts ++ st.texts⟩ ∧
      acts = [.append objFile (frame (changeObjC.enc (mhObj st ag it))),
        .append logFile (writeRecords Codec.bytes [.submit hh, .land st.nextChange]),
        say s!"change {st.nextChange} landed\n"] := by
  unfold doMergeHeads at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · next hh objs hput =>
    split at h
    · next s1 hs1 =>
      split at h
      · next s2 hs2 =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hh, objs, s1, hput, hs1, hs2, by simp [mhObj], rfl⟩
      · cases h
    · cases h
  · cases h

theorem good_mergeHeads {st st' : State} {ag it : String} {acts : List Action} (G : Good st.store)
    (h : doMergeHeads st ag it = .ok (st', acts)) : Good st'.store := by
  obtain ⟨hh, objs, s1, -, hs, hl, -, -⟩ := doMergeHeads_eq h
  have hv : st.headView.OK st.nextId := ok_of_good G st.texts
  obtain ⟨f1, f2, f3, f4, -⟩ := SettleProof.settle_facts hv (st.frontier.map st.changeView)
    st.nextChange st.frontier ⟨ag, it⟩
  refine good_land (good_submit G hs (fun d hd => (mem_front.1 hd).1) (fun p o ho => ?_) (fun p => ?_) f3
    fun f => ⟨_, f4 f, fun o ho => ?_⟩) hl
  · cases p with
    | nil => exact absurd ho List.not_mem_nil
    | cons k ks => exact f1 k ks o ho
  · cases p with
    | nil => exact List.nodup_nil
    | cons k ks => exact f2 k ks
  · obtain ⟨j, hj, hoj⟩ := G.cover "f" [toString f] o ho
    exact mem_mergeSnaps.2 ⟨j, hj, hoj⟩

/-- The change a mode command makes (C27-R-modes-land): on main's newest change,
with one tree op per entry at a fresh id. -/
def chObj (st : State) (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (ag it : String) : ChangeObj :=
  ⟨⟨st.nextChange, st.newest, ops.zipIdx.map fun ((f, p, n, k), j) =>
      ⟨[], (⟨st.nextId + j, .chmod f p n k,
        ((List.range j).map (st.nextId + ·)).reverse ++
          sortIds (((st.newestView.get treePath).asTree.ops).map (·.id))⟩ : Tree.Op)⟩,
        [], ⟨ag, it⟩⟩, []⟩

theorem newest_sub (st : State) (d : ChangeId) (h : d ∈ st.newest) : d ∈ st.store.repo.main := by
  unfold State.newest at h
  exact List.mem_of_getLast? (Option.mem_toList.1 h)

theorem doChmods_eq {st st' : State} {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {ag it : String} {acts : List Action} (h : doChmods st ops ag it = .ok (st', acts)) :
    ∃ hh objs s1, ObjStore.putObj objHash changeObjC (chObj st ops ag it) st.objs = some (hh, objs) ∧
      st.store.submit (chObj st ops ag it).change = some s1 ∧ s1.land st.nextChange = some st'.store ∧
      st' = ⟨objs, st.log ++ [.submit hh, .land st.nextChange], st'.store, st.texts⟩ ∧
      acts = [.append objFile (frame (changeObjC.enc (chObj st ops ag it))),
        .append logFile (writeRecords Codec.bytes [.submit hh, .land st.nextChange]),
        say s!"change {st.nextChange} landed\n"] := by
  unfold doChmods at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · next hh objs hput =>
    split at h
    · next s1 hs1 =>
      split at h
      · next s2 hs2 =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hh, objs, s1, hput, hs1, hs2, by simp, rfl⟩
      · cases h
    · cases h
  · cases h

/-- **A mode change keeps the store well built.** Its edits are TREE ops, and `good_submit`'s
obligations are all about line ops, so this is `good_mergeHeads`' proof with the same empty
line history (C27-R-modes-land). -/
theorem good_chmods {st st' : State} {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {ag it : String} {acts : List Action} (G : Good st.store)
    (h : doChmods st ops ag it = .ok (st', acts)) : Good st'.store := by
  obtain ⟨hh, objs, s1, -, hs, hl, -, -⟩ := doChmods_eq h
  have hnil : ∀ p, lopsAt (chObj st ops ag it).change p = [] := by
    intro p
    cases p with
    | nil => rfl
    | cons a q =>
      simp only [lopsAt, chObj, List.filterMap_map]
      refine List.filterMap_eq_nil_iff.2 fun e he => ?_
      obtain ⟨x, -, hx⟩ := List.mem_map.1 he
      obtain ⟨⟨f, par, nm, k⟩, j⟩ := x
      simp only at hx
      subst hx
      rfl
  refine good_land (good_submit G hs (fun d hd => newest_sub st d hd) (fun p o ho => ?_)
    (fun p => by rw [hnil]; exact List.nodup_nil) (fun f o ho => ?_)
    (fun f => ⟨[], by rw [hnil]; exact Lines.Hist.nil, fun o ho => absurd ho List.not_mem_nil⟩)) hl
  · rw [hnil] at ho; cases ho
  · rw [hnil] at ho; cases ho

theorem doChmods_run {st st' : State} {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {ag it : String} {acts : List Action} (h : doChmods st ops ag it = .ok (st', acts)) :
    EStore.Run st.store st'.store := by
  obtain ⟨hh, objs, s1, -, hs, hl, -, -⟩ := doChmods_eq h
  exact .step (.submit _ hs) (.step (.land _ hl) (.refl _))

theorem doMergeHeads_run {st st' : State} {ag it : String} {acts : List Action}
    (h : doMergeHeads st ag it = .ok (st', acts)) : EStore.Run st.store st'.store := by
  obtain ⟨hh, objs, s1, -, hs, hl, -, -⟩ := doMergeHeads_eq h
  exact .step (.submit _ hs) (.step (.land _ hl) (.refl _))

end Mochi.Impl.BuiltMain
