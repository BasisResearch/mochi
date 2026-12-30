import Mochi.Impl.Fast.Proof.CkptRel

/-!
# Steps keep the checkpoint relation

`submit`, `land` and `replay` on related states succeed together and stay
related; `doSnapshot` (on the head) gives the same actions.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

namespace FState

variable {A B : FState}

theorem CkRel.writesOf (R : CkRel A B) (i : ChangeId) : A.writesOf i = B.writesOf i := by
  unfold FState.writesOf; rw [R.treeOps, R.lineOps]

theorem CkRel.applyOwn_eq (R : CkRel A B) : A.applyOwn = B.applyOwn := by
  funext i p x
  unfold FState.applyOwn; rw [R.treeOps, R.env, R.lineOps]

theorem CkRel.applyOwn (R : CkRel A B) (i : ChangeId) (p : Path) {x y : FRC} (h : FRC.Eqv x y) :
    FRC.Eqv (A.applyOwn i p x) (B.applyOwn i p y) := by
  cases p with
  | nil => unfold FState.applyOwn; rw [R.treeOps]; exact FRC.applyTree_eqv _ h
  | cons _ _ => unfold FState.applyOwn; rw [R.env, R.lineOps, h.2.2]; exact FRC.Eqv.refl _

theorem CkRel.headApply (R : CkRel A B) (i : ChangeId) (p : Path) :
    FRC.Eqv ((A.headApply i).get p) ((B.headApply i).get p) := by
  rw [headApply_get, headApply_get, R.writesOf]
  split
  · exact R.applyOwn i p (R.head p)
  · exact R.head p

theorem CkRel.landMap_nil (R : CkRel A B) (i : ChangeId) : A.landMap i [] = B.landMap i [] := by
  unfold FState.landMap
  simp only [List.flatMap_nil, List.nil_append, R.writesOf, R.applyOwn_eq]
  rfl

theorem CkRel.landMap_one (R : CkRel A B) (i d : ChangeId) (hd : B.headIs = some d) (p : Path) :
    FRC.Eqv ((A.landMap i [d]).get p) ((B.landMap i [d]).get p) := by
  unfold FState.landMap
  rw [getD_foldl_insert, getD_foldl_insert, R.writesOf]
  split
  · exact R.applyOwn i p (R.snap d hd p)
  · exact R.snap d hd p

/-- The head after landing, and its `headIs`. -/
theorem CkRel.landHead (R : CkRel A B) (i : ChangeId) (deps : List ChangeId) :
    (A.landHead i deps (A.landMap i deps)).2 = (B.landHead i deps (B.landMap i deps)).2 ∧
    (∀ p, FRC.Eqv ((A.landHead i deps (A.landMap i deps)).1.get p)
      ((B.landHead i deps (B.landMap i deps)).1.get p)) ∧
    ((B.landHead i deps (B.landMap i deps)).2 = some i →
      ∀ p, FRC.Eqv ((A.landMap i deps).get p) ((B.landMap i deps).get p)) := by
  unfold FState.landHead
  rw [R.headIs, R.main]
  split
  · next d h hh =>
    split
    · next hdh =>
      simp at hdh; subst hdh
      exact ⟨rfl, R.landMap_one i d hh, fun _ => R.landMap_one i d hh⟩
    · exact ⟨rfl, R.headApply i, fun h => by cases h⟩
  · split
    · rw [R.landMap_nil]
      exact ⟨rfl, fun _ => FRC.Eqv.refl _, fun _ _ => FRC.Eqv.refl _⟩
    · exact ⟨rfl, R.headApply i, fun h => by cases h⟩
  · exact ⟨rfl, R.headApply i, fun h => by cases h⟩

theorem CkRel.land (R : CkRel A B) {i : ChangeId} {B' : FState} (h : B.land i = some B') :
    ∃ A', A.land i = some A' ∧ CkRel A' B' := by
  obtain ⟨o, ho, hm, hd, rfl⟩ := land_facts h
  have hc := R.changes i
  rw [ho] at hc
  obtain ⟨oA, hoA, hs⟩ : ∃ oA, A.changes[i]? = some oA ∧ oA.strip = o.strip := by
    cases h' : A.changes[i]? with
    | none => rw [h'] at hc; cases hc
    | some oA => rw [h'] at hc; exact ⟨oA, rfl, Option.some.inj hc⟩
  have hdeps : oA.deps = o.deps := by have := congrArg (fun x : CObj => x.deps) hs; exact this
  obtain ⟨A', hA'⟩ := land_some hoA (by rw [R.mainSet]; exact hm)
    (fun d hd' => by rw [R.mainSet]; exact hd d (hdeps ▸ hd'))
  refine ⟨A', hA', ?_⟩
  obtain ⟨oA', hoA', -, -, rfl⟩ := land_facts hA'
  rw [hoA] at hoA'; cases hoA'
  rw [hdeps]
  obtain ⟨L1, L2, L3⟩ := R.landHead i o.deps
  refine ⟨R.env, R.treeOps, R.treeIds, R.lineOps, R.storeOrder, R.nextId, R.nextChange, R.changes,
    R.texts, by simp only [R.main], fun c => ?_, L1, L2, fun h hh p => ?_, R.objs⟩
  · simp only [Std.HashSet.contains_insert, R.mainSet]
  · have hhi : h = i := by
      unfold FState.landHead at hh
      split at hh
      · split at hh
        · cases hh; rfl
        · cases hh
      · split at hh
        · cases hh; rfl
        · cases hh
      · cases hh
    subst hhi
    simp only [snapAt, Std.HashMap.getD_insert, beq_self_eq_true, if_true]
    exact L3 hh p

theorem CkRel.land_none (R : CkRel A B) {i : ChangeId} (h : B.land i = none) : A.land i = none := by
  cases hA : A.land i with
  | none => rfl
  | some A' =>
    exfalso
    obtain ⟨o, ho, hm, hd, -⟩ := land_facts hA
    have hc := R.changes i
    rw [ho] at hc
    obtain ⟨oB, hoB, hs⟩ : ∃ oB, B.changes[i]? = some oB ∧ o.strip = oB.strip := by
      cases h' : B.changes[i]? with
      | none => rw [h'] at hc; cases hc
      | some oB => rw [h'] at hc; exact ⟨oB, rfl, Option.some.inj hc⟩
    have hdeps : o.deps = oB.deps := by have := congrArg (fun x : CObj => x.deps) hs; exact this
    obtain ⟨B', hB'⟩ := land_some hoB (by rw [← R.mainSet]; exact hm)
      (fun d hd' => by rw [← R.mainSet]; exact hd d (hdeps ▸ hd'))
    rw [h] at hB'; cases hB'

theorem CkRel.submit (R : CkRel A B) {o : CObj} {B' : FState} (h : B.submit o = some B') :
    ∃ A', A.submit o = some A' ∧ CkRel A' B' := by
  unfold FState.submit at h ⊢
  rw [R.contains]
  split at h
  · cases h
  · next hc =>
    cases h
    rw [if_neg hc]
    refine ⟨_, rfl, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c => ?_, fun x => ?_, R.main, R.mainSet, R.headIs, R.head,
      R.snap, ?_⟩
    all_goals dsimp only
    any_goals simp only [R.env, R.treeIds, R.treeOps, R.lineOps, R.storeOrder, R.nextId, R.nextChange]
    · rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
      split
      · rfl
      · exact R.changes c
    · rw [foldr_insert_get, foldr_insert_get, R.texts]
    · exact R.objs.imp fun y ⟨o', h1, h2⟩ => ⟨o', h1, by
        simp only at h2 ⊢
        rw [Std.HashMap.contains_insert, h2, Bool.or_true]⟩

theorem CkRel.submit_none (R : CkRel A B) {o : CObj} (h : B.submit o = none) : A.submit o = none := by
  unfold FState.submit at h ⊢
  rw [R.contains]
  split at h
  · next hc => rw [if_pos hc]
  · cases h

theorem CkRel.getObj (R : CkRel A B) {k : Cli.Hash} {o : CObj} (h : FObjs.getObj cobjC B.objs k = some o)
    (hn : B.changes.contains o.id = false) : FObjs.getObj cobjC A.objs k = some o := by
  rw [FObjs.getObj_view] at h ⊢
  unfold ObjStore.getObj at h ⊢
  have hr := R.objs.lookup k
  have ea : A.objs.view = ⟨A.objs.view.objs⟩ := rfl
  have eb : B.objs.view = ⟨B.objs.view.objs⟩ := rfl
  rw [eb] at h
  rw [ea]
  rcases hr with ⟨_, h2⟩ | ⟨x, y, h1, h2, h3⟩
  · rw [h2] at h; cases h
  · rw [h2] at h
    rw [h1]
    rcases h3 with rfl | ⟨rfl, o', hd, hc⟩
    · exact h
    · simp only [Option.bind_some] at h
      rw [hd] at h; cases h
      simp only at hc
      rw [hn] at hc; cases hc

theorem CkRel.replay (R : CkRel A B) {r : Record Cli.Hash} {B' : FState} (h : B.replay r = .ok B') :
    ∃ A', A.replay r = .ok A' ∧ CkRel A' B' := by
  unfold FState.replay at h ⊢
  cases r with
  | submit k =>
    simp only [bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · next o ho =>
      split at h
      · next s hs =>
        cases h
        have hn : B.changes.contains o.id = false := by
          unfold FState.submit at hs
          split at hs
          · cases hs
          · next hc => simpa using hc
        rw [R.getObj ho hn]
        obtain ⟨A', hA', R'⟩ := R.submit hs
        simp only [hA']
        exact ⟨_, rfl, R'.with_log _ _⟩
      · cases h
    · cases h
  | land c =>
    simp only [bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · next s hs =>
      cases h
      obtain ⟨A', hA', R'⟩ := R.land hs
      simp only [hA']
      exact ⟨_, rfl, R'.with_log _ _⟩
    · cases h

theorem CkRel.foldlM_replay : ∀ {rs : List (Record Cli.Hash)} {A B B' : FState}, CkRel A B →
    rs.foldlM FState.replay B = .ok B' → ∃ A', rs.foldlM FState.replay A = .ok A' ∧ CkRel A' B'
  | [], A, B, B', R, h => by cases h; exact ⟨A, rfl, R⟩
  | r :: rs, A, B, B', R, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h ⊢
    split at h
    · cases h
    · next s hs =>
      obtain ⟨A1, hA1, R1⟩ := R.replay hs
      rw [hA1]
      exact CkRel.foldlM_replay R1 h

/-! ## `mochi snapshot` on the head -/

section
variable (W : Workspace) (ag it : String)

theorem doSnap_sub_none (st : FState) {h : Cli.Hash} {objs : FObjs}
    (hput : FObjs.putObj cobjC (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd) st.objs = some (h, objs))
    (hsub : st.submit (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd) = none) :
    st.doSnapshot W none ag it rd = .error "duplicate change id" := by
  unfold FState.doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_none]
  rfl

theorem doSnapM_sub_none (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) {h : Cli.Hash} {objs : FObjs}
    (hput : FObjs.putObj cobjC (st.headView.snapshotM W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd ms) st.objs = some (h, objs))
    (hsub : st.submit (st.headView.snapshotM W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd ms) = none) :
    st.doSnapshotFolded W none ag it rd ms = .error "duplicate change id" := by
  unfold FState.doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_none]
  rfl

theorem doSnap_land_none (st : FState) {h : Cli.Hash} {objs : FObjs} {st1 : FState}
    (hput : FObjs.putObj cobjC (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd) st.objs = some (h, objs))
    (hsub : st.submit (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd) = some st1)
    (hland : st1.land st.nextChange = none) :
    st.doSnapshot W none ag it rd = .error "cannot land" := by
  unfold FState.doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_some, FState.land_objs, hland, Option.map_none]
  rfl

theorem doSnapM_land_none (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) {h : Cli.Hash} {objs : FObjs} {st1 : FState}
    (hput : FObjs.putObj cobjC (st.headView.snapshotM W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd ms) st.objs = some (h, objs))
    (hsub : st.submit (st.headView.snapshotM W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd ms) = some st1)
    (hland : st1.land st.nextChange = none) :
    st.doSnapshotFolded W none ag it rd ms = .error "cannot land" := by
  unfold FState.doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_some, FState.land_objs, hland, Option.map_none]
  rfl

theorem putObj_rel {Q : Bytes → Prop} {a b : FObjs} (r : ORel Q a.view.objs b.view.objs) (o : CObj)
    (hq : ∀ y, Q y → y ≠ cobjC.enc o) :
    OptRel Q ((FObjs.putObj cobjC o a).map fun x => (x.1, x.2.view))
      ((FObjs.putObj cobjC o b).map fun x => (x.1, x.2.view)) :=
  fput_rel r _ (cobj_enc_ne o) hq

/-- `mochi snapshot` on the head of related states: the same actions. -/
theorem CkRel.doSnap {A B : FState} (R : CkRel A B) (I : B.Inv) :
    (∃ e, A.doSnapshot W none ag it rd = .error e ∧ B.doSnapshot W none ag it rd = .error e) ∨
    (∃ A' B' acts, A.doSnapshot W none ag it rd = .ok (A', acts) ∧ B.doSnapshot W none ag it rd = .ok (B', acts) ∧
      CkRel A' B') := by
  have ho : A.headView.snapshot W A.nextChange A.frontier ⟨ag, it⟩ A.nextId rd =
      B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd := by
    rw [R.nextChange, R.frontier, R.nextId]; exact R.headView.snapshot W _ _ _ _ _
  have hq : ∀ y, QC (fun c => B.changes.contains c) y →
      y ≠ cobjC.enc (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) := by
    rintro y ⟨o', h1, h2⟩ rfl
    rw [cobjC.decode_encode] at h1
    cases h1
    exact absurd (I.chg_lt h2) (Nat.lt_irrefl _)
  have hp : OptRel (QC fun c => B.changes.contains c)
      ((FObjs.putObj cobjC (A.headView.snapshot W A.nextChange A.frontier ⟨ag, it⟩ A.nextId rd) A.objs).map
        fun x => (x.1, x.2.view))
      ((FObjs.putObj cobjC (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) B.objs).map
        fun x => (x.1, x.2.view)) := by
    rw [ho]; exact putObj_rel R.objs _ hq
  revert hp
  cases hpB : FObjs.putObj cobjC (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) B.objs with
  | none =>
    cases hpA : FObjs.putObj cobjC (A.headView.snapshot W A.nextChange A.frontier ⟨ag, it⟩ A.nextId rd) A.objs with
    | none => intro _; exact .inl ⟨_, fdoSnap_none_col W ag it rd A hpA, fdoSnap_none_col W ag it rd B hpB⟩
    | some _ => intro hp; exact (hp : False).elim
  | some q =>
    obtain ⟨h, Y⟩ := q
    cases hpA : FObjs.putObj cobjC (A.headView.snapshot W A.nextChange A.frontier ⟨ag, it⟩ A.nextId rd) A.objs with
    | none => intro hp; exact (hp : False).elim
    | some q' =>
      obtain ⟨h', X⟩ := q'
      intro hp
      obtain ⟨rfl, hXY⟩ : h' = h ∧ ORel (QC fun c => B.changes.contains c) X.view.objs Y.view.objs := hp
      cases hsB : B.submit (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) with
      | none =>
        have hsA := R.submit_none hsB
        rw [← ho] at hsA
        exact .inl ⟨_, doSnap_sub_none W ag it A hpA hsA, doSnap_sub_none W ag it B hpB hsB⟩
      | some sB =>
        obtain ⟨sA, hsA, R1⟩ := R.submit hsB
        rw [← ho] at hsA
        cases hlB : sB.land B.nextChange with
        | none =>
          have hlA := R1.land_none hlB
          rw [← R.nextChange] at hlA
          exact .inl ⟨_, doSnap_land_none W ag it A hpA hsA hlA, doSnap_land_none W ag it B hpB hsB hlB⟩
        | some tB =>
          obtain ⟨tA, hlA, R2⟩ := R1.land hlB
          rw [← R.nextChange] at hlA
          refine .inr ⟨_, _, _, fdoSnap_none W ag it rd A hpA hsA hlA,
            (fdoSnap_none W ag it rd B hpB hsB hlB).trans (by rw [ho, R.nextChange]), ?_⟩
          · refine (R2.with_objs X Y (hXY.imp fun y ⟨o', h1, h2⟩ => ⟨o', h1, ?_⟩)).with_log _ _
            have e1 := submit_facts hsB
            obtain ⟨_, _, _, _, rfl⟩ := land_facts hlB
            simp only at h2 ⊢
            rw [e1.changes, Std.HashMap.contains_insert, h2, Bool.or_true]

theorem CkRel.doSnapM {A B : FState} (R : CkRel A B) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (I : B.Inv) :
    (∃ e, A.doSnapshotFolded W none ag it rd ms = .error e ∧ B.doSnapshotFolded W none ag it rd ms = .error e) ∨
    (∃ A' B' acts, A.doSnapshotFolded W none ag it rd ms = .ok (A', acts) ∧ B.doSnapshotFolded W none ag it rd ms = .ok (B', acts) ∧
      CkRel A' B') := by
  have ho : A.headView.snapshotM W A.nextChange A.frontier ⟨ag, it⟩ A.nextId rd ms =
      B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms := by
    rw [R.nextChange, R.frontier, R.nextId]; exact R.headView.snapshotM W _ _ _ _ _ _
  have hq : ∀ y, QC (fun c => B.changes.contains c) y →
      y ≠ cobjC.enc (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) := by
    rintro y ⟨o', h1, h2⟩ rfl
    rw [cobjC.decode_encode] at h1
    cases h1
    exact absurd (I.chg_lt h2) (Nat.lt_irrefl _)
  have hp : OptRel (QC fun c => B.changes.contains c)
      ((FObjs.putObj cobjC (A.headView.snapshotM W A.nextChange A.frontier ⟨ag, it⟩ A.nextId rd ms) A.objs).map
        fun x => (x.1, x.2.view))
      ((FObjs.putObj cobjC (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) B.objs).map
        fun x => (x.1, x.2.view)) := by
    rw [ho]; exact putObj_rel R.objs _ hq
  revert hp
  cases hpB : FObjs.putObj cobjC (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) B.objs with
  | none =>
    cases hpA : FObjs.putObj cobjC (A.headView.snapshotM W A.nextChange A.frontier ⟨ag, it⟩ A.nextId rd ms) A.objs with
    | none => intro _; exact .inl ⟨_, fdoSnapM_none_col W ag it rd A ms hpA, fdoSnapM_none_col W ag it rd B ms hpB⟩
    | some _ => intro hp; exact (hp : False).elim
  | some q =>
    obtain ⟨h, Y⟩ := q
    cases hpA : FObjs.putObj cobjC (A.headView.snapshotM W A.nextChange A.frontier ⟨ag, it⟩ A.nextId rd ms) A.objs with
    | none => intro hp; exact (hp : False).elim
    | some q' =>
      obtain ⟨h', X⟩ := q'
      intro hp
      obtain ⟨rfl, hXY⟩ : h' = h ∧ ORel (QC fun c => B.changes.contains c) X.view.objs Y.view.objs := hp
      cases hsB : B.submit (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) with
      | none =>
        have hsA := R.submit_none hsB
        rw [← ho] at hsA
        exact .inl ⟨_, doSnapM_sub_none W ag it A ms hpA hsA, doSnapM_sub_none W ag it B ms hpB hsB⟩
      | some sB =>
        obtain ⟨sA, hsA, R1⟩ := R.submit hsB
        rw [← ho] at hsA
        cases hlB : sB.land B.nextChange with
        | none =>
          have hlA := R1.land_none hlB
          rw [← R.nextChange] at hlA
          exact .inl ⟨_, doSnapM_land_none W ag it A ms hpA hsA hlA, doSnapM_land_none W ag it B ms hpB hsB hlB⟩
        | some tB =>
          obtain ⟨tA, hlA, R2⟩ := R1.land hlB
          rw [← R.nextChange] at hlA
          refine .inr ⟨_, _, _, fdoSnapM_none W ag it rd A ms hpA hsA hlA,
            (fdoSnapM_none W ag it rd B ms hpB hsB hlB).trans (by rw [ho, R.nextChange]), ?_⟩
          · refine (R2.with_objs X Y (hXY.imp fun y ⟨o', h1, h2⟩ => ⟨o', h1, ?_⟩)).with_log _ _
            have e1 := submit_facts hsB
            obtain ⟨_, _, _, _, rfl⟩ := land_facts hlB
            simp only at h2 ⊢
            rw [e1.changes, Std.HashMap.contains_insert, h2, Bool.or_true]

end

end FState

end Mochi.Impl.Fast
