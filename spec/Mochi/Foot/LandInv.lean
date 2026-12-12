import Mochi.Foot.LandState
import Mochi.Foot.LandFresh
import Mochi.Impl.Fast.Proof.StoreStable

/-! Invariant preservation needed by the footprint reply, without a ghost
reference-store run. The old `Inv` and the loader's shape property suffice. -/
namespace Mochi.Foot.LandInv
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Impl.Fast.FState

theorem merge_props {s : FState} (I : s.Inv) (p : Path) : ∀ ds,
    s.FOK p (s.mergeSnaps p ds) ∧
    ∀ x, x ∈ frcIds p (s.mergeSnaps p ds) ↔ ∃ d ∈ ds, x ∈ frcIds p (s.snapAt d p)
  | [] => ⟨fok_empty s p, fun x => by
      cases p <;> simp [FState.mergeSnaps, frcIds, FRC.empty, FRC.treeOps, FRC.asLines, FL.empty, FL.ops]⟩
  | [d] => ⟨I.snap_fok d p, fun x => by simp [FState.mergeSnaps]⟩
  | d :: e :: ds => by
    obtain ⟨hm, hi⟩ := merge_props I p (e :: ds)
    obtain ⟨_, hj, hid⟩ := I.join (I.snap_fok d p) hm
    refine ⟨hj, fun x => ?_⟩
    change x ∈ frcIds p (FRC.join s.env p (s.snapAt d p) (s.mergeSnaps p (e :: ds))) ↔ _
    rw [hid, hi]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨j, hj, hx⟩)
      · exact ⟨d, .inl rfl, h⟩
      · exact ⟨j, .inr hj, hx⟩
    · rintro ⟨j, rfl | hj, hx⟩
      · exact .inl hx
      · exact .inr ⟨j, hj, hx⟩

theorem landMap_props {s : FState} (I : s.Inv) (S : s.Shape) {i : Nat} {o : CObj}
    (hc : s.changes[i]? = some o) (p : Path) :
    s.FOK p ((s.landMap i o.deps).get p) ∧
    ∀ x, x ∈ frcIds p ((s.landMap i o.deps).get p) ↔
      (∃ d ∈ o.deps, x ∈ frcIds p (s.snapAt d p)) ∨ x ∈ s.idsAt i p := by
  rw [Mochi.Foot.landMap_at s S]
  obtain ⟨hm, hids⟩ := merge_props I p o.deps
  obtain ⟨_, ha, hi⟩ := I.applyOwn_any hc p hm
  exact ⟨ha, fun x => by rw [hi, hids]⟩

theorem landHead_props {s : FState} (I : s.Inv) (S : s.Shape) {i : Nat} {o : CObj}
    (hc : s.changes[i]? = some o) (p : Path) :
    s.FOK p ((s.landHead i o.deps (s.landMap i o.deps)).1.get p) ∧
    ∀ x, x ∈ frcIds p ((s.landHead i o.deps (s.landMap i o.deps)).1.get p) ↔
      x ∈ frcIds p (s.head.get p) ∨ x ∈ s.idsAt i p := by
  have viaApply : s.FOK p ((s.headApply i).get p) ∧
      ∀ x, x ∈ frcIds p ((s.headApply i).get p) ↔
        x ∈ frcIds p (s.head.get p) ∨ x ∈ s.idsAt i p := by
    rw [headApply_get]
    split
    · exact (I.applyOwn_any hc p (I.head_fok p)).2
    · next hw =>
      refine ⟨I.head_fok p, fun x => ?_⟩
      rw [I.idsAt_nil_of hc hw]
      simp
  obtain ⟨hm, hids⟩ := landMap_props I S hc p
  rcases landHead_cases s i o.deps (s.landMap i o.deps) with ⟨he, ⟨d, hd, hh⟩ | ⟨hd, hmain⟩⟩ | he
  · rw [he]
    refine ⟨hm, fun x => ?_⟩
    have hh' := (I.headIs d hh).2 p
    rw [hids, hd, hh']
    simp
  · rw [he]
    have hempty : s.main.toList = [] := by
      simpa [Array.isEmpty_iff, Array.toList_eq_nil_iff] using hmain
    have hno (x : Nat) : x ∉ frcIds p (s.head.get p) := by
      intro hx
      obtain ⟨j, hj, _⟩ := (I.headIds p x).1 hx
      rw [hempty] at hj
      cases hj
    refine ⟨hm, fun x => ?_⟩
    rw [hids, hd]
    simp [hno x]
  · rw [he]
    exact viaApply


/-- The loader's shape property and the existing invariant are enough for
landing to preserve Inv; no reference-store execution is assumed. -/
theorem land_inv {st st' : FState} (I : st.Inv) (S : st.Shape)
    {i : ChangeId} (h : st.land i = some st') : st'.Inv := by
  obtain ⟨o, hc, hni, hdeps, rfl⟩ := land_facts h
  clear h
  have hni' : i ∉ st.main.toList := fun h => by rw [(I.mainSet i).2 h] at hni; cases hni
  have hdm : ∀ d ∈ o.deps, d ∈ st.main.toList := fun d hd => (I.mainSet d).1 (hdeps d hd)
  have hmain' : (st.main.push i).toList = st.main.toList ++ [i] := Array.toList_push
  have hmemM : ∀ c, c ∈ (st.main.push i).toList ↔ c ∈ st.main.toList ∨ c = i := by
    intro c; rw [hmain']; simp
  refine {
    ordNodup := I.ordNodup, ordMem := I.ordMem, chgId := I.chgId, treeIds := I.treeIds,
    lineIds := I.lineIds, treeOps := I.treeOps, lineKeys := I.lineKeys, ancReg := I.ancReg,
    ancNone := I.ancNone, ancIrr := I.ancIrr, ancEq := I.ancEq, envWF := I.envWF, opsReg := I.opsReg,
    opsChg := I.opsChg, idsNodup := I.idsNodup, nextId := I.nextId, nextChange := I.nextChange,
    mainNodup := ?_, mainSet := ?_, mainReg := ?_, mainDeps := ?_, mainAnc := ?_, cover := ?_,
    snapKeys := ?_, headIds := ?_, snapIds := ?_, headTree := ?_, snapTree := ?_,
    headOK := ?_, snapOK := ?_, headIs := ?_ }
  · show (st.main.push i).toList.Nodup
    rw [hmain']
    exact List.nodup_append.2 ⟨I.mainNodup, by simp, fun a ha b hb => by
      simp at hb; subst hb; exact fun e => hni' (e ▸ ha)⟩
  · intro c
    show (st.mainSet.insert i).contains c = true ↔ c ∈ (st.main.push i).toList
    rw [Std.HashSet.contains_insert, hmemM, Bool.or_eq_true, beq_iff_eq, I.mainSet]
    exact ⟨fun h => h.elim (fun h => .inr h.symm) .inl, fun h => h.elim .inr (fun h => .inl h.symm)⟩
  · intro c hc'
    rcases (hmemM c).1 hc' with hc' | rfl
    · exact I.mainReg c hc'
    · exact I.contains_of hc
  · intro c hc' oc hoc d hd
    show d ∈ (st.main.push i).toList
    rw [hmemM]
    rcases (hmemM c).1 hc' with hc' | rfl
    · exact .inl (I.mainDeps c hc' oc hoc d hd)
    · rw [hc] at hoc; cases hoc; exact .inl (hdm d hd)
  · intro c hc' a ha
    show a ∈ (st.main.push i).toList
    rw [hmemM]
    rcases (hmemM c).1 hc' with hc' | rfl
    · exact .inl (I.mainAnc c hc' a ha)
    · obtain ⟨d, hd, rfl | ha⟩ := (I.ancEq c o hc a).1 ha
      · exact .inl (hdm a hd)
      · exact .inl (I.mainAnc d (hdm d hd) a ha)
  · -- the frontier after landing
    have hfi : i ∈ ({ st with
        main := st.main.push i
        mainSet := st.mainSet.insert i
        snaps := st.snaps.insert i (st.landMap i o.deps)
        head := (st.landHead i o.deps (st.landMap i o.deps)).1
        headIs := (st.landHead i o.deps (st.landMap i o.deps)).2 } : FState).frontier := by
      rw [FState.mem_frontier]
      refine ⟨(hmemM i).2 (.inr rfl), fun j hj oj hoj hij => ?_⟩
      rcases (hmemM j).1 hj with hj | rfl
      · exact hni' (I.mainDeps j hj oj hoj i hij)
      · rw [hc] at hoj; cases hoj
        exact I.ancIrr j ((I.ancEq j o hc j).2 ⟨j, hij, .inl rfl⟩)
    intro c hc'
    rcases (hmemM c).1 hc' with hc' | rfl
    · obtain ⟨f, hf, hcf⟩ := I.cover c hc'
      have hfm := (FState.mem_frontier st f).1 hf
      by_cases hfd : f ∈ o.deps
      · refine ⟨i, hfi, .inr ?_⟩
        show c ∈ st.env.anc.getD i {}
        rw [I.ancEq i o hc]
        rcases hcf with rfl | hcf
        · exact ⟨c, hfd, .inl rfl⟩
        · exact ⟨f, hfd, .inr hcf⟩
      · refine ⟨f, ?_, hcf⟩
        rw [FState.mem_frontier]
        refine ⟨(hmemM f).2 (.inl hfm.1), fun j hj oj hoj => ?_⟩
        rcases (hmemM j).1 hj with hj | rfl
        · exact hfm.2 j hj oj hoj
        · rw [hc] at hoj; cases hoj; exact hfd
    · exact ⟨c, hfi, .inl rfl⟩
  · intro j hj
    show j ∈ (st.main.push i).toList
    rw [hmemM]
    change (st.snaps.insert i (st.landMap i o.deps)).contains j = true at hj
    rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at hj
    rcases hj with rfl | hj
    · exact .inr rfl
    · exact .inl (I.snapKeys j hj)
  · intro p x
    change x ∈ frcIds p ((st.landHead i o.deps (st.landMap i o.deps)).1.get p) ↔
      ∃ c ∈ (st.main.push i).toList, x ∈ st.idsAt c p
    rw [(landHead_props I S hc p).2, I.headIds]
    simp only [hmemM]
    constructor
    · rintro (⟨c, hc', h⟩ | h)
      · exact ⟨c, .inl hc', h⟩
      · exact ⟨i, .inr rfl, h⟩
    · rintro ⟨c, hc' | rfl, h⟩
      · exact .inl ⟨c, hc', h⟩
      · exact .inr h
  · intro j hj p x
    change x ∈ frcIds p (((st.snaps.insert i (st.landMap i o.deps)).getD j {}).get p) ↔
      ∃ c, (c = j ∨ c ∈ st.env.anc.getD j {}) ∧ x ∈ st.idsAt c p
    rw [snapAt_insert]
    split
    · next hij =>
      subst hij
      rw [(landMap_props I S hc p).2]
      constructor
      · rintro (⟨d, hd, h⟩ | h)
        · obtain ⟨c, hcd, hxc⟩ := (I.snapIds d (hdm d hd) p x).1 h
          refine ⟨c, .inr ((I.ancEq i o hc c).2 ⟨d, hd, hcd⟩), hxc⟩
        · exact ⟨i, .inl rfl, h⟩
      · rintro ⟨c, rfl | hca, h⟩
        · exact .inr h
        · obtain ⟨d, hd, hcd⟩ := (I.ancEq i o hc c).1 hca
          exact .inl ⟨d, hd, (I.snapIds d (hdm d hd) p x).2 ⟨c, hcd, h⟩⟩
    · next hij =>
      have hj' : j ∈ st.main.toList := by
        rcases (hmemM j).1 hj with h | h
        · exact h
        · exact absurd h.symm hij
      exact I.snapIds j hj' p x
  · exact (landHead_props I S hc []).1.2
  · intro j x hx
    change x ∈ (((st.snaps.insert i (st.landMap i o.deps)).getD j {}).get []).treeOps.toList at hx
    rw [snapAt_insert] at hx
    split at hx
    · exact (landMap_props I S hc []).1.2 x hx
    · exact I.snapTree j x hx
  · intro p; exact (landHead_props I S hc p).1.1
  · intro j p
    change SnapOK st.env p (((st.snaps.insert i (st.landMap i o.deps)).getD j {}).get p)
    rw [snapAt_insert]
    split
    · exact (landMap_props I S hc p).1.1
    · exact I.snapOK j p
  · intro h hh
    obtain ⟨rfl, hm⟩ := I.landHead_is hh
    refine ⟨(hmemM h).2 (.inr rfl), fun p => ?_⟩
    change (st.landHead h o.deps (st.landMap h o.deps)).1.get p =
      ((st.snaps.insert h (st.landMap h o.deps)).getD h {}).get p
    rw [snapAt_insert, if_pos rfl, hm]

/-- Fresh ids supplied by the existing byte-array snapshot suffice to
preserve the state invariant when its change is submitted. -/
theorem snapshot_submit_inv {s t : FState} (I : s.Inv)
    (objs : FObjs) (v : FView) (W : WorkspaceB) (ds : List ChangeId)
    (info : Meta) (rd : List (List String))
    (hd : ∀ d ∈ ds, s.changes.contains d = true)
    (hs : ({ s with objs } : FState).submit
      (v.snapshotB W s.nextChange ds info s.nextId rd) = some t) : t.Inv := by
  have hf := LandFresh.snapshotB_ids v W s.nextChange ds info s.nextId rd
  exact submit_inv (I.with_ol objs s.log) (submit_facts hs) hf.1 hf.2 hd

/-- The invariant after a snapshot and its successful landing, using the
loader's shape property rather than a reference-store witness. -/
theorem snapshot_land_inv {ob lb : ByteArray} {s t u : FState}
    (hl : FState.loadB ob lb = .ok s) (I : s.Inv)
    (objs : FObjs) (v : FView) (W : WorkspaceB) (ds : List ChangeId)
    (info : Meta) (rd : List (List String))
    (hd : ∀ d ∈ ds, s.changes.contains d = true)
    (hs : ({ s with objs } : FState).submit
      (v.snapshotB W s.nextChange ds info s.nextId rd) = some t)
    (hland : t.land s.nextChange = some u) : u.Inv := by
  exact land_inv (snapshot_submit_inv I objs v W ds info rd hd hs)
    (((LandState.load_shape hl).with_ol objs s.log).submit hs) hland

end Mochi.Foot.LandInv
