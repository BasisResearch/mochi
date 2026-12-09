import Mochi.Hot.ReplyHot

/-!
# C27: the landing report from the loaded state is the engine's, as a value

`reportDataF_eq`: on a store built by `mochi` commands, `reportDataF` returns
exactly what `reportData` (the replay) returns. The replay succeeds there
(`landReport_isOk`); its stale witnesses are `staleBy` on both sides; its
conflicted paths are a filter of the same `keys c` by equivalent tests; its
flags have the same shape (`land_flags_shape`, `State.flags`) and the same
members (`FlagsOK`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Indexed Mochi.Impl.Fast Mochi.Impl.Cli

theorem land_flags_shape {B : Backend R} {g : Gate R} (G : CGate B g) {s s' : IState B} {i : ChangeId}
    {e : Option Nat} (h : s.land G i e = .ok s') :
    ∃ a b, (s'.log[s'.version - 1]?).map (·.op) = some (.land i (State.flags a b)) := by
  unfold IState.land IState.landC at h
  cases hcas : IState.casOk s.version e
  · simp [hcas] at h
  simp only [hcas, Bool.not_true, Bool.false_eq_true, ite_false, val_bind, val_op] at h
  split at h
  · simp at h
  · rename_i c hc
    simp only [val_bind, val_op] at h
    by_cases h1 : s.mainSet.contains i = true
    · simp [h1] at h
    simp only [h1, Bool.false_eq_true, ite_false, val_bind] at h
    cases hm : (IState.firstMissing s.mainSet c.deps).val with
    | some d => simp [hm] at h
    | none =>
      simp only [hm, val_bind, val_op] at h
      by_cases h2 : G.check s.content (B.add s.content c) = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ite_false, val_bind, val_op, val_pure,
          Except.ok.injEq] at h
        subst h
        exact ⟨_, _, by simp; rfl⟩
      · simp [h2] at h

theorem lastFlags_shape {s s' : IS} {i : ChangeId} (h : s.land gate i none = .ok s') :
    ∃ a b, lastFlags s' = State.flags a b := by
  obtain ⟨a, b, hab⟩ := land_flags_shape gate h
  refine ⟨a, b, ?_⟩
  unfold lastFlags
  cases he : s'.log[s'.version - 1]? with
  | none => rw [he] at hab; cases hab
  | some e =>
    rw [he] at hab
    simp only [Option.map_some, Option.some.injEq] at hab
    simp only [hab]

theorem flagList_eq_flags {r : Mochi.Repo R} {c : Change R} {a b a' b' : Bool}
    (h : FlagsOK r c (flagList a b)) (h' : FlagsOK r c (State.flags a' b')) : flagList a b = State.flags a' b' := by
  have hs := h.stale.trans h'.stale.symm
  have hc := h.conflicted.trans h'.conflicted.symm
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [flagList, State.flags]

/-- **The report from the loaded state is the replay's report**, on a store
built by `mochi` commands. -/
theorem reportDataOnF_eq_On {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    (cid : ChangeId) : reportDataOnF st cid = reportDataOn st cid := by
  obtain ⟨cs, hlr, hb, -, -, hS, hMcs⟩ := storeOf_twin h hl
  obtain ⟨hiB, hoB⟩ := built_inv hb
  have hrepo : cs.store.repo = (⟨storeOf st, mainOf st⟩ : Mochi.Repo R) := by rw [hS, hMcs]
  rw [hrepo] at hiB hoB
  by_cases hnl : ¬ (mainOf st).getLast? = some cid
  · unfold reportDataOnF reportDataOn; simp only [hnl, ne_eq, not_false_eq_true, ↓reduceIte]
  have hlast : (mainOf st).getLast? = some cid := Classical.byContradiction hnl
  cases hc : changeOf st cid with
  | none =>
    unfold reportDataOnF reportDataOn
    rw [changeOf_eq] at hc
    simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte, hc, changeOf_eq]
  | some c =>
  have hcf := hc
  rw [changeOf_eq] at hcf
  have hid : c.id = cid := by simpa using List.find?_some hcf
  have hcS : c ∈ storeOf st := List.mem_of_find?_eq_some hcf
  let M' := (mainOf st).dropLast
  have hmain : mainOf st = M' ++ [c.id] := by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hlast; rw [hid]; simp [M', hys]
  have hnd : (M' ++ [c.id]).Nodup := hmain ▸ hiB.main
  have hM'nd : M'.Nodup := (List.nodup_append.1 hnd).1
  have hcM : c.id ∉ M' := fun hm => (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
  obtain ⟨s, s', hs, hland⟩ := Generic.replay_land_isOk repoB (storeOf st) M' c hiB.ids hM'nd
    (fun x hx => hiB.mainIn x (by rw [hmain]; exact List.mem_append_left _ hx))
    (fun k hk d hd he e he' => by
      have hk' : k < (mainOf st).length := by rw [hmain]; simp; omega
      have hmk : (mainOf st)[k] = d.id := by
        rw [List.getElem_of_eq hmain hk', List.getElem_append_left hk]; exact he.symm
      have := hoB d hd k hk' hmk e he'
      rwa [hmain, List.take_append_of_le_length (Nat.le_of_lt hk)] at this)
    hcS hcM
    (fun e he => by
      have hk : M'.length < (mainOf st).length := by rw [hmain]; simp
      have hmk : (mainOf st)[M'.length] = c.id := by rw [List.getElem_of_eq hmain hk]; simp
      have := hoB c hcS _ hk hmk e he
      rwa [hmain, List.take_left] at this)
  have hs' : replay (storeOf st) M' = .ok s := by rw [← hs]; exact replay_eq_generic _ _
  have hLR : landReport (storeOf st) M' c = .ok (s', ⟨lastFlags s', staleBy (storeOf st) M' c, conflictsOf s'.content c⟩) := by
    unfold landReport; rw [hs']; dsimp only; rw [show gate = Generic.gateT repoB from rfl, hland]
  -- the fast side's report and its spec
  have hF : reportDataF d.objs d.log cid = .ok (st, c, ⟨flagList
      (!(staleByF (Forge.Thin.storeOfT st) M' (Forge.Thin.thin c)).isEmpty)
      (!((keys c).filter fun p => !headClean st p).isEmpty),
      staleByF (Forge.Thin.storeOfT st) M' (Forge.Thin.thin c), (keys c).filter fun p => !headClean st p⟩) := by
    unfold reportDataF; rw [hl]; dsimp only; unfold reportDataOnF
    simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte, hc]
    rfl
  obtain ⟨-, cs', hlr', -, -, hFok, hFsb, hFcf⟩ := reportDataF_spec h hF
  have hcs : cs' = cs := by rw [hlr] at hlr'; exact (Except.ok.inj hlr').symm
  subst hcs
  rw [hrepo] at hFok hFsb hFcf
  unfold reportDataOnF reportDataOn
  simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte, hc]
  rw [← changeOf_eq, hc]
  dsimp only
  rw [hLR]
  obtain ⟨a, b, hab⟩ := lastFlags_shape (i := c.id) (s := s) (by rw [show gate = Generic.gateT repoB from rfl]; exact hland)
  have hEok := landReport_flags hcS hLR
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and]
  congr 1
  · show flagList _ _ = lastFlags s'
    rw [hab]; rw [hab] at hEok; exact flagList_eq_flags hFok hEok
  · show (keys c).filter (fun p => !headClean st p) = conflictsOf s'.content c
    unfold conflictsOf
    apply List.filter_congr
    intro p hp
    have e1 := hFcf p
    have e2 := mem_reportConflicts hLR (p := p)
    simp only [conflictsOf, List.mem_filter, hp, true_and] at e2
    rw [← hmain] at e2
    apply Bool.eq_iff_iff.2
    rw [e2, ← e1]
    simp [List.mem_filter, hp]

end Mochi.Impl.Agent
