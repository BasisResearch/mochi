import Mochi.Hot.Flags

/-!
# C27-M (b): a landing's flags do not change as the store grows

The daemon keeps the flags table of an earlier snapshot and extends it
(`Hot/Flags.lean`). That table was made on the store as it was then; the store
has grown since, by changes with fresh ids. `flagTab_append`: on a store whose
ids are unique and whose dependencies are present, adding changes does not
change any landing's row. Spec level first: the landed changes, the content
and the causal past of a stored change are the same (`landed_append`,
`inPast_append_iff`), so `Stale` and `Conflicted` are, and so `FlagsOK`
(`flagsOK_append_iff`); then the engine's flags, which `FlagsOK` determines.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Indexed Mochi.Impl.Cli

section Spec

variable {S T : List (Change R)}

theorem landed_append {N : List ChangeId} (hT : ∀ t ∈ T, t.id ∉ N) :
    (⟨S ++ T, N⟩ : Repo R).landed = (⟨S, N⟩ : Repo R).landed := by
  unfold Repo.landed
  have : T.filter (fun c => decide (c.id ∈ N)) = [] :=
    List.filter_eq_nil_iff.2 (fun t ht => by simpa using hT t ht)
  rw [List.filter_append, this, List.append_nil]

theorem inPast_append_left {a b : ChangeId} (h : InPast S a b) : InPast (S ++ T) a b := by
  induction h with
  | dep hc hd => exact .dep (List.mem_append_left _ hc) hd
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem inPast_append_right (hids : ((S ++ T).map (·.id)).Nodup)
    (hcl : ∀ c ∈ S, ∀ d ∈ c.deps, ∃ c' ∈ S, c'.id = d) {a b : ChangeId} (h : InPast (S ++ T) a b) :
    (∃ x ∈ S, x.id = a) → InPast S a b ∧ ∃ x ∈ S, x.id = b := by
  induction h with
  | @dep c d hc hd =>
    intro ⟨x, hx, hxa⟩
    have hcS : c ∈ S := by
      rcases List.mem_append.1 hc with hc | hc
      · exact hc
      · exfalso
        rw [List.map_append] at hids
        exact (List.nodup_append.1 hids).2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hc) hxa
    exact ⟨.dep hcS hd, hcl c hcS d hd⟩
  | trans _ _ ih₁ ih₂ =>
    intro ha
    obtain ⟨h₁, hb⟩ := ih₁ ha
    obtain ⟨h₂, hd⟩ := ih₂ hb
    exact ⟨.trans h₁ h₂, hd⟩

theorem inPast_append_iff (hids : ((S ++ T).map (·.id)).Nodup)
    (hcl : ∀ c ∈ S, ∀ d ∈ c.deps, ∃ c' ∈ S, c'.id = d) {c : Change R} (hc : c ∈ S) (b : ChangeId) :
    InPast (S ++ T) c.id b ↔ InPast S c.id b :=
  ⟨fun h => (inPast_append_right hids hcl h ⟨c, hc, rfl⟩).1, inPast_append_left⟩

theorem fresh_append (hids : ((S ++ T).map (·.id)).Nodup) {N : List ChangeId}
    (hin : ∀ x ∈ N, ∃ c ∈ S, c.id = x) : ∀ t ∈ T, t.id ∉ N := by
  intro t ht hN
  obtain ⟨c, hc, hcx⟩ := hin _ hN
  rw [List.map_append] at hids
  exact (List.nodup_append.1 hids).2.2 _ (List.mem_map_of_mem hc) _ (List.mem_map_of_mem ht) hcx

theorem stale_append_iff (hids : ((S ++ T).map (·.id)).Nodup)
    (hcl : ∀ c ∈ S, ∀ d ∈ c.deps, ∃ c' ∈ S, c'.id = d) {N : List ChangeId}
    (hin : ∀ x ∈ N, ∃ c ∈ S, c.id = x) {c : Change R} (hc : c ∈ S) :
    Stale (⟨S ++ T, N⟩ : Repo R) c ↔ Stale (⟨S, N⟩ : Repo R) c := by
  unfold Stale
  rw [landed_append (fresh_append hids hin)]
  simp only [inPast_append_iff hids hcl hc]

theorem conflicted_append_iff (hids : ((S ++ T).map (·.id)).Nodup) {N : List ChangeId}
    (hin : ∀ x ∈ N, ∃ c ∈ S, c.id = x) {c : Change R} (hc : c ∈ S) :
    Conflicted (⟨S ++ T, N⟩ : Repo R) c ↔ Conflicted (⟨S, N⟩ : Repo R) c := by
  have hin' : ∀ x ∈ N ++ [c.id], ∃ c' ∈ S, c'.id = x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hin x hx
    · exact ⟨c, hc, (List.mem_singleton.1 hx).symm⟩
  unfold Conflicted Repo.content
  simp only
  rw [show (⟨S ++ T, N ++ [c.id]⟩ : Repo R).landed = (⟨S, N ++ [c.id]⟩ : Repo R).landed from
    landed_append (fresh_append hids hin')]

theorem flagsOK_append_iff (hids : ((S ++ T).map (·.id)).Nodup)
    (hcl : ∀ c ∈ S, ∀ d ∈ c.deps, ∃ c' ∈ S, c'.id = d) {N : List ChangeId}
    (hin : ∀ x ∈ N, ∃ c ∈ S, c.id = x) {c : Change R} (hc : c ∈ S) (fs : List Flag) :
    FlagsOK (⟨S ++ T, N⟩ : Repo R) c fs ↔ FlagsOK (⟨S, N⟩ : Repo R) c fs := by
  have e1 := stale_append_iff hids hcl hin hc
  have e2 := conflicted_append_iff hids hin hc
  constructor
  · intro h; exact ⟨h.stale.trans e1, h.conflicted.trans e2, h.clean.trans (by rw [e1, e2])⟩
  · intro h; exact ⟨h.stale.trans e1.symm, h.conflicted.trans e2.symm, h.clean.trans (by rw [e1, e2])⟩

end Spec

theorem state_flags_eq {r : Mochi.Repo R} {c : Change R} {a b a' b' : Bool}
    (h : FlagsOK r c (State.flags a b)) (h' : FlagsOK r c (State.flags a' b')) :
    State.flags a b = State.flags a' b' := by
  have hs := h.stale.trans h'.stale.symm
  have hc := h.conflicted.trans h'.conflicted.symm
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [State.flags]

/-- A landing's flags, as `stepFlags` computes them, are `FlagsOK` and of the engine's shape. -/
theorem stepFlags_ok {X : List (Change R)} {M : List ChangeId} {k : Nat} (hk : k < M.length)
    (hids : (X.map (·.id)).Nodup) (hM : M.Nodup) (hin : ∀ x ∈ M, ∃ c ∈ X, c.id = x)
    (hord : ∀ j (hj : j < M.length), ∀ c ∈ X, c.id = M[j] → ∀ d ∈ c.deps, d ∈ M.take j)
    {c : Change R} (hc : c ∈ X) (hcid : c.id = M[k]) :
    FlagsOK (⟨X, M.take k⟩ : Repo R) c (stepFlags X M k) ∧ ∃ a b, stepFlags X M k = State.flags a b := by
  have hsplit : M.take (k + 1) = M.take k ++ [c.id] := by
    rw [hcid]; exact List.take_succ_eq_append_getElem hk
  have hnd : (M.take (k + 1)).Nodup := (List.take_sublist _ _).nodup hM
  have hM' : (M.take k).Nodup := (List.take_sublist _ _).nodup hM
  have hcM : c.id ∉ M.take k := by
    rw [hsplit] at hnd
    exact fun hm => (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
  have hin' : ∀ x ∈ M.take k, ∃ c ∈ X, c.id = x := fun x hx => hin x (List.mem_of_mem_take hx)
  have hord' : ∀ j (hj : j < (M.take k).length), ∀ c ∈ X, c.id = (M.take k)[j] → ∀ d ∈ c.deps,
      d ∈ (M.take k).take j := by
    intro j hj c' hc' hid d hd
    have hj' : j < M.length := by simp at hj; omega
    have := hord j hj' c' hc' (by rw [hid]; simp) d hd
    rwa [List.take_take, Nat.min_eq_left (by simp at hj; omega)]
  have hcd : ∀ d ∈ c.deps, d ∈ M.take k := fun d hd => hord k hk c hc hcid d hd
  obtain ⟨s, s', hs, hl⟩ := Generic.replay_land_isOk repoB X (M.take k) c hids hM' hin' hord' hc hcM hcd
  have hs' : replay X (M.take k) = .ok s := by rw [replay_eq_generic]; exact hs
  have hl' : s.land gate c.id none = .ok s' := hl
  have hstep : stepFlags X M k = lastFlags s' := by
    unfold stepFlags
    rw [hsplit, replay_snoc, hs']
    exact congrArg (fun r => match r with | .ok s => lastFlags s | .error _ => []) hl' |>.trans rfl
  have hLR : landReport X (M.take k) c =
      .ok (s', ⟨lastFlags s', staleBy X (M.take k) c, conflictsOf s'.content c⟩) := by
    unfold landReport; rw [hs']; dsimp only; rw [hl']
  rw [hstep]
  exact ⟨landReport_flags hc hLR, lastFlags_shape hl'⟩

/-- **A landing's flags do not change when changes are added to the store.** -/
theorem stepFlags_append {S T : List (Change R)} {M : List ChangeId} {k : Nat} (hk : k < M.length)
    (hids : ((S ++ T).map (·.id)).Nodup) (hcl : ∀ c ∈ S, ∀ d ∈ c.deps, ∃ c' ∈ S, c'.id = d)
    (hM : M.Nodup) (hin : ∀ x ∈ M, ∃ c ∈ S, c.id = x)
    (hord : ∀ j (hj : j < M.length), ∀ c ∈ S, c.id = M[j] → ∀ d ∈ c.deps, d ∈ M.take j) :
    stepFlags (S ++ T) M k = stepFlags S M k := by
  obtain ⟨c, hc, hcid⟩ := hin _ (List.getElem_mem hk)
  have hidsS : (S.map (·.id)).Nodup := by
    rw [List.map_append] at hids; exact (List.nodup_append.1 hids).1
  have hin2 : ∀ x ∈ M, ∃ c ∈ S ++ T, c.id = x := fun x hx =>
    let ⟨c, hc, h⟩ := hin x hx; ⟨c, List.mem_append_left _ hc, h⟩
  have hord2 : ∀ j (hj : j < M.length), ∀ c ∈ S ++ T, c.id = M[j] → ∀ d ∈ c.deps, d ∈ M.take j := by
    intro j hj c' hc' hid d hd
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact hord j hj c' hc' hid d hd
    · have hm : c'.id ∈ M := by rw [hid]; exact List.getElem_mem hj
      exact absurd hm (fresh_append hids hin c' hc')
  obtain ⟨h1, a, b, e1⟩ := stepFlags_ok hk hids hM hin2 hord2 (List.mem_append_left _ hc) hcid
  obtain ⟨h2, a', b', e2⟩ := stepFlags_ok hk hidsS hM hin hord hc hcid
  have hin' : ∀ x ∈ M.take k, ∃ c ∈ S, c.id = x := fun x hx => hin x (List.mem_of_mem_take hx)
  rw [flagsOK_append_iff hids hcl hin' hc] at h1
  rw [e1] at h1 ⊢
  rw [e2] at h2 ⊢
  exact state_flags_eq h1 h2

/-- **The table does not change when changes are added to the store**: a table
kept for an earlier store is the table on today's. -/
theorem flagTab_append {S T : List (Change R)} {M : List ChangeId}
    (hids : ((S ++ T).map (·.id)).Nodup) (hcl : ∀ c ∈ S, ∀ d ∈ c.deps, ∃ c' ∈ S, c'.id = d)
    (hM : M.Nodup) (hin : ∀ x ∈ M, ∃ c ∈ S, c.id = x)
    (hord : ∀ j (hj : j < M.length), ∀ c ∈ S, c.id = M[j] → ∀ d ∈ c.deps, d ∈ M.take j) :
    flagTab (S ++ T) M = flagTab S M := by
  unfold flagTab
  apply flatMap_congr'
  intro ⟨i, k⟩ hm
  have hk : k < M.length := by simpa using (List.mem_zipIdx hm).2.1
  simp only
  rw [stepFlags_append hk hids hcl hM hin hord]

end Mochi.Impl.Agent
