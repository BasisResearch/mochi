import Mochi.Impl.Agent.Replay

/-!
# Replays of well-formed repositories succeed

`replay_isOk`: replaying a store with distinct ids and a `main` that lists
distinct submitted ids, each after its dependencies, never fails.
`landFlags_isOk` / `landReport_isOk`: landing a further change of the store
that is not on `main` and whose dependencies are all on `main` also succeeds.
The proof runs at the list-engine level (`State.submit`/`State.land`) and
transfers success through `submit_sim`/`land_sim` (`Match`).
-/

namespace Mochi.Impl.Agent.Generic

open Mochi.Impl Mochi.Impl.Indexed

variable {Q : Registry} {B : Backend Q}

theorem list_submit_isOk {s : State B} {c : Change Q} (h : c.id ∉ s.store.map (·.id)) :
    ∃ s', s.submit c = .ok s' := by
  unfold State.submit
  have : s.store.any (·.id == c.id) = false := by
    apply Bool.eq_false_iff.2
    intro ha
    obtain ⟨x, hx, he⟩ := List.any_eq_true.1 ha
    exact h (List.mem_map.2 ⟨x, hx, beq_iff_eq.1 he⟩)
  rw [this]
  exact ⟨_, rfl⟩

theorem list_land_isOk {s : State B} (I : Inv s) {c : Change Q} (hc : c ∈ s.store)
    (hn : c.id ∉ s.main) (hd : ∀ d ∈ c.deps, d ∈ s.main) :
    ∃ s', s.land (gateT B).toExec c.id none = .ok s' := by
  unfold State.land
  have hf := State.find_id I.ids hc
  have hdf : c.deps.find? (fun d => !decide (d ∈ s.main)) = none := by
    apply List.find?_eq_none.2
    intro d hd'
    simp [hd d hd']
  simp only [State.casOk, Bool.not_true, hf, hn, decide_false, hdf]
  exact ⟨_, rfl⟩

theorem submit_isOk {is : IS B} {s : State B} (H : Rel is s) (I : Inv s) {c : Change Q}
    (h : c.id ∉ s.store.map (·.id)) : ∃ is', is.submit c = .ok is' := by
  obtain ⟨s', hs⟩ := list_submit_isOk (B := B) h
  have m := submit_sim H I c
  rw [hs] at m
  cases h' : is.submit c with
  | ok is' => exact ⟨is', rfl⟩
  | error e => rw [h'] at m; cases m

theorem land_isOk {is : IS B} {s : State B} (H : Rel is s) (I : Inv s) {c : Change Q}
    (hc : c ∈ s.store) (hn : c.id ∉ s.main) (hd : ∀ d ∈ c.deps, d ∈ s.main) :
    ∃ is', is.land (gateT B) c.id none = .ok is' := by
  obtain ⟨s', hs⟩ := list_land_isOk I hc hn hd
  have m := land_sim (gateT B) H I c.id none
  rw [hs] at m
  cases h' : is.land (gateT B) c.id none with
  | ok is' => exact ⟨is', rfl⟩
  | error e => rw [h'] at m; cases m

theorem submitAll_isOk : ∀ (cs : List (Change Q)) {is : IS B} {s : State B},
    Rel is s → Inv s → ((s.store ++ cs).map (·.id)).Nodup → ∃ is', submitAll is cs = .ok is'
  | [], is, s, _, _, _ => ⟨is, rfl⟩
  | c :: cs, is, s, H, I, hn => by
    have hfresh : c.id ∉ s.store.map (·.id) := by
      intro hm
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ hm _ (by simp) rfl
    obtain ⟨is₁, h₁⟩ := submit_isOk H I hfresh
    obtain ⟨s₁, H₁, hs, hst, -⟩ := submit_step H I h₁
    have I₁ := (submit_refines I hs (fun _ _ => True)).2
    have hn₁ : ((s₁.store ++ cs).map (·.id)).Nodup := by
      rw [hst, List.append_assoc]; exact hn
    obtain ⟨is', h'⟩ := submitAll_isOk cs H₁ I₁ hn₁
    exact ⟨is', by unfold submitAll; rw [h₁]; exact h'⟩

theorem landAll_isOk : ∀ (ms : List ChangeId) {is : IS B} {s : State B},
    Rel is s → Inv s → (s.main ++ ms).Nodup → (∀ x ∈ ms, ∃ c ∈ s.store, c.id = x) →
    (∀ k (hk : k < ms.length), ∀ c ∈ s.store, c.id = ms[k] → ∀ d ∈ c.deps, d ∈ s.main ++ ms.take k) →
    ∃ is', landAll is ms = .ok is'
  | [], is, s, _, _, _, _, _ => ⟨is, rfl⟩
  | i :: ms, is, s, H, I, hn, hin, hord => by
    obtain ⟨c, hc, rfl⟩ := hin _ List.mem_cons_self
    have hnot : c.id ∉ s.main := by
      intro hm
      rw [List.nodup_append] at hn
      exact hn.2.2 _ hm _ List.mem_cons_self rfl
    have hd : ∀ d ∈ c.deps, d ∈ s.main := by
      intro d hd
      have := hord 0 (by simp) c hc rfl d hd
      simpa using this
    obtain ⟨is₁, h₁⟩ := land_isOk H I hc hnot hd
    obtain ⟨s₁, H₁, hs, hst, hm⟩ := land_step H I h₁
    have I₁ := (land_refines (gateT B).toExec I hs).2
    have hn₁ : (s₁.main ++ ms).Nodup := by
      rw [hm, List.append_assoc]; exact hn
    have hin₁ : ∀ x ∈ ms, ∃ c ∈ s₁.store, c.id = x := by
      intro x hx; rw [hst]; exact hin x (List.mem_cons_of_mem _ hx)
    have hord₁ : ∀ k (hk : k < ms.length), ∀ c' ∈ s₁.store, c'.id = ms[k] →
        ∀ d ∈ c'.deps, d ∈ s₁.main ++ ms.take k := by
      intro k hk c' hc' hid d hd'
      rw [hst] at hc'
      have := hord (k + 1) (by simp; omega) c' hc' (by simpa using hid) d hd'
      rw [hm]; simpa using this
    obtain ⟨is', h'⟩ := landAll_isOk ms H₁ I₁ hn₁ hin₁ hord₁
    exact ⟨is', by unfold landAll; rw [h₁]; exact h'⟩

/-- Replaying a well-formed repository succeeds. -/
theorem replay_isOk (B : Backend Q) (S : List (Change Q)) (M : List ChangeId)
    (hids : (S.map (·.id)).Nodup) (hM : M.Nodup) (hin : ∀ x ∈ M, ∃ c ∈ S, c.id = x)
    (hord : ∀ k (hk : k < M.length), ∀ c ∈ S, c.id = M[k] → ∀ d ∈ c.deps, d ∈ M.take k) :
    ∃ s, replay B S M = .ok s := by
  have hinit : Rel (IState.init : IS B) (State.init : State B) := rel_init
  obtain ⟨is₁, h₁⟩ := submitAll_isOk (B := B) S hinit inv_init (by simpa [State.init] using hids)
  obtain ⟨s₁, H₁, I₁, -, hs₁, hm₁, -⟩ :=
    submitAll_ok S hinit inv_init (.refl _) lin_init h₁
  have hs₁' : s₁.store = S := by rw [hs₁]; rfl
  have hm₁' : s₁.main = [] := hm₁
  obtain ⟨is', h'⟩ := landAll_isOk M H₁ I₁ (by rw [hm₁']; simpa using hM)
    (by rw [hs₁']; exact hin) (by rw [hs₁', hm₁']; simpa using hord)
  exact ⟨is', by unfold replay; rw [h₁]; exact h'⟩

/-- Replaying, then landing a change of the store that is off `main` with its
dependencies on `main`, succeeds. -/
theorem replay_land_isOk (B : Backend Q) (S : List (Change Q)) (M : List ChangeId) (c : Change Q)
    (hids : (S.map (·.id)).Nodup) (hM : M.Nodup) (hin : ∀ x ∈ M, ∃ c ∈ S, c.id = x)
    (hord : ∀ k (hk : k < M.length), ∀ c ∈ S, c.id = M[k] → ∀ d ∈ c.deps, d ∈ M.take k)
    (hc : c ∈ S) (hcM : c.id ∉ M) (hcd : ∀ d ∈ c.deps, d ∈ M) :
    ∃ s s', replay B S M = .ok s ∧ s.land (gateT B) c.id none = .ok s' := by
  obtain ⟨s, hs⟩ := replay_isOk B S M hids hM hin hord
  obtain ⟨t, H, I, -, hts, htm, -⟩ := replay_ok hs
  obtain ⟨s', hl⟩ := land_isOk H I (hts ▸ hc) (htm ▸ hcM) (htm ▸ hcd)
  exact ⟨s, s', hs, hl⟩

theorem landFlags_isOk (B : Backend Q) (S : List (Change Q)) (M : List ChangeId) (c : Change Q)
    (hids : (S.map (·.id)).Nodup) (hM : M.Nodup) (hin : ∀ x ∈ M, ∃ c ∈ S, c.id = x)
    (hord : ∀ k (hk : k < M.length), ∀ c ∈ S, c.id = M[k] → ∀ d ∈ c.deps, d ∈ M.take k)
    (hc : c ∈ S) (hcM : c.id ∉ M) (hcd : ∀ d ∈ c.deps, d ∈ M) :
    ∃ fs, landFlags B S M c = .ok fs := by
  obtain ⟨s, s', hs, hl⟩ := replay_land_isOk B S M c hids hM hin hord hc hcM hcd
  exact ⟨lastFlags s', by unfold landFlags; rw [hs]; dsimp only; rw [hl]⟩

end Mochi.Impl.Agent.Generic

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Indexed

theorem submitAll_eq_generic : ∀ (is : IS) (S : List (Change R)),
    submitAll is S = Generic.submitAll (B := repoB) is S
  | _, [] => rfl
  | is, c :: cs => by
    unfold submitAll Generic.submitAll
    cases is.submit c with
    | ok s' => exact submitAll_eq_generic s' cs
    | error e => rfl

theorem landAll_eq_generic : ∀ (is : IS) (M : List ChangeId),
    landAll is M = Generic.landAll (B := repoB) is M
  | _, [] => rfl
  | is, i :: ms => by
    unfold landAll Generic.landAll
    rw [show gate = Generic.gateT repoB from rfl]
    cases is.land (Generic.gateT repoB) i none with
    | ok s' => exact landAll_eq_generic s' ms
    | error e => rfl

/-- `replay` is the generic replay at the repository backend. -/
theorem replay_eq_generic (S : List (Change R)) (M : List ChangeId) :
    replay S M = Generic.replay repoB S M := by
  unfold replay Generic.replay
  rw [submitAll_eq_generic]
  cases Generic.submitAll (B := repoB) IState.init S with
  | ok s => exact landAll_eq_generic s M
  | error e => rfl

/-- Landing a change of a well-formed repository through `landReport` succeeds. -/
theorem landReport_isOk {S : List (Change R)} {M : List ChangeId} {c : Change R}
    (hids : (S.map (·.id)).Nodup) (hM : M.Nodup) (hin : ∀ x ∈ M, ∃ c ∈ S, c.id = x)
    (hord : ∀ k (hk : k < M.length), ∀ c ∈ S, c.id = M[k] → ∀ d ∈ c.deps, d ∈ M.take k)
    (hc : c ∈ S) (hcM : c.id ∉ M) (hcd : ∀ d ∈ c.deps, d ∈ M) :
    ∃ x, landReport S M c = .ok x := by
  obtain ⟨s, s', hs, hl⟩ := Generic.replay_land_isOk repoB S M c hids hM hin hord hc hcM hcd
  refine ⟨(s', ⟨lastFlags s', staleBy S M c, conflictsOf s'.content c⟩), ?_⟩
  unfold landReport
  rw [replay_eq_generic, hs]
  dsimp only
  rw [show gate = Generic.gateT repoB from rfl, hl]

end Mochi.Impl.Agent
