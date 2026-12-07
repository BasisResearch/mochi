import Mochi.Impl.Agent.Engine

/-!
# The replay layer of `Agent/Engine.lean`, for any content backend

`Agent/Engine.lean` replays the store through the indexed landing engine
with the repository backend `repoB`. P5 (`docs/proof-plan-c14.md`) runs the
same engine on footprint changes over another registry, so this file is that
replay for any backend `B` (with the open gate): the same definitions and
proofs, generic. `landFlags_ok`: the flags of landing `c` on the replay of
`⟨S, M⟩` are `FlagsOK`.
-/

namespace Mochi.Impl.Agent.Generic

open Mochi.Impl Mochi.Impl.Indexed

variable {Q : Registry} {B : Backend Q}

abbrev IS (B : Backend Q) := IState B

/-- The open gate. -/
def gateT (B : Backend Q) : CGate B (fun _ _ => True) := CGate.top

def submitAll : IS B → List (Change Q) → Except Err (IS B)
  | s, [] => .ok s
  | s, c :: cs => match s.submit c with
    | .ok s' => submitAll s' cs
    | .error e => .error e

def landAll : IS B → List ChangeId → Except Err (IS B)
  | s, [] => .ok s
  | s, i :: is => match s.land (gateT B) i none with
    | .ok s' => landAll s' is
    | .error e => .error e

/-- The engine state of a repository with store `S` and `main` `M`. -/
def replay (B : Backend Q) (S : List (Change Q)) (M : List ChangeId) : Except Err (IS B) :=
  match submitAll (IState.init : IS B) S with
  | .ok s => landAll s M
  | .error e => .error e


/-- The flags of the last op, if it is a landing. -/
def lastFlags (s : IS B) : List Flag :=
  match s.log[s.version - 1]? with
  | some e => match e.op with
    | .land _ fs => fs
    | _ => []
  | none => []


/-- A log with no restores: every recorded `main` is a prefix of today's, and
a landing's `main` is the one before it plus the change. -/
structure Lin (s : State B) : Prop where
  pre : ∀ e ∈ s.log, e.main <+: s.main
  chain : ∀ k (hk : k + 1 < s.log.length) i fs, s.log[k + 1].op = .land i fs →
    s.log[k + 1].main = (s.log[k]'(by omega)).main ++ [i]

theorem lin_init : Lin (State.init : State B) := by
  refine ⟨fun e he => ?_, fun k hk => ?_⟩
  · rw [List.mem_singleton.1 he]; exact List.prefix_refl _
  · simp [State.init] at hk

theorem lin_submit {s s' : State B} {c : Change Q} (L : Lin s) (h : s.submit c = .ok s') : Lin s' := by
  unfold State.submit at h
  split at h
  · cases h
  cases h
  refine ⟨fun e he => ?_, fun k hk i fs hop => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact L.pre e he
    · rw [List.mem_singleton.1 he]; exact List.prefix_refl _
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hk' : k + 1 < s.log.length
    · simp only [List.getElem_append_left hk', List.getElem_append_left (by omega : k < s.log.length)] at hop ⊢
      exact L.chain k hk' i fs hop
    · have : k + 1 = s.log.length := by omega
      simp only [this, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton] at hop
      cases hop

theorem lin_land {g : Gate Q} {G : ExecGate B g} {s s' : State B} {i : ChangeId} {e : Option Nat}
    (I : Inv s) (L : Lin s) (h : s.land G i e = .ok s') : Lin s' := by
  obtain ⟨c, -, -, -, -, -, rfl⟩ := State.land_ok h
  obtain ⟨el, hel, hm, -⟩ := I.last
  refine ⟨fun e he => ?_, fun k hk j fs hop => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact (L.pre e he).trans (List.prefix_append _ _)
    · rw [List.mem_singleton.1 he]; exact List.prefix_refl _
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hk' : k + 1 < s.log.length
    · simp only [List.getElem_append_left hk', List.getElem_append_left (by omega : k < s.log.length)] at hop ⊢
      exact L.chain k hk' j fs hop
    · have hk1 : k + 1 = s.log.length := by omega
      have hkl : k < s.log.length := by omega
      simp only [hk1, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton] at hop ⊢
      simp only [LogOp.land.injEq] at hop
      obtain ⟨rfl, -⟩ := hop
      rw [List.getElem_append_left hkl]
      have : s.log[k] = el := by
        rw [List.getLast?_eq_getElem?] at hel
        rw [show s.log.length - 1 = k by omega, List.getElem?_eq_getElem hkl] at hel
        exact Option.some.inj hel
      rw [this, hm]

/-- The list-engine state a replayed engine state simulates. -/
def Replayed (is : IS B) (S : List (Change Q)) (M : List ChangeId) : Prop :=
  ∃ s : State B, Rel is s ∧ Inv s ∧ Exec (gateT B).toExec State.init s ∧ s.store = S ∧ s.main = M ∧ Lin s

theorem exec_snoc {g : Gate Q} {G : ExecGate B g} {a b c : State B} (h : Exec G a b)
    (st : EStep G b c) : Exec G a c := by
  induction h with
  | refl => exact .step st (.refl _)
  | step s₁ _ ih => exact .step s₁ (ih st)

theorem submit_step {is is' : IS B} {s : State B} (H : Rel is s) (I : Inv s) {c : Change Q}
    (h : is.submit c = .ok is') :
    ∃ s', Rel is' s' ∧ s.submit c = .ok s' ∧ s'.store = s.store ++ [c] ∧ s'.main = s.main := by
  have m := submit_sim H I c
  rw [h] at m
  cases hs : s.submit c with
  | error e => rw [hs] at m; cases m
  | ok s' =>
    rw [hs] at m
    cases m with
    | ok hr =>
      refine ⟨s', hr, rfl, ?_⟩
      unfold State.submit at hs
      split at hs
      · cases hs
      · cases hs; exact ⟨rfl, rfl⟩

theorem land_step {is is' : IS B} {s : State B} (H : Rel is s) (I : Inv s) {i : ChangeId}
    (h : is.land (gateT B) i none = .ok is') :
    ∃ s', Rel is' s' ∧ s.land (gateT B).toExec i none = .ok s' ∧ s'.store = s.store ∧ s'.main = s.main ++ [i] := by
  have m := land_sim (gateT B) H I i none
  rw [h] at m
  cases hs : s.land (gateT B).toExec i none with
  | error e => rw [hs] at m; cases m
  | ok s' =>
    rw [hs] at m
    cases m with
    | ok hr =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := State.land_ok hs
      exact ⟨_, hr, rfl, rfl, rfl⟩

theorem submitAll_ok : ∀ (cs : List (Change Q)) {is is' : IS B} {s : State B},
    Rel is s → Inv s → Exec (gateT B).toExec State.init s → Lin s → submitAll is cs = .ok is' →
    ∃ s', Rel is' s' ∧ Inv s' ∧ Exec (gateT B).toExec State.init s' ∧ s'.store = s.store ++ cs ∧ s'.main = s.main ∧ Lin s'
  | [], is, is', s, H, I, E, L, h => by
    cases h; exact ⟨s, H, I, E, by simp, rfl, L⟩
  | c :: cs, is, is', s, H, I, E, L, h => by
    unfold submitAll at h
    split at h
    · next s₁ h₁ =>
      obtain ⟨s', H', hs, hst, hm⟩ := submit_step H I h₁
      obtain ⟨s'', H'', I'', E'', hst', hm', L''⟩ :=
        submitAll_ok cs H' (submit_refines I hs (fun _ _ => True)).2 (exec_snoc E (.submit c hs))
          (lin_submit L hs) h
      exact ⟨s'', H'', I'', E'', by rw [hst', hst]; simp, hm'.trans hm, L''⟩
    · cases h

theorem landAll_ok : ∀ (ms : List ChangeId) {is is' : IS B} {s : State B},
    Rel is s → Inv s → Exec (gateT B).toExec State.init s → Lin s → landAll is ms = .ok is' →
    ∃ s', Rel is' s' ∧ Inv s' ∧ Exec (gateT B).toExec State.init s' ∧ s'.store = s.store ∧ s'.main = s.main ++ ms ∧ Lin s'
  | [], is, is', s, H, I, E, L, h => by
    cases h; exact ⟨s, H, I, E, rfl, by simp, L⟩
  | i :: ms, is, is', s, H, I, E, L, h => by
    unfold landAll at h
    split at h
    · next s₁ h₁ =>
      obtain ⟨s', H', hs, hst, hm⟩ := land_step H I h₁
      obtain ⟨s'', H'', I'', E'', hst', hm', L''⟩ :=
        landAll_ok ms H' (land_refines (gateT B).toExec I hs).2 (exec_snoc E (.land i none hs)) (lin_land I L hs) h
      exact ⟨s'', H'', I'', E'', hst'.trans hst, by rw [hm', hm]; simp, L''⟩
    · cases h

/-- A replay is an engine run from the initial state, to the store and `main` given. -/
theorem replay_ok {S : List (Change Q)} {M : List ChangeId} {is : IS B} (h : replay B S M = .ok is) :
    Replayed is S M := by
  unfold replay at h
  split at h
  · next s₀ h₀ =>
    obtain ⟨s₁, H₁, I₁, E₁, hs₁, hm₁, L₁⟩ := submitAll_ok S rel_init inv_init (.refl _) lin_init h₀
    obtain ⟨s₂, H₂, I₂, E₂, hs₂, hm₂, L₂⟩ := landAll_ok M H₁ I₁ E₁ L₁ h
    exact ⟨s₂, H₂, I₂, E₂, by rw [hs₂, hs₁]; rfl, by rw [hm₂, hm₁]; rfl, L₂⟩
  · cases h

/-- Every replay is a run of the Level B spec (with the op log) from the empty repository. -/
theorem replay_spec {S : List (Change Q)} {M : List ChangeId} {is : IS B} (h : replay B S M = .ok is) :
    ∃ r : LRepo Q, LRun (fun _ _ => True) LRepo.init r ∧ r.repo = ⟨S, M⟩ := by
  obtain ⟨s, -, I, E, hs, hm, -⟩ := replay_ok h
  refine ⟨s.abs, ?_, ?_⟩
  · have := (exec_refines (gateT B).toExec inv_init E).1
    exact this
  · show (⟨s.store, s.main⟩ : Repo Q) = _
    rw [hs, hm]


theorem lastFlags_land {is : IS B} {s : State B} (H : Rel is s) {i : ChangeId} {fs : List Flag}
    (h : s.log.getLast?.map (·.op) = some (.land i fs)) : lastFlags is = fs := by
  have hlen : s.log.length ≠ 0 := by
    intro h0; rw [List.length_eq_zero_iff.1 h0] at h; cases h
  have hk : s.log.length - 1 < s.log.length := by omega
  obtain ⟨e, he, hop, -⟩ := H.log _ hk
  unfold lastFlags
  rw [H.version, he]
  simp only
  rw [hop]
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [h]

/-- Land `c` (already in `S`) on the replay of `⟨S, M⟩`; its flags. -/
def landFlags (B : Backend Q) (S : List (Change Q)) (M : List ChangeId) (c : Change Q) : Except Err (List Flag) :=
  match replay B S M with
  | .error e => .error e
  | .ok s => match s.land (gateT B) c.id none with
    | .error e => .error e
    | .ok s' => .ok (lastFlags s')

/-- **The flags are the spec's** (`FlagsOK`), for any backend. -/
theorem landFlags_ok {S : List (Change Q)} {M : List ChangeId} {c : Change Q} {fs : List Flag}
    (hc : c ∈ S) (h : landFlags B S M c = .ok fs) : FlagsOK (⟨S, M⟩ : Repo Q) c fs := by
  unfold landFlags at h
  cases hrep : replay B S M with
  | error e => rw [hrep] at h; cases h
  | ok s =>
  rw [hrep] at h
  dsimp only at h
  cases hl : s.land (gateT B) c.id none with
  | error e => rw [hl] at h; dsimp only at h; cases h
  | ok s' =>
  rw [hl] at h
  dsimp only at h
  cases h
  obtain ⟨t, H, I, -, hts, htm, -⟩ := replay_ok hrep
  obtain ⟨t', H', ht, -, -⟩ := land_step H I hl
  obtain ⟨c₀, hc₀, hid, fs, hok, hlast⟩ := land_flags (gateT B).toExec I ht
  have heq : c₀ = c := Store.eq_of_key_eq I.ids hc₀ (hts ▸ hc) hid
  subst heq
  rw [lastFlags_land H' hlast]
  have : t.repo = ⟨S, M⟩ := by show (⟨t.store, t.main⟩ : Repo Q) = _; rw [hts, htm]
  rw [← this]; exact hok

end Mochi.Impl.Agent.Generic
