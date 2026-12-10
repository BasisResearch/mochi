import Mochi.Decl.Stored
import Mochi.Hot.ReplayOk

/-!
# C25-E-D2 (A), step 1: `flagsS`, the flags beside the engine

C25-E-D2 default (A), the lead's go-ahead of 2026-12-10. Storing declaration
reads (`drEnc`) alone would under-flag: the engine's stale check (`State.staleB`)
is path-level, and no change writes a path "@decl…", so a declaration edit would
never make its reader stale. Changing `staleB` would change spec statements, so
(A) adds a flags function beside the engine:

* stale from the engine run on the stored footprints (`storedFlags`, on
  `S.map fpOfS`): per declaration for a change with stored declaration reads;
* conflicted from the engine run on the real store (`Generic.landFlags B`).

No consumer changes in this step. Proved (standard axioms):

* `flagsS_ok`: for a change whose stored reads are plain paths `P` then
  `D.map drEnc`, stale is P2's (`StaleD`), conflicted is the spec's
  (`Conflicted ⟨S, M⟩ c`), and clean is neither.
* `flagsS_old`: for a change with no "@decl" reads (every change stored before
  C25-E), `flagsS` is exactly today's flags (`Generic.landFlags B S M c`), as a
  list, whenever both runs succeed.
* `flagsS_isOk`: on a well-formed store (the conditions of
  `Generic.landFlags_isOk`), `flagsS` succeeds.
-/

namespace Mochi.Decl

open Mochi.Impl Mochi.Impl.Agent Mochi.Lines

/-- **The flags beside the engine**: stale from the stored footprints,
conflicted from the real store. -/
def flagsS (B : Backend R) (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    Except Err (List Flag) :=
  match Generic.landFlags B S M c, storedFlags S M c with
  | .ok fr, .ok ff => .ok (State.flags (decide (Flag.stale ∈ ff)) (decide (Flag.conflicted ∈ fr)))
  | .error e, _ => .error e
  | .ok _, .error e => .error e

theorem mem_flags (st kf : Bool) :
    (Flag.stale ∈ State.flags st kf ↔ st = true) ∧ (Flag.conflicted ∈ State.flags st kf ↔ kf = true) ∧
      (Flag.clean ∈ State.flags st kf ↔ st = false ∧ kf = false) := by
  cases st <;> cases kf <;> simp [State.flags]

/-- A flags list is fixed by whether it holds stale and conflicted. -/
theorem flags_ext {st kf st' kf' : Bool} (hs : Flag.stale ∈ State.flags st kf ↔ Flag.stale ∈ State.flags st' kf')
    (hk : Flag.conflicted ∈ State.flags st kf ↔ Flag.conflicted ∈ State.flags st' kf') :
    State.flags st kf = State.flags st' kf' := by
  rw [(mem_flags st kf).1, (mem_flags st' kf').1] at hs
  rw [(mem_flags st kf).2.1, (mem_flags st' kf').2.1] at hk
  cases st <;> cases kf <;> cases st' <;> cases kf' <;> simp at hs hk <;> rfl

/-- The engine's flags for a landing are a `flags st kf` list. -/
theorem landFlags_flags {Q : Registry} {B : Backend Q} {S : List (Change Q)} {M : List ChangeId}
    {c : Change Q} {fs : List Flag} (h : Generic.landFlags B S M c = .ok fs) :
    ∃ st kf, fs = State.flags st kf := by
  unfold Generic.landFlags at h
  cases hrep : Generic.replay B S M with
  | error e => rw [hrep] at h; cases h
  | ok s =>
  rw [hrep] at h
  dsimp only at h
  cases hl : s.land (Generic.gateT B) c.id none with
  | error e => rw [hl] at h; dsimp only at h; cases h
  | ok s' =>
  rw [hl] at h
  dsimp only at h
  cases h
  obtain ⟨t, H, I, -, -, -, -⟩ := Generic.replay_ok hrep
  obtain ⟨t', H', ht, -, -⟩ := Generic.land_step H I hl
  obtain ⟨c₀, -, -, -, -, -, rfl⟩ := State.land_ok ht
  exact ⟨_, _, Generic.lastFlags_land H' (i := c.id) (fs := State.flags (t.staleB c₀) (State.conflictedB (B.add t.content c₀) c₀)) (by simp)⟩

/-- **`flagsS` is P2's stale flag and the spec's conflicted flag.** -/
theorem flagsS_ok {B : Backend R} {S : List (Change R)} {M : List ChangeId} {c : Change R}
    {P : List Path} {D : List DRead} {fs : List Flag} (hP : ∀ p ∈ P, p.head? ≠ some "@decl")
    (hrd : c.reads = P ++ D.map drEnc) (hc : c ∈ S) (h : flagsS B S M c = .ok fs) :
    (Flag.stale ∈ fs ↔ StaleD S M { c with reads := P } [] D) ∧
      (Flag.conflicted ∈ fs ↔ Conflicted (⟨S, M⟩ : Mochi.Repo R) c) ∧
      (Flag.clean ∈ fs ↔ ¬ StaleD S M { c with reads := P } [] D ∧
        ¬ Conflicted (⟨S, M⟩ : Mochi.Repo R) c) := by
  unfold flagsS at h
  cases hr : Generic.landFlags B S M c with
  | error e => rw [hr] at h; cases h
  | ok fr =>
  cases hf : storedFlags S M c with
  | error e => rw [hr, hf] at h; cases h
  | ok ff =>
  rw [hr, hf] at h
  cases h
  have okR := Generic.landFlags_ok hc hr
  have okF := (storedFlags_ok hP hrd hc hf).2
  obtain ⟨hs, hk, hcl⟩ := mem_flags (decide (Flag.stale ∈ ff)) (decide (Flag.conflicted ∈ fr))
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, decide_eq_true_iff]; exact okF
  · rw [hk, decide_eq_true_iff]; exact okR.conflicted
  · rw [hcl, decide_eq_false_iff_not, decide_eq_false_iff_not, okF, okR.conflicted]

/-- **A change with no "@decl" reads gets today's flags** from `flagsS`. -/
theorem flagsS_old {B : Backend R} {S : List (Change R)} {M : List ChangeId} {c : Change R}
    {fs ff : List Flag} (hno : ∀ p ∈ c.reads, p.head? ≠ some "@decl") (hc : c ∈ S)
    (hr : Generic.landFlags B S M c = .ok fs) (hf : storedFlags S M c = .ok ff) :
    flagsS B S M c = .ok fs := by
  unfold flagsS
  rw [hr, hf]
  dsimp only
  congr 1
  obtain ⟨st, kf, rfl⟩ := landFlags_flags hr
  have okR := Generic.landFlags_ok hc hr
  have okF := Generic.landFlags_ok (List.mem_map_of_mem (f := fpOfS) hc) hf
  apply flags_ext
  · rw [(mem_flags _ _).1, decide_eq_true_iff, okF.stale, staleS_old hno, ← okR.stale]
  · rw [(mem_flags _ _).2.1, decide_eq_true_iff]

/-- **`flagsS` succeeds on a well-formed store.** -/
theorem flagsS_isOk (B : Backend R) (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (hids : (S.map (·.id)).Nodup) (hM : M.Nodup) (hin : ∀ x ∈ M, ∃ c ∈ S, c.id = x)
    (hord : ∀ k (hk : k < M.length), ∀ c ∈ S, c.id = M[k] → ∀ d ∈ c.deps, d ∈ M.take k)
    (hc : c ∈ S) (hcM : c.id ∉ M) (hcd : ∀ d ∈ c.deps, d ∈ M) :
    ∃ fs, flagsS B S M c = .ok fs := by
  obtain ⟨fr, hr⟩ := Generic.landFlags_isOk B S M c hids hM hin hord hc hcM hcd
  have hidsF : ((S.map fpOfS).map (·.id)).Nodup := by
    rw [List.map_map]; exact hids
  have hinF : ∀ x ∈ M, ∃ c ∈ S.map fpOfS, c.id = x := by
    intro x hx
    obtain ⟨c', hc', rfl⟩ := hin x hx
    exact ⟨fpOfS c', List.mem_map_of_mem hc', rfl⟩
  have hordF : ∀ k (hk : k < M.length), ∀ c ∈ S.map fpOfS, c.id = M[k] →
      ∀ d ∈ c.deps, d ∈ M.take k := by
    intro k hk c' hc'
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc'
    exact hord k hk c₀ hc₀
  obtain ⟨ff, hf⟩ := Generic.landFlags_isOk fpB (S.map fpOfS) M (fpOfS c) hidsF hM hinF hordF
    (List.mem_map_of_mem hc) hcM hcd
  unfold flagsS storedFlags
  rw [hr, hf]
  exact ⟨_, rfl⟩

end Mochi.Decl
