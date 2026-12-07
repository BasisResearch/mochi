import Mochi.Impl.Agent.Backend
import Mochi.Forge.Engine

/-!
# C13: landing through the proved engine, and what it reports

The agent workflow lands every change through the indexed landing engine
(`Impl/LandingIndexed.lean`) with the repository backend `repoB` and the open
gate (merges never block, G5). A `mochi` process holds no engine state
between runs: it rebuilds it from the store by `replay`, which submits every
change in store order and lands `main` in order. Every step is a successful
engine operation, so a replay is an engine run from the initial state
(`replay_ok`), hence (`iexec_refines`, `exec_refines`) a run of the Level B
spec with the T11 op log.

* `landReport S M c`: replay, then land `c` (already in `S`). Its `flags` are
  the spec's for landing `c` on `⟨S, M⟩` (`landReport_flags`: `FlagsOK`); its
  `staleBy` lists each landed change `c` did not see that wrote a path `c`
  read, with those paths (`mem_staleBy`, `staleBy_iff`: nonempty iff
  `Stale`); its `conflicts` are exactly the paths `c` writes whose content
  after the landing is not clean (`mem_reportConflicts`). The engine state
  after it is the replay of `⟨S, M ++ [c.id]⟩`.
* `flagged is`: each landing in the replayed op log with a stale or
  conflicted flag. `flagged_sound`: each flag list is the spec's for that
  landing, on `main` as it was just before (`Forge.Engine.recorded_flags`).
* `conflictsNow is`: the paths on `main` whose content is not clean,
  `Forge.Engine.conflicts` of the engine state (`mem_conflictsNow`).

Why rebuild instead of storing flags: flags are determined by the store and
`main` (`FlagsOK.unique`), the replay is the proof that they are the spec's,
and nothing new has to be made durable. Replaying in store order, then main
order, gives the same flags as the real interleaving: stale and conflicted
depend only on the landed set and on causal pasts, and later changes have
fresh ids, so they never enter an earlier change's past.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Indexed

abbrev IS := IState repoB

/-- The open gate: landing never blocks. -/
def gate : CGate repoB (fun _ _ => True) := CGate.top

def submitAll : IS → List (Change R) → Except Err IS
  | s, [] => .ok s
  | s, c :: cs => match s.submit c with
    | .ok s' => submitAll s' cs
    | .error e => .error e

def landAll : IS → List ChangeId → Except Err IS
  | s, [] => .ok s
  | s, i :: is => match s.land gate i none with
    | .ok s' => landAll s' is
    | .error e => .error e

/-- The engine state of a repository with store `S` and `main` `M`. -/
def replay (S : List (Change R)) (M : List ChangeId) : Except Err IS :=
  match submitAll IState.init S with
  | .ok s => landAll s M
  | .error e => .error e

/-! ## What a landing reports -/

structure Report where
  flags : List Flag
  /-- Landed changes the change did not see, with the paths it read that they wrote. -/
  staleBy : List (ChangeId × List Path)
  /-- Paths the change writes that are conflicted after it lands. -/
  conflicts : List Path

def depPairs (S : List (Change R)) : List (ChangeId × ChangeId) :=
  S.flatMap fun c => c.deps.map (c.id, ·)

def staleBy (S : List (Change R)) (M : List ChangeId) (c : Change R) : List (ChangeId × List Path) :=
  (S.filter fun c' => decide (c'.id ∈ M)).filterMap fun c' =>
    if c'.id ≠ c.id ∧ reachB (depPairs S) c.id c'.id = false ∧ c.reads.filter (· ∈ c'.writes) ≠ [] then
      some (c'.id, c.reads.filter (· ∈ c'.writes))
    else none

/-- The flags of the last op, if it is a landing. -/
def lastFlags (s : IS) : List Flag :=
  match s.log[s.version - 1]? with
  | some e => match e.op with
    | .land _ fs => fs
    | _ => []
  | none => []

def conflictsOf (m : repoB.σ) (c : Change R) : List Path := (keys c).filter (!cleanK m ·)

/-- Land `c` (already in the store `S`) on `main` `M`, through the engine. -/
def landReport (S : List (Change R)) (M : List ChangeId) (c : Change R) : Except Err (IS × Report) :=
  match replay S M with
  | .error e => .error e
  | .ok s => match s.land gate c.id none with
    | .error e => .error e
    | .ok s' => .ok (s', ⟨lastFlags s', staleBy S M c, conflictsOf s'.content c⟩)

/-! ## Queries on a replayed engine state -/

/-- Landings in the op log with a stale or conflicted flag: (change, flags). -/
def flagged (s : IS) : List (ChangeId × List Flag) :=
  (List.range s.version).filterMap fun k => match s.log[k]? with
    | some e => match e.op with
      | .land i fs => if Flag.clean ∈ fs then none else some (i, fs)
      | _ => none
    | none => none

/-- Paths written by landed changes whose content on `main` is not clean. -/
def conflictsNow (s : IS) : List Path :=
  ((s.storeRev.reverse.filter fun c => decide (c.id ∈ s.mainRev.reverse)).flatMap (·.writes)).eraseDups.filter
    (!cleanK s.content ·)

/-! ## Proofs -/

/-- A log with no restores: every recorded `main` is a prefix of today's, and
a landing's `main` is the one before it plus the change. -/
structure Lin (s : State repoB) : Prop where
  pre : ∀ e ∈ s.log, e.main <+: s.main
  chain : ∀ k (hk : k + 1 < s.log.length) i fs, s.log[k + 1].op = .land i fs →
    s.log[k + 1].main = (s.log[k]'(by omega)).main ++ [i]

theorem lin_init : Lin (State.init : State repoB) := by
  refine ⟨fun e he => ?_, fun k hk => ?_⟩
  · rw [List.mem_singleton.1 he]; exact List.prefix_refl _
  · simp [State.init] at hk

theorem lin_submit {s s' : State repoB} {c : Change R} (L : Lin s) (h : s.submit c = .ok s') : Lin s' := by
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

theorem lin_land {g : Gate R} {G : ExecGate repoB g} {s s' : State repoB} {i : ChangeId} {e : Option Nat}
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
def Replayed (is : IS) (S : List (Change R)) (M : List ChangeId) : Prop :=
  ∃ s : State repoB, Rel is s ∧ Inv s ∧ Exec gate.toExec State.init s ∧ s.store = S ∧ s.main = M ∧ Lin s

theorem exec_snoc {g : Gate R} {G : ExecGate repoB g} {a b c : State repoB} (h : Exec G a b)
    (st : EStep G b c) : Exec G a c := by
  induction h with
  | refl => exact .step st (.refl _)
  | step s₁ _ ih => exact .step s₁ (ih st)

theorem submit_step {is is' : IS} {s : State repoB} (H : Rel is s) (I : Inv s) {c : Change R}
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

theorem land_step {is is' : IS} {s : State repoB} (H : Rel is s) (I : Inv s) {i : ChangeId}
    (h : is.land gate i none = .ok is') :
    ∃ s', Rel is' s' ∧ s.land gate.toExec i none = .ok s' ∧ s'.store = s.store ∧ s'.main = s.main ++ [i] := by
  have m := land_sim gate H I i none
  rw [h] at m
  cases hs : s.land gate.toExec i none with
  | error e => rw [hs] at m; cases m
  | ok s' =>
    rw [hs] at m
    cases m with
    | ok hr =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := State.land_ok hs
      exact ⟨_, hr, rfl, rfl, rfl⟩

theorem submitAll_ok : ∀ (cs : List (Change R)) {is is' : IS} {s : State repoB},
    Rel is s → Inv s → Exec gate.toExec State.init s → Lin s → submitAll is cs = .ok is' →
    ∃ s', Rel is' s' ∧ Inv s' ∧ Exec gate.toExec State.init s' ∧ s'.store = s.store ++ cs ∧ s'.main = s.main ∧ Lin s'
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

theorem landAll_ok : ∀ (ms : List ChangeId) {is is' : IS} {s : State repoB},
    Rel is s → Inv s → Exec gate.toExec State.init s → Lin s → landAll is ms = .ok is' →
    ∃ s', Rel is' s' ∧ Inv s' ∧ Exec gate.toExec State.init s' ∧ s'.store = s.store ∧ s'.main = s.main ++ ms ∧ Lin s'
  | [], is, is', s, H, I, E, L, h => by
    cases h; exact ⟨s, H, I, E, rfl, by simp, L⟩
  | i :: ms, is, is', s, H, I, E, L, h => by
    unfold landAll at h
    split at h
    · next s₁ h₁ =>
      obtain ⟨s', H', hs, hst, hm⟩ := land_step H I h₁
      obtain ⟨s'', H'', I'', E'', hst', hm', L''⟩ :=
        landAll_ok ms H' (land_refines gate.toExec I hs).2 (exec_snoc E (.land i none hs)) (lin_land I L hs) h
      exact ⟨s'', H'', I'', E'', hst'.trans hst, by rw [hm', hm]; simp, L''⟩
    · cases h

/-- A replay is an engine run from the initial state, to the store and `main` given. -/
theorem replay_ok {S : List (Change R)} {M : List ChangeId} {is : IS} (h : replay S M = .ok is) :
    Replayed is S M := by
  unfold replay at h
  split at h
  · next s₀ h₀ =>
    obtain ⟨s₁, H₁, I₁, E₁, hs₁, hm₁, L₁⟩ := submitAll_ok S rel_init inv_init (.refl _) lin_init h₀
    obtain ⟨s₂, H₂, I₂, E₂, hs₂, hm₂, L₂⟩ := landAll_ok M H₁ I₁ E₁ L₁ h
    exact ⟨s₂, H₂, I₂, E₂, by rw [hs₂, hs₁]; rfl, by rw [hm₂, hm₁]; rfl, L₂⟩
  · cases h

/-- Every replay is a run of the Level B spec (with the op log) from the empty repository. -/
theorem replay_spec {S : List (Change R)} {M : List ChangeId} {is : IS} (h : replay S M = .ok is) :
    ∃ r : LRepo R, LRun (fun _ _ => True) LRepo.init r ∧ r.repo = ⟨S, M⟩ := by
  obtain ⟨s, -, I, E, hs, hm, -⟩ := replay_ok h
  refine ⟨s.abs, ?_, ?_⟩
  · have := (exec_refines gate.toExec inv_init E).1
    exact this
  · show (⟨s.store, s.main⟩ : Repo R) = _
    rw [hs, hm]

/-! ### Stale witnesses -/

theorem inPast_iff_path (S : List (Change R)) (x y : ChangeId) :
    InPast S x y ↔ Path' (depPairs S) x y := by
  constructor
  · intro h
    induction h with
    | dep hc hd => exact .edge (List.mem_flatMap.2 ⟨_, hc, List.mem_map_of_mem hd⟩)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro h
    induction h with
    | @edge a b he =>
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 he
      obtain ⟨d, hd, hx⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .dep hc hd
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem mem_staleBy {S : List (Change R)} {M : List ChangeId} {c : Change R} {i : ChangeId}
    {ps : List Path} :
    (i, ps) ∈ staleBy S M c ↔ ∃ c' ∈ (⟨S, M⟩ : Repo R).landed, c'.id = i ∧ ¬ InPast S c.id i ∧
      i ≠ c.id ∧ ps = c.reads.filter (· ∈ c'.writes) ∧ ps ≠ [] := by
  unfold staleBy
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c', hc', he⟩
    split at he
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨c', hc', rfl, fun hp => ?_, hcond.1, rfl, hcond.2.2⟩
      have := (reachB_iff _ _ _).2 ((inPast_iff_path S _ _).1 hp)
      rw [hcond.2.1] at this; cases this
    · cases he
  · rintro ⟨c', hc', rfl, hnp, hne, rfl, hps⟩
    refine ⟨c', hc', ?_⟩
    have hr : reachB (depPairs S) c.id c'.id = false := by
      cases h : reachB (depPairs S) c.id c'.id
      · rfl
      · exact absurd ((inPast_iff_path S _ _).2 ((reachB_iff _ _ _).1 h)) hnp
    rw [if_pos ⟨hne, hr, hps⟩]

/-- `staleBy` is nonempty exactly when the landing is stale. -/
theorem staleBy_iff {S : List (Change R)} {M : List ChangeId} {c : Change R} :
    staleBy S M c ≠ [] ↔ Stale (⟨S, M⟩ : Repo R) c := by
  constructor
  · intro h
    obtain ⟨⟨i, ps⟩, hx⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨c', hc', rfl, hnp, hne, rfl, hps⟩ := mem_staleBy.1 hx
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hps
    have hp' := List.mem_filter.1 hp
    exact ⟨c', hc', hnp, hne, p, hp'.1, by simpa using hp'.2⟩
  · rintro ⟨c', hc', hnp, hne, p, hp, hw⟩
    have hps : c.reads.filter (· ∈ c'.writes) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.2 ⟨hp, by simpa using hw⟩)
    exact List.ne_nil_of_mem (mem_staleBy.2 ⟨c', hc', rfl, hnp, hne, rfl, hps⟩)

/-! ### The landing report -/

theorem lastFlags_land {is : IS} {s : State repoB} (H : Rel is s) {i : ChangeId} {fs : List Flag}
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

/-- **The flags `mochi land` reports are the spec's** (`FlagsOK`: stale iff
`Stale`, conflicted iff `Conflicted`, clean iff neither), for landing `c` on
the repository with store `S` and `main` `M`. -/
theorem landReport_flags {S : List (Change R)} {M : List ChangeId} {c : Change R} {is : IS} {r : Report}
    (hc : c ∈ S) (h : landReport S M c = .ok (is, r)) : FlagsOK (⟨S, M⟩ : Repo R) c r.flags := by
  unfold landReport at h
  cases hrep : replay S M with
  | error e => rw [hrep] at h; cases h
  | ok s =>
  rw [hrep] at h
  dsimp only at h
  cases hl : s.land gate c.id none with
  | error e => rw [hl] at h; dsimp only at h; cases h
  | ok s' =>
  rw [hl] at h
  dsimp only at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  obtain ⟨t, H, I, -, hts, htm, -⟩ := replay_ok hrep
  obtain ⟨t', H', ht, -, -⟩ := land_step H I hl
  obtain ⟨c₀, hc₀, hid, fs, hok, hlast⟩ := land_flags gate.toExec I ht
  have heq : c₀ = c := Store.eq_of_key_eq I.ids hc₀ (hts ▸ hc) hid
  subst heq
  show FlagsOK _ _ (lastFlags s')
  rw [lastFlags_land H' hlast]
  have : t.repo = ⟨S, M⟩ := by show (⟨t.store, t.main⟩ : Repo R) = _; rw [hts, htm]
  rw [← this]; exact hok

/-- After `landReport`, the engine is the replay of the repository with `c` landed. -/
theorem landReport_replayed {S : List (Change R)} {M : List ChangeId} {c : Change R} {is : IS} {r : Report}
    (h : landReport S M c = .ok (is, r)) : Replayed is S (M ++ [c.id]) := by
  unfold landReport at h
  cases hrep : replay S M with
  | error e => rw [hrep] at h; cases h
  | ok s =>
  rw [hrep] at h
  dsimp only at h
  cases hl : s.land gate c.id none with
  | error e => rw [hl] at h; dsimp only at h; cases h
  | ok s' =>
  rw [hl] at h
  dsimp only at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  obtain ⟨t, H, I, E, hts, htm, L⟩ := replay_ok hrep
  obtain ⟨t', H', ht, hs', hm'⟩ := land_step H I hl
  exact ⟨t', H', (land_refines gate.toExec I ht).2, exec_snoc E (.land _ none ht), hs'.trans hts,
    by rw [hm', htm], lin_land I L ht⟩

theorem landReport_staleBy {S : List (Change R)} {M : List ChangeId} {c : Change R} {is : IS} {r : Report}
    (h : landReport S M c = .ok (is, r)) : r.staleBy = staleBy S M c := by
  unfold landReport at h
  cases hrep : replay S M with
  | error e => rw [hrep] at h; cases h
  | ok s =>
  rw [hrep] at h
  dsimp only at h
  cases hl : s.land gate c.id none with
  | error e => rw [hl] at h; dsimp only at h; cases h
  | ok s' => rw [hl] at h; dsimp only at h; cases h; rfl

theorem mem_conflictsOf {m : repoB.σ} {S : List (Change R)} (hm : RepK m S) {c : Change R} {p : Path} :
    p ∈ conflictsOf m c ↔ p ∈ c.writes ∧ ¬ (repoRegistry.kindOf p).Clean (view S p) := by
  unfold conflictsOf
  rw [List.mem_filter, mem_keys, Bool.not_eq_true', ← Bool.not_eq_true]
  exact and_congr_right fun _ => not_congr (repoB.clean_iff m S p hm)

/-- The paths a landing reports conflicted are exactly the paths it writes
whose content on `main` after it is not clean. -/
theorem mem_reportConflicts {S : List (Change R)} {M : List ChangeId} {c : Change R} {is : IS}
    {r : Report} (h : landReport S M c = .ok (is, r)) {p : Path} :
    p ∈ r.conflicts ↔ p ∈ c.writes ∧ ¬ (repoRegistry.kindOf p).Clean ((⟨S, M ++ [c.id]⟩ : Repo R).content p) := by
  obtain ⟨t, H, I, -, hts, htm, -⟩ := landReport_replayed h
  unfold landReport at h
  cases hrep : replay S M with
  | error e => rw [hrep] at h; cases h
  | ok s =>
  rw [hrep] at h
  dsimp only at h
  cases hl : s.land gate c.id none with
  | error e => rw [hl] at h; dsimp only at h; cases h
  | ok s' =>
  rw [hl] at h
  dsimp only at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  show p ∈ conflictsOf s'.content c ↔ _
  have hold : RepK s'.content t.repo.landed := by rw [H.content]; exact I.holds_now
  rw [mem_conflictsOf hold]
  have : t.repo = ⟨S, M ++ [c.id]⟩ := by show (⟨t.store, t.main⟩ : Repo R) = _; rw [hts, htm]
  rw [this]; rfl

/-! ### Queries -/

theorem mem_flagged {is : IS} {s : State repoB} (H : Rel is s) {i : ChangeId} {fs : List Flag}
    (h : (i, fs) ∈ flagged is) :
    ∃ k, ∃ hk : k < s.log.length, s.log[k].op = .land i fs ∧ Flag.clean ∉ fs := by
  unfold flagged at h
  obtain ⟨k, hk, he⟩ := List.mem_filterMap.1 h
  rw [List.mem_range, H.version] at hk
  obtain ⟨e, hke, hop, -⟩ := H.log k hk
  rw [hke] at he
  simp only at he
  split at he
  · next i' fs' hop' =>
    split at he
    · cases he
    · next hcl =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨k, hk, hop ▸ hop', hcl⟩
  · cases he

/-- **Flagged landings are the spec's.** Each (change, flags) `flagged`
lists for a replayed repository is a landing whose flags were `FlagsOK` when
it landed: on `main` as it was just before, with the store then. -/
theorem flagged_sound {S : List (Change R)} {M : List ChangeId} {is : IS} (h : replay S M = .ok is)
    {i : ChangeId} {fs : List Flag} (hf : (i, fs) ∈ flagged is) :
    Flag.clean ∉ fs ∧ ∃ c ∈ S, c.id = i ∧ ∃ M', M' ++ [i] <+: M ∧ ∃ S', S' <+: S ∧ c ∈ S' ∧
      FlagsOK (⟨S', M'⟩ : Repo R) c fs := by
  obtain ⟨s, H, I, E, hs, hm, L⟩ := replay_ok h
  obtain ⟨k, hk, hop, hcl⟩ := mem_flagged H hf
  have hk' : k < s.abs.log.length := by simpa [State.abs] using hk
  have hop' : s.abs.log[k].op = .land i fs := by simp [State.abs, hop]
  obtain ⟨c, hc, hci, j, hj, S', hS', hcS, hok⟩ := Forge.Engine.recorded_flags gate.toExec E k hk' i fs hop'
  refine ⟨hcl, c, hs ▸ hc, hci, (s.abs.log[j]'(by omega)).main, ?_, S', hs ▸ hS', hcS, hok⟩
  -- the landing's `main` extends the one before it, and is a prefix of today's
  subst hj
  have hch := L.chain j hk i fs hop
  rw [← hm]
  have := L.pre _ (List.getElem_mem hk)
  rw [hch] at this
  simpa [State.abs] using this

theorem mem_conflictsNow {is : IS} {s : State repoB} (H : Rel is s) {p : Path} :
    p ∈ conflictsNow is ↔ p ∈ Forge.Engine.conflicts s := by
  unfold conflictsNow Forge.Engine.conflicts
  rw [H.store, H.main, H.content]
  rfl

/-- **`mochi conflicts` lists exactly the conflicted paths on `main`**: those
some landed change writes whose Level A content is not clean. -/
theorem conflictsNow_iff {S : List (Change R)} {M : List ChangeId} {is : IS} (h : replay S M = .ok is)
    {p : Path} :
    p ∈ conflictsNow is ↔ (∃ c ∈ (⟨S, M⟩ : Repo R).landed, p ∈ c.writes) ∧
      ¬ (repoRegistry.kindOf p).Clean ((⟨S, M⟩ : Repo R).content p) := by
  obtain ⟨s, H, I, -, hs, hm, -⟩ := replay_ok h
  rw [mem_conflictsNow H, Forge.Engine.mem_conflicts I]
  have : s.repo = ⟨S, M⟩ := by show (⟨s.store, s.main⟩ : Repo R) = _; rw [hs, hm]
  rw [this]

end Mochi.Impl.Agent
