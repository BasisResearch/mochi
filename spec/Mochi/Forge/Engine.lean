import Mochi.Impl.Landing
import Mochi.Forge.Facts

/-!
# Forge API over the landing engine (C8)

Typed queries over the state of the proved landing engine
(`Impl/Landing.lean`, `State B`), each proved against Level B
(`Spec/Landing.lean`, `Spec/Facts.lean`) through the engine's abstraction
`State.abs`/`State.repo` and its invariant `Inv` (which holds of every state
the engine reaches from `init`: `exec_refines`).

* `changes`: every submitted change with its dependencies, read and write
  sets, provenance (`Meta`: agent and intent) and whether it is on `main`
  (`mem_changes`).
* `landings`: the landings recorded in the op log with their flags
  (`mem_landings`). `FlagsRecorded` is the spec's statement that every
  recorded flag list was `FlagsOK` when it was recorded, against the store as
  it was then (a prefix of today's) and the `main` just before; it holds
  along every `LRun` from `LRepo.init` (`LRun.flagsRecorded`), hence on every
  engine state (`recorded_flags`). `staleLandings`/`conflictedLandings`
  filter it (`staleLandings_sound`, `conflictedLandings_sound`).
* `conflicts`: the paths written by landed changes whose content on `main`
  is not clean (`mem_conflicts`).
* `preview`/`pending`: what landing a submitted change now would do: missing,
  already landed, blocked on a dependency, or ready with the exact flags the
  landing would record and whether the gate allows it (`preview_ready`,
  `preview_blocked`, `preview_land`: a ready, allowed preview lands and
  records exactly the previewed flags).
* `obligationsNow`, `gateReportFor`: P6 obligations on `main`, and the proof
  gate's report for landing a pending change, given an executable extractor
  that agrees with the spec extractor up to membership (the hypothesis of
  `ExecGate.facts`): `mem_obligationsNow`, `gateReportFor_ok`,
  `gateReportFor_mem`.
-/

namespace Mochi.Forge.Engine

open Mochi.Impl Mochi.Impl.State Mochi.LeanFacts

variable {R : Registry} {B : Backend R}

/-! ## Changes -/

/-- One change as the forge shows it. -/
structure ChangeInfo where
  id : ChangeId
  deps : List ChangeId
  reads : List Path
  writes : List Path
  agent : String
  intent : String
  landed : Bool

def ChangeInfo.of (main : List ChangeId) (c : Change R) : ChangeInfo :=
  ⟨c.id, c.deps, c.reads, c.writes, c.info.agent, c.info.intent, decide (c.id ∈ main)⟩

def changes (s : State B) : List ChangeInfo := s.store.map (ChangeInfo.of s.main)

/-! ## Recorded landings and their flags -/

/-- The landings in the op log: (log index, change, flags). -/
def landings (s : State B) : List (Nat × ChangeId × List Flag) :=
  s.log.zipIdx.filterMap fun (e, k) =>
    match e.op with
    | .land i fs => some (k, i, fs)
    | _ => none

def staleLandings (s : State B) : List (Nat × ChangeId) :=
  (landings s).filterMap fun (k, i, fs) => if Flag.stale ∈ fs then some (k, i) else none

def conflictedLandings (s : State B) : List (Nat × ChangeId) :=
  (landings s).filterMap fun (k, i, fs) => if Flag.conflicted ∈ fs then some (k, i) else none

/-- Spec: every landing recorded in the log carries the flags Level B
prescribes for it at the moment it landed: `main` was the one recorded just
before, and the store was a prefix of today's store. -/
def FlagsRecorded (r : LRepo R) : Prop :=
  ∀ k (hk : k < r.log.length) i fs, r.log[k].op = .land i fs →
    ∃ c ∈ r.repo.store, c.id = i ∧ ∃ j, ∃ hj : j + 1 = k, ∃ S, S <+: r.repo.store ∧ c ∈ S ∧
      FlagsOK ⟨S, (r.log[j]'(by omega)).main⟩ c fs

/-! ## Conflicts on main -/

/-- Paths written by landed changes whose content is not clean. -/
def conflicts (s : State B) : List Path :=
  (s.repo.landed.flatMap (·.writes)).eraseDups.filter fun p => !B.clean s.content p

/-! ## Landing previews -/

inductive Preview where
  /-- No submitted change has this id. -/
  | missing
  | landed
  /-- Dependency `d` has not landed. -/
  | blocked (d : ChangeId)
  /-- Landing now records `flags`; `gate` says whether the gate allows it. -/
  | ready (flags : List Flag) (gate : Bool)
  deriving DecidableEq

def preview {g : Gate R} (G : ExecGate B g) (s : State B) (i : ChangeId) : Preview :=
  match s.store.find? (·.id == i) with
  | none => .missing
  | some c =>
    if decide (i ∈ s.main) then .landed else
    match c.deps.find? (fun d => !decide (d ∈ s.main)) with
    | some d => .blocked d
    | none =>
      let content' := B.add s.content c
      .ready (State.flags (s.staleB c) (conflictedB content' c))
        (G.check s.store s.main s.content (s.main ++ [i]) content')

/-- Every submitted change not on `main`, with its preview. -/
def pending {g : Gate R} (G : ExecGate B g) (s : State B) : List (ChangeId × Preview) :=
  (s.store.filter fun c => !decide (c.id ∈ s.main)).map fun c => (c.id, preview G s c.id)

/-! ## Facts on main -/

section Facts

variable (extB : B.σ → Facts)

def obligationsNow (s : State B) : Facts := obligations (extB s.content)

/-- The proof gate's report for landing change `i` now (`none` if `i` is not
submitted). -/
def gateReportFor (pol : Policy) [DecidablePred pol.approved] (s : State B) (i : ChangeId) :
    Option GateReport :=
  (s.store.find? (·.id == i)).map fun c =>
    gateReport pol (extB s.content) (extB (B.add s.content c))

end Facts

/-! ## Specifications -/

theorem find_some {S : List (Change R)} {i : ChangeId} {c : Change R}
    (h : S.find? (·.id == i) = some c) : c ∈ S ∧ c.id = i :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem deps_none {c : Change R} {m : List ChangeId}
    (h : c.deps.find? (fun d => !decide (d ∈ m)) = none) : ∀ d ∈ c.deps, d ∈ m := by
  intro d hd
  have := List.find?_eq_none.1 h d hd
  simpa using this

theorem preview_ready_data {g : Gate R} {G : ExecGate B g} {s : State B} {i : ChangeId}
    {fs : List Flag} {ok : Bool} (h : preview G s i = .ready fs ok) :
    ∃ c, s.store.find? (·.id == i) = some c ∧ i ∉ s.main ∧
      c.deps.find? (fun d => !decide (d ∈ s.main)) = none ∧
      fs = State.flags (s.staleB c) (conflictedB (B.add s.content c) c) ∧
      ok = G.check s.store s.main s.content (s.main ++ [i]) (B.add s.content c) := by
  unfold preview at h
  split at h
  · cases h
  · rename_i c hf
    split at h
    · cases h
    · rename_i hn
      split at h
      · cases h
      · rename_i hd
        cases h
        exact ⟨c, hf, by simpa using hn, hd, rfl, rfl⟩

/-- `FlagsRecorded` survives appending one log entry, given the new entry's
own obligation. -/
theorem flagsRecorded_extend {r r' : LRepo R} (h : FlagsRecorded r) (e : LogEntry)
    (hl : r'.log = r.log ++ [e]) (hs : r.repo.store <+: r'.repo.store)
    (he : ∀ i fs, e.op = .land i fs → ∃ c ∈ r'.repo.store, c.id = i ∧ ∃ j, ∃ hj : j + 1 = r.log.length,
      ∃ S, S <+: r'.repo.store ∧ c ∈ S ∧ FlagsOK ⟨S, (r.log[j]'(by omega)).main⟩ c fs) :
    FlagsRecorded r' := by
  obtain ⟨repo', log'⟩ := r'
  simp only at hl hs he
  subst hl
  intro k hk i fs hop
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < r.log.length
  · rw [List.getElem_append_left hlt] at hop
    obtain ⟨c, hc, hci, j, hj, S, hS, hcS, hok⟩ := h k hlt i fs hop
    refine ⟨c, hs.subset hc, hci, j, hj, S, hS.trans hs, hcS, ?_⟩
    simp only
    rw [List.getElem_append_left (by omega)]
    exact hok
  · have hk' : k = r.log.length := by omega
    subst hk'
    rw [List.getElem_append_right (Nat.le_refl _)] at hop
    simp only [Nat.sub_self, List.getElem_cons_zero] at hop
    obtain ⟨c, hc, hci, j, hj, S, hS, hcS, hok⟩ := he i fs hop
    refine ⟨c, hc, hci, j, hj, S, hS, hcS, ?_⟩
    simp only
    rw [List.getElem_append_left (by omega)]
    exact hok


theorem mem_changes {s : State B} {x : ChangeInfo} :
    x ∈ changes s ↔ ∃ c ∈ s.repo.store, x = ChangeInfo.of s.repo.main c := by
  simp [changes, State.repo, eq_comm]
theorem ChangeInfo.of_landed {m : List ChangeId} {c : Change R} :
    (ChangeInfo.of m c).landed = true ↔ c.id ∈ m := by
  simp [ChangeInfo.of]
theorem mem_landings {s : State B} {k : Nat} {i : ChangeId} {fs : List Flag} :
    (k, i, fs) ∈ landings s ↔ ∃ hk : k < s.abs.log.length, s.abs.log[k].op = .land i fs := by
  simp only [landings, List.mem_filterMap, State.abs, List.length_map, List.getElem_map]
  constructor
  · rintro ⟨⟨e, k'⟩, hm, he⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp only at hm he
    split at he
    · rename_i i' fs' hop
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hk, hkk⟩ := List.getElem?_eq_some_iff.1 hm
      exact ⟨hk, by rw [hkk, hop]⟩
    · cases he
  · rintro ⟨hk, hop⟩
    refine ⟨(s.log[k], k), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk), ?_⟩
    simp only [hop]
theorem FlagsRecorded.init : FlagsRecorded (LRepo.init : LRepo R) := by
  intro k hk i fs hop
  have : k = 0 := by simp [LRepo.init] at hk; omega
  subst this
  simp [LRepo.init] at hop
theorem LStep.flagsRecorded {g : Gate R} {r r' : LRepo R} (I : LInv r) (st : LStep g r r')
    (h : FlagsRecorded r) : FlagsRecorded r' := by
  cases st with
  | submit c fresh =>
    exact flagsRecorded_extend h _ rfl (List.prefix_append _ _) (fun i fs hop => by cases hop)
  | land c hc hn deps ok fs hf =>
    refine flagsRecorded_extend h _ rfl (List.prefix_refl _) (fun i fs' hop => ?_)
    simp only [LogOp.land.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨e, he, hm⟩ := I.last
    have hlen : 0 < r.log.length := List.length_pos_of_mem (List.mem_of_getLast? he)
    refine ⟨c, hc, rfl, r.log.length - 1, by omega, r.repo.store, List.prefix_refl _, hc, ?_⟩
    have hlast : r.log[r.log.length - 1] = e := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at he
      exact Option.some.inj he
    simp only [hlast, hm]
    exact hf
  | restore k hk ok =>
    exact flagsRecorded_extend h _ rfl (List.prefix_refl _) (fun i fs hop => by cases hop)
theorem LRun.flagsRecorded {g : Gate R} {r r' : LRepo R} (I : LInv r) (run : LRun g r r')
    (h : FlagsRecorded r) : FlagsRecorded r' := by
  induction run with
  | refl => exact h
  | step st _ ih => exact ih (st.inv I) (LStep.flagsRecorded I st h)
/-- Every flag list in the engine's log was the spec's when it was recorded. -/
theorem recorded_flags {g : Gate R} (G : ExecGate B g) {s : State B}
    (run : Exec G State.init s) : FlagsRecorded s.abs := by
  have hr := (exec_refines G inv_init run).1
  exact LRun.flagsRecorded (inv_abs inv_init) hr FlagsRecorded.init
theorem staleLandings_sound {g : Gate R} (G : ExecGate B g) {s : State B}
    (run : Exec G State.init s) {k : Nat} {i : ChangeId} (h : (k, i) ∈ staleLandings s) :
    ∃ c ∈ s.store, c.id = i ∧ ∃ j, ∃ hj : j < s.abs.log.length, j + 1 = k ∧ ∃ S, S <+: s.store ∧
      c ∈ S ∧ Stale ⟨S, s.abs.log[j].main⟩ c := by
  unfold staleLandings at h
  obtain ⟨⟨k', i', fs⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · rename_i hfl
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hk, hop⟩ := mem_landings.1 hm
    obtain ⟨c, hc, hci, j, hj, S, hS, hcS, hok⟩ := recorded_flags G run k' hk i' fs hop
    exact ⟨c, hc, hci, j, by omega, hj, S, hS, hcS, hok.stale.1 hfl⟩
  · cases he
theorem conflictedLandings_sound {g : Gate R} (G : ExecGate B g) {s : State B}
    (run : Exec G State.init s) {k : Nat} {i : ChangeId} (h : (k, i) ∈ conflictedLandings s) :
    ∃ c ∈ s.store, c.id = i ∧ ∃ j, ∃ hj : j < s.abs.log.length, j + 1 = k ∧ ∃ S, S <+: s.store ∧
      c ∈ S ∧ Conflicted ⟨S, s.abs.log[j].main⟩ c := by
  unfold conflictedLandings at h
  obtain ⟨⟨k', i', fs⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · rename_i hfl
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hk, hop⟩ := mem_landings.1 hm
    obtain ⟨c, hc, hci, j, hj, S, hS, hcS, hok⟩ := recorded_flags G run k' hk i' fs hop
    exact ⟨c, hc, hci, j, by omega, hj, S, hS, hcS, hok.conflicted.1 hfl⟩
  · cases he
theorem mem_conflicts {s : State B} (I : Inv s) {p : Path} :
    p ∈ conflicts s ↔
      (∃ c ∈ s.repo.landed, p ∈ c.writes) ∧ ¬ (R.kindOf p).Clean (s.repo.content p) := by
  unfold conflicts
  rw [List.mem_filter, List.mem_eraseDups, List.mem_flatMap, Bool.not_eq_true',
    ← Bool.not_eq_true, B.clean_iff _ _ p I.holds_now]
  rfl
theorem preview_missing {g : Gate R} (G : ExecGate B g) {s : State B} {i : ChangeId} :
    preview G s i = .missing ↔ i ∉ s.store.map (·.id) := by
  unfold preview
  constructor
  · intro h hi
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
    have hs : (s.store.find? (·.id == c.id)).isSome :=
      List.find?_isSome.2 ⟨c, hc, by simp⟩
    split at h
    · rename_i hf; rw [hf] at hs; cases hs
    · split at h
      · cases h
      · split at h <;> cases h
  · intro hi
    have : s.store.find? (·.id == i) = none := List.find?_eq_none.2 fun c hc he =>
      hi (List.mem_map.2 ⟨c, hc, by simpa using he⟩)
    rw [this]
theorem preview_landed {g : Gate R} (G : ExecGate B g) {s : State B} {i : ChangeId}
    (h : preview G s i = .landed) : i ∈ s.main := by
  unfold preview at h
  split at h
  · cases h
  · split at h
    · rename_i hn; simpa using hn
    · split at h <;> cases h
theorem preview_blocked {g : Gate R} (G : ExecGate B g) {s : State B} {i d : ChangeId}
    (h : preview G s i = .blocked d) :
    ∃ c ∈ s.store, c.id = i ∧ i ∉ s.main ∧ d ∈ c.deps ∧ d ∉ s.main := by
  unfold preview at h
  split at h
  · cases h
  · rename_i c hf
    split at h
    · cases h
    · rename_i hn
      split at h
      · rename_i d' hd
        cases h
        obtain ⟨hc, rfl⟩ := find_some hf
        have hm := List.mem_of_find?_eq_some hd
        have hp := List.find?_some hd
        exact ⟨c, hc, rfl, by simpa using hn, hm, by simpa using hp⟩
      · cases h
theorem preview_ready {g : Gate R} (G : ExecGate B g) {s : State B} (I : Inv s) {i : ChangeId}
    {fs : List Flag} {ok : Bool} (h : preview G s i = .ready fs ok) :
    ∃ c ∈ s.store, c.id = i ∧ i ∉ s.main ∧ (∀ d ∈ c.deps, d ∈ s.main) ∧
      FlagsOK s.repo c fs ∧ (ok = true ↔ g s.repo { s.repo with main := s.main ++ [i] }) := by
  obtain ⟨c, hf, hn, hd, rfl, rfl⟩ := preview_ready_data h
  obtain ⟨hc, rfl⟩ := find_some hf
  have deps := deps_none hd
  have hadd := holds_add I.ids I.holds_now hc hn
  exact ⟨c, hc, rfl, hn, deps, flags_ok (I.staleB_iff hc deps) (conflictedB_iff hadd),
    G.check_iff _ _ _ _ _ I.holds_now hadd⟩
/-- Whenever a change is landable (submitted, not landed, dependencies
landed), the preview is `ready`. -/
theorem preview_complete {g : Gate R} (G : ExecGate B g) {s : State B} (I : Inv s)
    {c : Change R} (hc : c ∈ s.store) (hn : c.id ∉ s.main) (deps : ∀ d ∈ c.deps, d ∈ s.main) :
    ∃ fs ok, preview G s c.id = .ready fs ok := by
  have hd : c.deps.find? (fun d => !decide (d ∈ s.main)) = none :=
    List.find?_eq_none.2 fun d hdm => by simp [deps d hdm]
  unfold preview
  simp only [find_id I.ids hc, hn, decide_false, hd]
  exact ⟨_, _, rfl⟩
/-- A ready preview the gate allows lands, and records exactly its flags. -/
theorem preview_land {g : Gate R} (G : ExecGate B g) {s : State B} {i : ChangeId}
    {fs : List Flag} (h : preview G s i = .ready fs true) :
    ∃ s', s.land G i (some s.version) = .ok s' ∧
      s'.log.getLast?.map (·.op) = some (.land i fs) := by
  obtain ⟨c, hf, hn, hd, rfl, hok⟩ := preview_ready_data h
  unfold State.land
  simp only [casOk, BEq.rfl, Bool.not_true, Bool.false_eq_true, ite_false, hf, hn, decide_false, hd,
    ← hok]
  exact ⟨_, rfl, by simp⟩
theorem mem_pending {g : Gate R} (G : ExecGate B g) {s : State B} {i : ChangeId} {p : Preview} :
    (i, p) ∈ pending G s ↔ ∃ c ∈ s.store, c.id = i ∧ i ∉ s.main ∧ p = preview G s i := by
  simp only [pending, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
    Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨hc, hn⟩, rfl, rfl⟩; exact ⟨c, hc, rfl, hn, rfl⟩
  · rintro ⟨c, hc, rfl, hn, rfl⟩; exact ⟨c, ⟨hc, hn⟩, rfl, rfl⟩
section FactsSpec

variable {extract : Repo R → Facts} {extB : B.σ → Facts}
  (hx : ∀ s r, Holds B s r → ∀ d, d ∈ extB s ↔ d ∈ extract r)

include hx

theorem mem_obligationsNow {s : State B} (I : Inv s) {d : Decl} :
    d ∈ obligationsNow extB s ↔ d ∈ extract s.repo ∧ LeanFacts.sorryAx ∈ d.axioms := by
  rw [obligationsNow, mem_obligations, hx _ _ I.holds_now]
/-- The report for landing a submitted, unlanded change is empty iff the spec
proof gate allows the landing. -/
theorem gateReportFor_ok {pol : Policy} [DecidablePred pol.approved] {s : State B} (I : Inv s)
    {c : Change R} (hc : c ∈ s.store) (hn : c.id ∉ s.main) :
    ∃ rep, gateReportFor extB pol s c.id = some rep ∧
      (rep.ok = true ↔ gate extract pol s.repo { s.repo with main := s.main ++ [c.id] }) := by
  refine ⟨gateReport pol (extB s.content) (extB (B.add s.content c)),
    by simp [gateReportFor, find_id I.ids hc], ?_⟩
  rw [gateReport_ok_iff]
  exact ProofGate.congr (hx _ _ I.holds_now) (hx _ _ (holds_add I.ids I.holds_now hc hn))
/-- Each list in the report is exactly the spec's counterexamples. -/
theorem gateReportFor_mem {pol : Policy} [DecidablePred pol.approved] {s : State B} (I : Inv s)
    {c : Change R} (hc : c ∈ s.store) (hn : c.id ∉ s.main) {rep : GateReport}
    (h : gateReportFor extB pol s c.id = some rep) :
    let before := extract s.repo
    let after := extract { s.repo with main := s.main ++ [c.id] }
    (∀ n, n ∈ rep.pinned ↔ n ∈ pol.pinned ∧ (∃ d ∈ before, d.name = n ∧
        ¬ ∃ d' ∈ after, d'.name = n ∧ d'.stmtHash = d.stmtHash) ∧ ¬ pol.approved n) ∧
    (∀ n ax, (n, ax) ∈ rep.axioms ↔ ∃ d' ∈ after, d'.name = n ∧ ax ∈ d'.axioms ∧
        ¬ (∃ d ∈ before, d.name = n ∧ ax ∈ d.axioms) ∧
        ¬ (ax ∈ stdAxioms ∧ ax ≠ LeanFacts.sorryAx) ∧ ¬ pol.approved n) ∧
    (∀ n, n ∈ rep.lost ↔ ∃ d ∈ before, d.name = n ∧ d.isTheorem = true ∧ LeanFacts.sorryAx ∉ d.axioms ∧
        ¬ (∃ d' ∈ after, d'.name = n ∧ d'.isTheorem = true ∧ LeanFacts.sorryAx ∉ d'.axioms) ∧
        ¬ pol.approved n) := by
  simp only [gateReportFor, find_id I.ids hc, Option.map_some, Option.some.injEq] at h
  subst h
  have hb := hx _ _ I.holds_now
  have ha := hx _ _ (holds_add I.ids I.holds_now hc hn)
  refine ⟨fun n => ?_, fun n ax => ?_, fun n => ?_⟩
  · simp only [gateReport, mem_pinnedViolations, hb, ha]; rfl
  · simp only [gateReport, mem_axiomViolations, hb, ha]; rfl
  · simp only [gateReport, mem_lossViolations, hb, ha]; rfl
end FactsSpec

end Mochi.Forge.Engine
