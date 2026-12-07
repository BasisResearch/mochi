import Mochi.Spec.Facts
import Mochi.Store.Snapshot

/-!
# M1: the executable landing engine

An executable implementation of Level B with the T11 op log
(`Spec/Landing.lean`): submit, CAS landing with stale and conflict flags
recorded in the log, gates, and restore/undo.

The engine is generic in two interfaces, each related to the spec by a law:

* `Backend`: how content is kept. `add` lands one change's ops; `Rep s S`
  says `s` is the content of the change set `S` (only membership in `S`
  matters, and adding `c` to the content of `S` gives the content of
  `S ++ [c]`); `clean` decides `Kind.Clean` of the Level A view. Instances:
  `Backend.spec` (the Level A view itself) and `Backend.ofMerge` (one
  snapshot per path, joined with each landing, as in `Store/Snapshot.lean`).
  m1-core's incremental graggle store is a further instance.
* `ExecGate`: a gate decided on implementation data, equivalent to a spec
  `Gate` whenever the content it is given is the spec content. Instances:
  any decidable gate, and the proof gate P1-P3 over a facts extractor that
  factors through content (D1).

State: the store, `main`, the current content, a cache of each landed
change's causal past (so `Stale` is decided without recomputing a closure),
and the op log, whose entries keep the content after each op (so restore is
a lookup).

Theorems:
* `submit_refines`, `land_refines`, `restore_refines`, `undo_refines`:
  every successful operation is an `LStep` of the abstraction, and the
  invariant `Inv` is preserved. In particular the flags a landing records
  satisfy `FlagsOK`: stale exactly when `Stale`, conflicted exactly when
  `Conflicted`.
* `land_complete`, `restore_complete`: whenever the spec step is enabled,
  the engine performs it.
* `exec_refines`: every run of the engine is an `LRun`; with
  `exec_proofGate`, P1-P3 hold along every run of the engine.

Brute-force evidence: `tools/land_check.py`.
-/

namespace Mochi.Impl

open Mochi.LeanFacts

variable {R : Registry}

/-- How content is kept, with its abstraction to Level A change sets. -/
structure Backend (R : Registry) where
  σ : Type
  empty : σ
  add : σ → Change R → σ
  clean : σ → Path → Bool
  /-- `Rep s S`: `s` is the content of the changes `S`. Used only in proofs. -/
  Rep : σ → List (Change R) → Prop
  rep_empty : Rep empty []
  rep_add : ∀ s S c, Rep s S → Rep (add s c) (S ++ [c])
  rep_congr : ∀ s S S', Rep s S → (∀ x, x ∈ S ↔ x ∈ S') → Rep s S'
  clean_iff : ∀ s S p, Rep s S → (clean s p = true ↔ (R.kindOf p).Clean (view S p))

variable {B : Backend R}

/-- `s` holds the content of `r`. -/
def Holds (B : Backend R) (s : B.σ) (r : Repo R) : Prop := B.Rep s r.landed

/-- A gate decided on implementation data. It may look at the store, both
`main`s and both contents, and must agree with `g` whenever the contents are
right. -/
structure ExecGate (B : Backend R) (g : Gate R) where
  check : List (Change R) → List ChangeId → B.σ → List ChangeId → B.σ → Bool
  check_iff : ∀ store m s m' s', Holds B s ⟨store, m⟩ → Holds B s' ⟨store, m'⟩ →
    (check store m s m' s' = true ↔ g ⟨store, m⟩ ⟨store, m'⟩)

structure Entry (B : Backend R) where
  op : LogOp
  main : List ChangeId
  content : B.σ

structure State (B : Backend R) where
  store : List (Change R)
  main : List ChangeId
  content : B.σ
  /-- `(i, ps)`: `ps` is the causal past of landed change `i`. -/
  past : List (ChangeId × List ChangeId)
  log : List (Entry B)

inductive Err where
  | duplicate
  | casMismatch
  | missing
  | alreadyLanded
  | depMissing (d : ChangeId)
  | gateRefused
  | badIndex
  | nothingToUndo
  deriving DecidableEq, Repr

namespace State

def init : State B := ⟨[], [], B.empty, [], [⟨.init, [], B.empty⟩]⟩

def repo (s : State B) : Repo R := ⟨s.store, s.main⟩

def abs (s : State B) : LRepo R := ⟨s.repo, s.log.map fun e => ⟨e.op, e.main⟩⟩

/-- CAS token: the number of ops so far. It only grows. -/
def version (s : State B) : Nat := s.log.length

def casOk (s : State B) : Option Nat → Bool
  | none => true
  | some v => v == s.version

def lookupPast (past : List (ChangeId × List ChangeId)) (i : ChangeId) : List ChangeId :=
  ((past.find? (·.1 == i)).map (·.2)).getD []

/-- The causal past of a change whose dependencies have all landed. -/
def pastOf (s : State B) (c : Change R) : List ChangeId :=
  c.deps.flatMap fun d => d :: lookupPast s.past d

def staleB (s : State B) (c : Change R) : Bool :=
  let ps := s.pastOf c
  s.repo.landed.any fun c' =>
    decide (c'.id ∉ ps) && decide (c'.id ≠ c.id) && c.reads.any fun p => decide (p ∈ c'.writes)

def conflictedB (content : B.σ) (c : Change R) : Bool :=
  c.writes.any fun p => !B.clean content p

def flags (st kf : Bool) : List Flag :=
  (if st then [.stale] else []) ++ (if kf then [.conflicted] else []) ++
    (if !st && !kf then [.clean] else [])

def submit (s : State B) (c : Change R) : Except Err (State B) :=
  if s.store.any (·.id == c.id) then .error .duplicate
  else .ok { s with store := s.store ++ [c], log := s.log ++ [⟨.submit c.id, s.main, s.content⟩] }

/-- Land change `i`, if `main` is still at version `expect` (CAS). -/
def land {g : Gate R} (G : ExecGate B g) (s : State B) (i : ChangeId) (expect : Option Nat) :
    Except Err (State B) :=
  if !s.casOk expect then .error .casMismatch else
  match s.store.find? (·.id == i) with
  | none => .error .missing
  | some c =>
    if decide (i ∈ s.main) then .error .alreadyLanded else
    match c.deps.find? (fun d => !decide (d ∈ s.main)) with
    | some d => .error (.depMissing d)
    | none =>
      let content' := B.add s.content c
      let main' := s.main ++ [i]
      if !G.check s.store s.main s.content main' content' then .error .gateRefused else
      let fs := flags (s.staleB c) (conflictedB content' c)
      .ok { s with
        main := main'
        content := content'
        past := (i, s.pastOf c) :: s.past
        log := s.log ++ [⟨.land i fs, main', content'⟩] }

/-- Restore `main` (and its content) to log entry `k`, if `main` is still at
version `expect`. -/
def restore {g : Gate R} (G : ExecGate B g) (s : State B) (k : Nat) (expect : Option Nat) :
    Except Err (State B) :=
  if !s.casOk expect then .error .casMismatch else
  match s.log[k]? with
  | none => .error .badIndex
  | some e =>
    if !G.check s.store s.main s.content e.main e.content then .error .gateRefused else
    .ok { s with
      main := e.main
      content := e.content
      log := s.log ++ [⟨.restore k, e.main, e.content⟩] }

/-- Undo the last op: restore the entry before it. -/
def undo {g : Gate R} (G : ExecGate B g) (s : State B) (expect : Option Nat) :
    Except Err (State B) :=
  if s.log.length < 2 then .error .nothingToUndo else s.restore G (s.log.length - 2) expect

end State

/-! ## The invariant -/

structure Inv (s : State B) : Prop where
  ids : (s.store.map (·.id)).Nodup
  last : ∃ e, s.log.getLast? = some e ∧ e.main = s.main ∧ e.content = s.content
  sub : ∀ e ∈ s.log, ∀ i ∈ e.main, i ∈ s.store.map (·.id)
  holds : ∀ e ∈ s.log, Holds B e.content ⟨s.store, e.main⟩
  /-- Every id on a recorded `main` has a cached past. -/
  cached : ∀ e ∈ s.log, ∀ i ∈ e.main, ∃ ps, (i, ps) ∈ s.past
  /-- Cached pasts are exact, and name only submitted changes. -/
  past : ∀ q ∈ s.past, q.1 ∈ s.store.map (·.id) ∧ ∀ d, d ∈ q.2 ↔ InPast s.store q.1 d
  past_sub : ∀ q ∈ s.past, ∀ d ∈ q.2, d ∈ s.store.map (·.id)

/-! ## Lemmas -/

namespace State

theorem repo_landed_mem {s : State B} {x : Change R} :
    x ∈ s.repo.landed ↔ x ∈ s.store ∧ x.id ∈ s.main := Store.mem_landed

theorem InPast.mono {S S' : List (Change R)} (h : ∀ c ∈ S, c ∈ S') {a b : ChangeId}
    (hp : InPast S a b) : InPast S' a b := by
  induction hp with
  | dep hc hd => exact .dep (h _ hc) hd
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Adding a fresh change does not extend a causal past that is closed in `S`. -/
theorem InPast.of_append {S : List (Change R)} {c : Change R} {i : ChangeId}
    (hi : i ∈ S.map (·.id)) (hcl : ∀ x, InPast S i x → x ∈ S.map (·.id))
    (fresh : c.id ∉ S.map (·.id)) {x : ChangeId} (h : InPast (S ++ [c]) i x) : InPast S i x := by
  have key : ∀ {a x}, InPast (S ++ [c]) a x → (a = i ∨ InPast S i a) → InPast S i x := by
    intro a x h
    induction h with
    | @dep c₀ d hc hd =>
      intro ha
      rcases List.mem_append.1 hc with hc | hc
      · rcases ha with ha | ha
        · exact ha ▸ .dep hc hd
        · exact .trans ha (.dep hc hd)
      · rw [List.mem_singleton.1 hc] at ha hd
        rcases ha with ha | ha
        · exact absurd (ha ▸ hi) fresh
        · exact absurd (hcl _ ha) fresh
    | trans _ _ ih₁ ih₂ => exact fun ha => ih₂ (.inr (ih₁ ha))
  exact key h (.inl rfl)

theorem casOk_iff {s : State B} {e : Option Nat} : s.casOk e = true ↔ ∀ v, e = some v → v = s.version := by
  cases e <;> simp [casOk]

theorem find_id {S : List (Change R)} (hids : (S.map (·.id)).Nodup) {c : Change R} (hc : c ∈ S) :
    S.find? (·.id == c.id) = some c := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := (·.id == c.id))).2 ⟨c, hc, beq_iff_eq.2 rfl⟩)
  have h₁ := List.mem_of_find?_eq_some hc'
  have h₂ := List.find?_some hc'
  rw [hc']
  simp only [beq_iff_eq] at h₂
  exact congrArg some (Store.eq_of_key_eq hids h₁ hc h₂)

theorem land_ok {g : Gate R} {G : ExecGate B g} {s s' : State B} {i : ChangeId} {e : Option Nat}
    (h : s.land G i e = .ok s') :
    ∃ c, c ∈ s.store ∧ c.id = i ∧ i ∉ s.main ∧ (∀ d ∈ c.deps, d ∈ s.main) ∧
      G.check s.store s.main s.content (s.main ++ [i]) (B.add s.content c) = true ∧
      s' = { s with
        main := s.main ++ [i]
        content := B.add s.content c
        past := (i, s.pastOf c) :: s.past
        log := s.log ++ [⟨.land i (flags (s.staleB c) (conflictedB (B.add s.content c) c)),
          s.main ++ [i], B.add s.content c⟩] } := by
  unfold State.land at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i c hc
  split at h
  · cases h
  rename_i hn
  split at h
  · cases h
  rename_i hd
  dsimp only at h
  split at h
  · cases h
  rename_i hg
  refine ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc,
    by simpa using hn, ?_, by simpa using hg, (Except.ok.inj h).symm⟩
  intro d hdm
  have := List.find?_eq_none.1 hd d hdm
  simpa using this

theorem restore_ok {g : Gate R} {G : ExecGate B g} {s s' : State B} {k : Nat} {e : Option Nat}
    (h : s.restore G k e = .ok s') :
    ∃ hk : k < s.log.length,
      G.check s.store s.main s.content s.log[k].main s.log[k].content = true ∧
      s' = { s with
        main := s.log[k].main
        content := s.log[k].content
        log := s.log ++ [⟨.restore k, s.log[k].main, s.log[k].content⟩] } := by
  unfold State.restore at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i en he
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 he
  split at h
  · cases h
  rename_i hg
  exact ⟨hk, by simpa using hg, (Except.ok.inj h).symm⟩

theorem flags_ok {r : Repo R} {c : Change R} {st kf : Bool} (hs : st = true ↔ Stale r c)
    (hk : kf = true ↔ Conflicted r c) : FlagsOK r c (flags st kf) := by
  cases st <;> cases kf <;> simp only [Bool.false_eq_true, false_iff, true_iff] at hs hk <;>
    constructor <;> simp [flags, hs, hk]

theorem mem_lookupPast {past : List (ChangeId × List ChangeId)} {i x : ChangeId}
    (h : x ∈ lookupPast past i) : ∃ q ∈ past, q.1 = i ∧ x ∈ q.2 := by
  unfold lookupPast at h
  cases hf : past.find? (·.1 == i) with
  | none => rw [hf] at h; cases h
  | some q =>
    rw [hf] at h
    exact ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, h⟩

end State

open State

theorem Inv.holds_now {s : State B} (I : Inv s) : Holds B s.content s.repo := by
  obtain ⟨e, he, hm, hc⟩ := I.last
  have := I.holds e (List.mem_of_getLast? he)
  rw [hm, hc] at this
  exact this

theorem Inv.main_sub {s : State B} (I : Inv s) : ∀ i ∈ s.main, i ∈ s.store.map (·.id) := by
  obtain ⟨e, he, hm, -⟩ := I.last
  intro i hi
  exact I.sub e (List.mem_of_getLast? he) i (hm ▸ hi)

theorem Inv.cached_main {s : State B} (I : Inv s) : ∀ i ∈ s.main, ∃ ps, (i, ps) ∈ s.past := by
  obtain ⟨e, he, hm, -⟩ := I.last
  intro i hi
  exact I.cached e (List.mem_of_getLast? he) i (hm ▸ hi)

theorem Inv.lookupPast_iff {s : State B} (I : Inv s) {i : ChangeId}
    (hi : ∃ ps, (i, ps) ∈ s.past) (x : ChangeId) :
    x ∈ lookupPast s.past i ↔ InPast s.store i x := by
  obtain ⟨ps, hps⟩ := hi
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun q : ChangeId × List ChangeId => q.1 == i)).2
      ⟨(i, ps), hps, beq_iff_eq.2 rfl⟩)
  have h₁ := List.mem_of_find?_eq_some hq
  have h₂ : q.1 = i := by simpa using List.find?_some hq
  unfold lookupPast
  rw [hq, Option.map_some, Option.getD_some, ← h₂]
  exact (I.past q h₁).2 x

theorem Inv.pastOf_iff {s : State B} (I : Inv s) {c : Change R} (hc : c ∈ s.store)
    (deps : ∀ d ∈ c.deps, d ∈ s.main) (x : ChangeId) :
    x ∈ s.pastOf c ↔ InPast s.store c.id x := by
  have hl := fun d hd => I.lookupPast_iff (I.cached_main d (deps d hd))
  unfold pastOf
  simp only [List.mem_flatMap, List.mem_cons]
  constructor
  · rintro ⟨d, hd, rfl | hx⟩
    · exact .dep hc hd
    · exact .trans (.dep hc hd) ((hl d hd x).1 hx)
  · have key : ∀ {a x}, InPast s.store a x → a = c.id →
        ∃ d, d ∈ c.deps ∧ (x = d ∨ x ∈ lookupPast s.past d) := by
      intro a x h
      induction h with
      | @dep c₀ d hc₀ hd =>
        intro ha
        have : c₀ = c := Store.eq_of_key_eq I.ids hc₀ hc ha
        subst this
        exact ⟨d, hd, .inl rfl⟩
      | @trans a b x _ hbx ih₁ _ =>
        intro ha
        obtain ⟨d, hd, hb⟩ := ih₁ ha
        refine ⟨d, hd, .inr ((hl d hd x).2 ?_)⟩
        rcases hb with rfl | hb
        · exact hbx
        · exact .trans ((hl d hd b).1 hb) hbx
    exact fun h => key h rfl

theorem Inv.staleB_iff {s : State B} (I : Inv s) {c : Change R} (hc : c ∈ s.store)
    (deps : ∀ d ∈ c.deps, d ∈ s.main) : s.staleB c = true ↔ Stale s.repo c := by
  unfold staleB Stale
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, I.pastOf_iff hc deps]
  constructor
  · rintro ⟨c', hc', ⟨hp, hne⟩, p, hp', hw⟩
    exact ⟨c', hc', hp, hne, p, hp', hw⟩
  · rintro ⟨c', hc', hp, hne, p, hp', hw⟩
    exact ⟨c', hc', ⟨hp, hne⟩, p, hp', hw⟩

theorem holds_add {S : List (Change R)} (hids : (S.map (·.id)).Nodup) {m : List ChangeId}
    {s : B.σ} (h : Holds B s ⟨S, m⟩) {c : Change R} (hc : c ∈ S) (hn : c.id ∉ m) :
    Holds B (B.add s c) ⟨S, m ++ [c.id]⟩ := by
  apply B.rep_congr _ _ _ (B.rep_add _ _ c h)
  intro x
  rw [List.mem_append, List.mem_singleton, Store.mem_landed, Store.mem_landed]
  show (x ∈ S ∧ x.id ∈ m) ∨ x = c ↔ x ∈ S ∧ x.id ∈ m ++ [c.id]
  rw [List.mem_append, List.mem_singleton]
  constructor
  · rintro (⟨hx, hm⟩ | rfl)
    · exact ⟨hx, .inl hm⟩
    · exact ⟨hc, .inr rfl⟩
  · rintro ⟨hx, hm | he⟩
    · exact .inl ⟨hx, hm⟩
    · exact .inr (Store.eq_of_key_eq hids hx hc he)

theorem conflictedB_iff {r : Repo R} {c : Change R} {s : B.σ}
    (h : Holds B s { r with main := r.main ++ [c.id] }) :
    conflictedB s c = true ↔ Conflicted r c := by
  unfold conflictedB Conflicted
  simp only [List.any_eq_true, Bool.not_eq_true']
  apply exists_congr; intro p
  apply and_congr_right; intro _
  rw [← Bool.not_eq_true, B.clean_iff _ _ p h]
  rfl

theorem holds_submit {S : List (Change R)} {m : List ChangeId} {s : B.σ} {c : Change R}
    (hn : c.id ∉ m) (h : Holds B s ⟨S, m⟩) : Holds B s ⟨S ++ [c], m⟩ := by
  unfold Holds
  rw [landed_submit (r := ⟨S, m⟩) hn]
  exact h

/-! ## Refinement -/

theorem inv_init : Inv (State.init : State B) where
  ids := List.nodup_nil
  last := ⟨_, rfl, rfl, rfl⟩
  sub := by
    intro e he i hi
    rw [List.mem_singleton.1 he] at hi; cases hi
  holds := by
    intro e he
    rw [List.mem_singleton.1 he]
    exact B.rep_empty
  cached := by
    intro e he i hi
    rw [List.mem_singleton.1 he] at hi; cases hi
  past := fun _ h => absurd h List.not_mem_nil
  past_sub := fun _ h => absurd h List.not_mem_nil

theorem submit_refines {s s' : State B} (I : Inv s) {c : Change R}
    (h : s.submit c = .ok s') : ∀ g : Gate R, LStep g s.abs s'.abs ∧ Inv s' := by
  intro g
  unfold State.submit at h
  split at h
  · cases h
  rename_i hany
  have fresh : c.id ∉ s.store.map (·.id) := by simpa using hany
  cases h
  have hnot : ∀ e ∈ s.log, c.id ∉ e.main := fun e he hi => fresh (I.sub e he _ hi)
  refine ⟨?_, ?_⟩
  · have st := LStep.submit (g := g) (r := s.abs) c fresh
    simpa [State.abs, State.repo] using st
  refine ⟨ids_append I.ids fresh, ⟨_, List.getLast?_concat .., rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he i hi
    show i ∈ (s.store ++ [c]).map (·.id)
    rw [List.map_append]
    apply List.mem_append_left
    rcases List.mem_append.1 he with he | he
    · exact I.sub e he i hi
    · rw [List.mem_singleton.1 he] at hi; exact I.main_sub i hi
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact holds_submit (hnot e he) (I.holds e he)
    · rw [List.mem_singleton.1 he]
      exact holds_submit (fun hi => fresh (I.main_sub _ hi)) I.holds_now
  · intro e he i hi
    rcases List.mem_append.1 he with he | he
    · exact I.cached e he i hi
    · rw [List.mem_singleton.1 he] at hi; exact I.cached_main i hi
  · intro q hq
    have ⟨hq1, hq2⟩ := I.past q hq
    have hcl : ∀ x, InPast s.store q.1 x → x ∈ s.store.map (·.id) :=
      fun x hx => I.past_sub q hq x ((hq2 x).2 hx)
    refine ⟨?_, fun d => ?_⟩
    · show q.1 ∈ (s.store ++ [c]).map (·.id)
      rw [List.map_append]; exact List.mem_append_left _ hq1
    · rw [hq2]
      exact ⟨InPast.mono (fun _ hx => List.mem_append_left _ hx),
        InPast.of_append hq1 hcl fresh⟩
  · intro q hq d hd
    show d ∈ (s.store ++ [c]).map (·.id)
    rw [List.map_append]; exact List.mem_append_left _ (I.past_sub q hq d hd)

theorem land_refines {g : Gate R} (G : ExecGate B g) {s s' : State B} (I : Inv s)
    {i : ChangeId} {e : Option Nat} (h : s.land G i e = .ok s') :
    LStep g s.abs s'.abs ∧ Inv s' := by
  obtain ⟨c, hc, rfl, hn, deps, hg, rfl⟩ := land_ok h
  have hold' : Holds B (B.add s.content c) ⟨s.store, s.main ++ [c.id]⟩ :=
    holds_add I.ids I.holds_now hc hn
  have ok := (G.check_iff _ _ _ _ _ I.holds_now hold').1 hg
  have hf : FlagsOK s.repo c (flags (s.staleB c) (conflictedB (B.add s.content c) c)) :=
    flags_ok (I.staleB_iff hc deps) (conflictedB_iff hold')
  refine ⟨?_, ?_⟩
  · have st := LStep.land (r := s.abs) c hc hn deps ok _ hf
    simpa [State.abs, State.repo] using st
  refine ⟨I.ids, ⟨_, List.getLast?_concat .., rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he i hi
    rcases List.mem_append.1 he with he | he
    · exact I.sub e he i hi
    · rw [List.mem_singleton.1 he] at hi
      rcases List.mem_append.1 hi with hi | hi
      · exact I.main_sub i hi
      · rw [List.mem_singleton.1 hi]; exact List.mem_map_of_mem hc
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact I.holds e he
    · rw [List.mem_singleton.1 he]; exact hold'
  · intro e he i hi
    rcases List.mem_append.1 he with he | he
    · obtain ⟨ps, hps⟩ := I.cached e he i hi
      exact ⟨ps, List.mem_cons_of_mem _ hps⟩
    · rw [List.mem_singleton.1 he] at hi
      rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨ps, hps⟩ := I.cached_main i hi
        exact ⟨ps, List.mem_cons_of_mem _ hps⟩
      · rw [List.mem_singleton.1 hi]; exact ⟨_, List.mem_cons_self ..⟩
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨List.mem_map_of_mem hc, I.pastOf_iff hc deps⟩
    · exact I.past q hq
  · intro q hq d hd
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [pastOf, List.mem_flatMap, List.mem_cons] at hd
      obtain ⟨d₀, hd₀, rfl | hd⟩ := hd
      · exact I.main_sub _ (deps _ hd₀)
      · obtain ⟨q, hq, -, hdq⟩ := mem_lookupPast hd
        exact I.past_sub q hq d hdq
    · exact I.past_sub q hq d hd

theorem restore_refines {g : Gate R} (G : ExecGate B g) {s s' : State B} (I : Inv s)
    {k : Nat} {e : Option Nat} (h : s.restore G k e = .ok s') :
    LStep g s.abs s'.abs ∧ Inv s' := by
  obtain ⟨hk, hg, rfl⟩ := restore_ok h
  have hmem := List.getElem_mem hk
  have ok := (G.check_iff _ _ _ _ _ I.holds_now (I.holds _ hmem)).1 hg
  refine ⟨?_, ?_⟩
  · have hk' : k < (s.abs.log).length := by simpa [State.abs] using hk
    have st := LStep.restore (g := g) (r := s.abs) k hk' (by simpa [State.abs, State.repo] using ok)
    simpa [State.abs, State.repo] using st
  refine ⟨I.ids, ⟨_, List.getLast?_concat .., rfl, rfl⟩, ?_, ?_, ?_, I.past, I.past_sub⟩
  · intro e he i hi
    rcases List.mem_append.1 he with he | he
    · exact I.sub e he i hi
    · rw [List.mem_singleton.1 he] at hi; exact I.sub s.log[k] hmem i hi
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact I.holds e he
    · rw [List.mem_singleton.1 he]; exact I.holds s.log[k] hmem
  · intro e he i hi
    rcases List.mem_append.1 he with he | he
    · exact I.cached e he i hi
    · rw [List.mem_singleton.1 he] at hi; exact I.cached s.log[k] hmem i hi

theorem undo_refines {g : Gate R} (G : ExecGate B g) {s s' : State B} (I : Inv s)
    {e : Option Nat} (h : s.undo G e = .ok s') :
    LStep g s.abs s'.abs ∧ Inv s' := by
  unfold State.undo at h
  split at h
  · cases h
  · exact restore_refines G I h

/-- The flags recorded by a successful landing are the spec's. -/
theorem land_flags {g : Gate R} (G : ExecGate B g) {s s' : State B} (I : Inv s)
    {i : ChangeId} {e : Option Nat} (h : s.land G i e = .ok s') :
    ∃ c ∈ s.store, c.id = i ∧ ∃ fs, FlagsOK s.repo c fs ∧
      s'.log.getLast?.map (·.op) = some (.land i fs) := by
  obtain ⟨c, hc, rfl, hn, deps, -, rfl⟩ := land_ok h
  exact ⟨c, hc, rfl, _, flags_ok (I.staleB_iff hc deps)
    (conflictedB_iff (holds_add I.ids I.holds_now hc hn)), by simp⟩

/-- The engine lands whenever the spec can (with a current or no CAS token). -/
theorem land_complete {g : Gate R} (G : ExecGate B g) {s : State B} (I : Inv s)
    {c : Change R} (hc : c ∈ s.store) (hn : c.id ∉ s.main) (deps : ∀ d ∈ c.deps, d ∈ s.main)
    (ok : g s.repo { s.repo with main := s.main ++ [c.id] }) :
    ∃ s', s.land G c.id (some s.version) = .ok s' := by
  have hg := (G.check_iff _ _ _ _ _ I.holds_now (holds_add I.ids I.holds_now hc hn)).2 ok
  have hd : c.deps.find? (fun d => !decide (d ∈ s.main)) = none :=
    List.find?_eq_none.2 fun d hdm => by simp [deps d hdm]
  unfold State.land
  simp only [casOk, BEq.rfl, Bool.not_true, Bool.false_eq_true, if_false,
    find_id I.ids hc, hn, decide_false, hd, hg, Bool.not_true]
  exact ⟨_, rfl⟩

theorem restore_complete {g : Gate R} (G : ExecGate B g) {s : State B} (I : Inv s)
    {k : Nat} (hk : k < s.log.length)
    (ok : g s.repo { s.repo with main := s.log[k].main }) :
    ∃ s', s.restore G k (some s.version) = .ok s' := by
  have hg := (G.check_iff _ _ _ _ _ I.holds_now (I.holds _ (List.getElem_mem hk))).2 ok
  unfold State.restore
  simp only [casOk, BEq.rfl, Bool.not_true, Bool.false_eq_true, if_false,
    List.getElem?_eq_getElem hk, hg]
  exact ⟨_, rfl⟩

/-- A stale CAS token is always refused. -/
theorem land_cas {g : Gate R} (G : ExecGate B g) (s : State B) (i : ChangeId) (v : Nat)
    (hv : v ≠ s.version) : s.land G i (some v) = .error .casMismatch := by
  unfold State.land
  simp [casOk, hv]

/-- One engine operation. -/
inductive EStep {g : Gate R} (G : ExecGate B g) : State B → State B → Prop
  | submit {s s'} (c : Change R) : s.submit c = .ok s' → EStep G s s'
  | land {s s'} (i : ChangeId) (e : Option Nat) : s.land G i e = .ok s' → EStep G s s'
  | restore {s s'} (k : Nat) (e : Option Nat) : s.restore G k e = .ok s' → EStep G s s'
  | undo {s s'} (e : Option Nat) : s.undo G e = .ok s' → EStep G s s'

inductive Exec {g : Gate R} (G : ExecGate B g) : State B → State B → Prop
  | refl (s) : Exec G s s
  | step {a b c} : EStep G a b → Exec G b c → Exec G a c

/-- The engine invariant gives the op-log invariant of the abstraction. -/
theorem inv_abs {s : State B} (I : Inv s) : LInv s.abs := by
  obtain ⟨e, he, hm, -⟩ := I.last
  refine ⟨I.ids, ⟨⟨e.op, e.main⟩, ?_, hm⟩, ?_⟩
  · show (s.log.map _).getLast? = _
    rw [List.getLast?_map, he]; rfl
  · intro e' he' i hi
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he'
    exact I.sub e₀ he₀ i hi

theorem EStep.refines {g : Gate R} {G : ExecGate B g} {s s' : State B} (I : Inv s)
    (st : EStep G s s') : LStep g s.abs s'.abs ∧ Inv s' := by
  cases st with
  | submit c h => exact submit_refines I h g
  | land i e h => exact land_refines G I h
  | restore k e h => exact restore_refines G I h
  | undo e h => exact undo_refines G I h

theorem exec_refines {g : Gate R} (G : ExecGate B g) {s s' : State B} (I : Inv s)
    (run : Exec G s s') : LRun g s.abs s'.abs ∧ Inv s' := by
  induction run with
  | refl => exact ⟨.refl _, I⟩
  | step st _ ih =>
    have ⟨h₁, h₂⟩ := st.refines I
    have ⟨h₃, h₄⟩ := ih h₂
    exact ⟨.step h₁ h₃, h₄⟩

/-! ## Instances -/

/-- The Level A view itself, recomputed from the landed changes. -/
def Backend.spec (R : Registry) [∀ p (v : (R.kindOf p).View), Decidable ((R.kindOf p).Clean v)] :
    Backend R where
  σ := List (Change R)
  empty := []
  add S c := S ++ [c]
  clean S p := decide ((R.kindOf p).Clean (view S p))
  Rep s S := ∀ x, x ∈ s ↔ x ∈ S
  rep_empty _ := Iff.rfl
  rep_add _ _ c h x := by simp only [List.mem_append, h]
  rep_congr _ _ _ h h' x := (h x).trans (h' x)
  clean_iff s S p h := by
    show decide _ = true ↔ _
    rw [decide_eq_true_iff, view_congr h p]

/-- One snapshot per path, joined with each landing (`Store/Snapshot.lean`). -/
def Backend.ofMerge (M : ∀ p, Merge (R.kindOf p))
    [∀ p (v : (R.kindOf p).View), Decidable ((R.kindOf p).Clean v)] : Backend R where
  σ := (p : Path) → (R.kindOf p).View
  empty p := (M p).empty
  add s c p := (M p).join (s p) ((R.kindOf p).render (c.opsAt p))
  clean s p := decide ((R.kindOf p).Clean (s p))
  Rep s S := ∀ p, s p = view S p
  rep_empty p := (Store.view_nil (M := M) p).symm
  rep_add s S c h p := by
    show (M p).join (s p) _ = _
    rw [h p, ← Store.view_single, Store.view_append (M := M)]
  rep_congr s S S' h h' p := (h p).trans (view_congr h' p)
  clean_iff s S p h := by
    show decide _ = true ↔ _
    rw [decide_eq_true_iff, h p]

/-- Any decidable gate. -/
def ExecGate.ofDecidable (g : Gate R) [∀ r r', Decidable (g r r')] : ExecGate B g where
  check store m _ m' _ := decide (g ⟨store, m⟩ ⟨store, m'⟩)
  check_iff _ _ _ _ _ _ _ := decide_eq_true_iff

/-- The proof gate P1-P3, given an executable facts extractor that agrees with
`extract` (as sets of facts) on correct content. -/
def ExecGate.facts (extract : Repo R → Facts) (extB : B.σ → Facts)
    (hx : ∀ s r, Holds B s r → ∀ d, d ∈ extB s ↔ d ∈ extract r) (pol : Policy)
    [DecidablePred pol.approved] : ExecGate B (gate extract pol) where
  check _ _ s _ s' := decide (ProofGate pol (extB s) (extB s'))
  check_iff _ _ _ _ _ h h' := by
    rw [decide_eq_true_iff]
    exact ProofGate.congr (hx _ _ h) (hx _ _ h')

/-- P1-P3 hold along every run of the engine with the proof gate. -/
theorem exec_proofGate (extract : Repo R → Facts) (extB : B.σ → Facts)
    (hx : ∀ s r, Holds B s r → ∀ d, d ∈ extB s ↔ d ∈ extract r) (pol : Policy)
    [DecidablePred pol.approved] (hext : SubmitInvariant extract)
    {s s' : State B} (I : Inv s) (run : Exec (ExecGate.facts extract extB hx pol) s s') :
    ProofGate pol (extract s.repo) (extract s'.repo) :=
  proofGate_invariant_logged extract pol hext s.abs s'.abs (inv_abs I) (exec_refines _ I run).1

end Mochi.Impl
