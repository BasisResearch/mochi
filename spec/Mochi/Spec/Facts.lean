import Mochi.Spec.Landing

/-!
# Level B': facts and proof awareness

A fact extractor computes facts about content as derived data (G7). The Lean
extractor reports, per declaration, its elaborated statement hash, the
declarations it uses, its axioms, and whether it uses `sorryAx`. In the
implementation these come from `lean4export` output checked by con-agua.
Gates P1–P3 are predicates over the facts before and after a landing.
-/

namespace Mochi.LeanFacts

abbrev Name := String

structure Decl where
  name : Name
  stmtHash : String
  uses : List Name
  axioms : List Name
  isTheorem : Bool
  deriving DecidableEq

abbrev Facts := List Decl

def sorryAx : Name := "sorryAx"
def stdAxioms : List Name := ["propext", "Quot.sound", "Classical.choice"]

/-- Statements that may only change with a recorded approval. -/
structure Policy where
  pinned : List Name
  approved : Name → Prop

/-- P1: a pinned theorem keeps its elaborated statement unless approved. -/
def PinnedStable (pol : Policy) (before after : Facts) : Prop :=
  ∀ n ∈ pol.pinned, ∀ d ∈ before, d.name = n →
    (∃ d' ∈ after, d'.name = n ∧ d'.stmtHash = d.stmtHash) ∨ pol.approved n

/-- P2: no theorem gains an axiom (in particular `sorryAx`) unless approved. -/
def AxiomConserving (pol : Policy) (before after : Facts) : Prop :=
  ∀ d' ∈ after, ∀ ax ∈ d'.axioms,
    (∃ d ∈ before, d.name = d'.name ∧ ax ∈ d.axioms) ∨
    (ax ∈ stdAxioms ∧ ax ≠ sorryAx) ∨ pol.approved d'.name

/-- P3: a theorem proved without `sorryAx` stays a theorem proved without it,
or its removal is approved.

The surviving declaration must still be a theorem (`d'.isTheorem`). Without
that the gate is not transitive and P3 fails along runs: a theorem turns into
a sorry-free def, then the def is deleted, each step passing the gate
(`tools/land_check.py`, `weak_gated_run`). -/
def NoSilentLoss (pol : Policy) (before after : Facts) : Prop :=
  ∀ d ∈ before, d.isTheorem → sorryAx ∉ d.axioms →
    (∃ d' ∈ after, d'.name = d.name ∧ d'.isTheorem ∧ sorryAx ∉ d'.axioms) ∨ pol.approved d.name

def ProofGate (pol : Policy) (before after : Facts) : Prop :=
  PinnedStable pol before after ∧ AxiomConserving pol before after ∧
    NoSilentLoss pol before after

theorem PinnedStable.refl (pol : Policy) (f : Facts) : PinnedStable pol f f :=
  fun _ _ d hd hn => Or.inl ⟨d, hd, hn, rfl⟩

theorem PinnedStable.trans {pol : Policy} {a b c : Facts}
    (h₁ : PinnedStable pol a b) (h₂ : PinnedStable pol b c) : PinnedStable pol a c := by
  intro n hn d hd hdn
  rcases h₁ n hn d hd hdn with ⟨d', hd', hn', hh⟩ | ha
  · rcases h₂ n hn d' hd' hn' with ⟨d'', hd'', hn'', hh'⟩ | ha
    · exact Or.inl ⟨d'', hd'', hn'', hh'.trans hh⟩
    · exact Or.inr ha
  · exact Or.inr ha

/-- Lift to a repository gate, given the extractor (a function of content). -/
def gate {R : Registry} (extract : Repo R → Facts) (pol : Policy) : Gate R :=
  fun r r' => ProofGate pol (extract r) (extract r')

/-- D1 for submits: submitting a change that is not on `main` leaves the facts
alone. Every extractor that is a function of content has this property
(`SubmitInvariant.ofContent`).

The condition `c.id ∉ r.main` is needed. Without it the hypothesis forces the
extractor to ignore the store entirely (`extract ⟨S, m⟩ = extract ⟨[], m⟩`, see
`submitInvariant_unconditional_trivial`), so for content extractors the
invariants below would only say `ProofGate pol x x`. -/
def SubmitInvariant {R : Registry} (extract : Repo R → Facts) : Prop :=
  ∀ (r : Repo R) (c : Change R), c.id ∉ r.main → extract { r with store := r.store ++ [c] } = extract r

theorem SubmitInvariant.ofContent {R : Registry} {extract : Repo R → Facts}
    (f : ((p : Path) → (R.kindOf p).View) → Facts) (h : ∀ r, extract r = f r.content) :
    SubmitInvariant extract := by
  intro r c hn
  rw [h, h]
  congr 1
  funext p
  unfold Repo.content
  rw [landed_submit hn]

/-- Why `SubmitInvariant` is conditional: the unconditional version makes the
extractor blind to the store. -/
theorem submitInvariant_unconditional_trivial {R : Registry} {extract : Repo R → Facts}
    (h : ∀ (r : Repo R) (c : Change R), extract { r with store := r.store ++ [c] } = extract r)
    (S : List (Change R)) (m : List ChangeId) : extract ⟨S, m⟩ = extract ⟨[], m⟩ := by
  have key : ∀ T : List (Change R), extract ⟨T.reverse, m⟩ = extract ⟨[], m⟩ := by
    intro T
    induction T with
    | nil => rfl
    | cons c T ih => rw [List.reverse_cons]; exact (h ⟨T.reverse, m⟩ c).trans ih
  simpa using key S.reverse

/-- `main` names only submitted changes. Runs preserve it. -/
def MainSub {R : Registry} (r : Repo R) : Prop := ∀ i ∈ r.main, i ∈ r.store.map (·.id)

theorem MainSub.step {R : Registry} {g : Gate R} {r r' : Repo R} (h : MainSub r) (st : Step g r r') :
    MainSub r' := by
  cases st with
  | submit c _ =>
    intro i hi
    show i ∈ (r.store ++ [c]).map (·.id)
    rw [List.map_append]; exact List.mem_append_left _ (h i hi)
  | land c hc _ _ _ =>
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact h i hi
    · rw [List.mem_singleton.1 hi]; exact List.mem_map_of_mem hc

/-- Along any run of the gated system, every pinned statement on main is the
one it started as, or an approval says otherwise. -/
theorem pinned_invariant {R : Registry} (extract : Repo R → Facts) (pol : Policy)
    (hext : SubmitInvariant extract)
    (r₀ r : Repo R) (h₀ : MainSub r₀) (run : Run (gate extract pol) r₀ r) :
    PinnedStable pol (extract r₀) (extract r) := by
  induction run with
  | refl r => exact PinnedStable.refl pol _
  | step st _ ih =>
    have ih := ih (h₀.step st)
    cases st with
    | submit c fresh => rw [hext _ c (fun hi => fresh (h₀ _ hi))] at ih; exact ih
    | land c _ _ _ ok => exact ok.1.trans ih

theorem AxiomConserving.refl (pol : Policy) (f : Facts) : AxiomConserving pol f f :=
  fun d hd _ hax => Or.inl ⟨d, hd, rfl, hax⟩

theorem AxiomConserving.trans {pol : Policy} {a b c : Facts}
    (h₁ : AxiomConserving pol a b) (h₂ : AxiomConserving pol b c) : AxiomConserving pol a c := by
  intro d'' hd'' ax hax
  rcases h₂ d'' hd'' ax hax with ⟨d', hd', hn', hax'⟩ | hs | ha
  · rcases h₁ d' hd' ax hax' with ⟨d, hd, hn, hax⟩ | hs | ha
    · exact Or.inl ⟨d, hd, hn.trans hn', hax⟩
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr (hn' ▸ ha))
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr ha)

theorem NoSilentLoss.refl (pol : Policy) (f : Facts) : NoSilentLoss pol f f :=
  fun d hd ht hs => Or.inl ⟨d, hd, rfl, ht, hs⟩

theorem NoSilentLoss.trans {pol : Policy} {a b c : Facts}
    (h₁ : NoSilentLoss pol a b) (h₂ : NoSilentLoss pol b c) : NoSilentLoss pol a c := by
  intro d hd ht hs
  rcases h₁ d hd ht hs with ⟨d', hd', hn', ht', hs'⟩ | ha
  · rcases h₂ d' hd' ht' hs' with ⟨d'', hd'', hn'', ht'', hs''⟩ | ha
    · exact Or.inl ⟨d'', hd'', hn''.trans hn', ht'', hs''⟩
    · exact Or.inr (hn' ▸ ha)
  · exact Or.inr ha

theorem ProofGate.refl (pol : Policy) (f : Facts) : ProofGate pol f f :=
  ⟨.refl pol f, .refl pol f, .refl pol f⟩

theorem ProofGate.trans {pol : Policy} {a b c : Facts}
    (h₁ : ProofGate pol a b) (h₂ : ProofGate pol b c) : ProofGate pol a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

instance (pol : Policy) [DecidablePred pol.approved] (a b : Facts) :
    Decidable (PinnedStable pol a b) := by
  unfold PinnedStable; infer_instance

instance (pol : Policy) [DecidablePred pol.approved] (a b : Facts) :
    Decidable (AxiomConserving pol a b) := by
  unfold AxiomConserving; infer_instance

instance (pol : Policy) [DecidablePred pol.approved] (a b : Facts) :
    Decidable (NoSilentLoss pol a b) := by
  unfold NoSilentLoss; infer_instance

instance (pol : Policy) [DecidablePred pol.approved] (a b : Facts) :
    Decidable (ProofGate pol a b) := by
  unfold ProofGate; infer_instance

/-- P1-P3 together along any run of the gated system. -/
theorem gated_invariant {R : Registry} (extract : Repo R → Facts) (pol : Policy)
    (hext : SubmitInvariant extract)
    (r₀ r : Repo R) (h₀ : MainSub r₀) (run : Run (gate extract pol) r₀ r) :
    ProofGate pol (extract r₀) (extract r) := by
  induction run with
  | refl r => exact ProofGate.refl pol _
  | step st _ ih =>
    have ih := ih (h₀.step st)
    cases st with
    | submit c fresh => rw [hext _ c (fun hi => fresh (h₀ _ hi))] at ih; exact ih
    | land c _ _ _ ok => exact ok.trans ih

/-- The gates read facts by membership only. -/
theorem ProofGate.congr {pol : Policy} {a a' b b' : Facts} (ha : ∀ d, d ∈ a ↔ d ∈ a')
    (hb : ∀ d, d ∈ b ↔ d ∈ b') : ProofGate pol a b ↔ ProofGate pol a' b' := by
  unfold ProofGate PinnedStable AxiomConserving NoSilentLoss
  simp only [ha, hb]

/-- P2 along any run of the gated system: no declaration on main has an axiom
it did not start with, other than the standard ones, unless approved. -/
theorem axiom_invariant {R : Registry} (extract : Repo R → Facts) (pol : Policy)
    (hext : SubmitInvariant extract)
    (r₀ r : Repo R) (h₀ : MainSub r₀) (run : Run (gate extract pol) r₀ r) :
    AxiomConserving pol (extract r₀) (extract r) :=
  (gated_invariant extract pol hext r₀ r h₀ run).2.1

/-- P3 along any run of the gated system: every theorem proved without
`sorryAx` at the start is still a theorem proved without it, unless approved. -/
theorem noSilentLoss_invariant {R : Registry} (extract : Repo R → Facts) (pol : Policy)
    (hext : SubmitInvariant extract)
    (r₀ r : Repo R) (h₀ : MainSub r₀) (run : Run (gate extract pol) r₀ r) :
    NoSilentLoss pol (extract r₀) (extract r) :=
  (gated_invariant extract pol hext r₀ r h₀ run).2.2

/-- P1-P3 along any run of the logged system, restores (undo) included. -/
theorem proofGate_invariant_logged {R : Registry} (extract : Repo R → Facts) (pol : Policy)
    (hext : SubmitInvariant extract)
    (r₀ r : LRepo R) (I₀ : LInv r₀) (run : LRun (gate extract pol) r₀ r) :
    ProofGate pol (extract r₀.repo) (extract r.repo) := by
  induction run with
  | refl r => exact ProofGate.refl pol _
  | step st _ ih =>
    have ih := ih (st.inv I₀)
    cases st with
    | submit c fresh => rw [hext _ c (fun hi => fresh (I₀.main_sub _ hi))] at ih; exact ih
    | land c _ _ _ ok => exact ok.trans ih
    | restore k _ ok => exact ok.trans ih

end Mochi.LeanFacts
