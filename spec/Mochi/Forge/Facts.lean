import Mochi.Spec.Facts

/-!
# Forge API: proof facts and obligations (C8)

Queries over a fact set (`LeanFacts.Facts`, one `Decl` per declaration),
each with a membership theorem against the spec's own definitions in
`Spec/Facts.lean`:

* `obligations`: P6, the declarations whose proof uses `sorryAx`
  (`mem_obligations`).
* `factsOf n`: the facts recorded for declaration `n` (`mem_factsOf`).
* `proved`: the theorems proved without `sorryAx` (`mem_proved`), the set P3
  protects.
* `gateReport`: why a landing would pass or fail the proof gate. Each list is
  exactly the set of counterexamples to one of P1-P3 (`mem_pinnedViolations`,
  `mem_axiomViolations`, `mem_lossViolations`), so the gate holds iff all three
  are empty (`gateReport_ok_iff`). An agent refused by the gate is told which
  pinned statements changed, which (declaration, axiom) pairs are new, and
  which theorems were lost.

Every answer is determined by the facts *as a set* (the `mem_` theorems
mention only membership), so an executable extractor that agrees with the
spec extractor up to membership gives the spec's answers (`Forge/Engine.lean`).
-/

namespace Mochi.Forge

open Mochi.LeanFacts

/-- P6: an obligation is a declaration whose proof uses `sorryAx`. -/
def obligations (F : Facts) : Facts := F.filter fun d => decide (LeanFacts.sorryAx ∈ d.axioms)

/-- The facts recorded for declaration `n`. -/
def factsOf (F : Facts) (n : Name) : Facts := F.filter fun d => d.name == n

/-- The theorems proved without `sorryAx`. -/
def proved (F : Facts) : List Name :=
  (F.filter fun d => d.isTheorem && !decide (LeanFacts.sorryAx ∈ d.axioms)).map (·.name)

section Gate

variable (pol : Policy) [DecidablePred pol.approved] (before after : Facts)

/-- P1 counterexamples: pinned names whose statement changed, unapproved. -/
def pinnedViolations : List Name :=
  pol.pinned.filter fun n =>
    before.any (fun d => d.name == n &&
      !after.any fun d' => d'.name == n && d'.stmtHash == d.stmtHash) && !decide (pol.approved n)

/-- P2 counterexamples: (declaration, axiom) pairs that are new, not standard,
and unapproved. -/
def axiomViolations : List (Name × Name) :=
  after.flatMap fun d' =>
    (d'.axioms.filter fun ax =>
      !(before.any fun d => d.name == d'.name && decide (ax ∈ d.axioms)) &&
      !(decide (ax ∈ stdAxioms) && ax != LeanFacts.sorryAx) && !decide (pol.approved d'.name)).map
      (d'.name, ·)

/-- P3 counterexamples: sorry-free theorems with no sorry-free theorem of the
same name after, unapproved. -/
def lossViolations : List Name :=
  (before.filter fun d =>
    d.isTheorem && !decide (LeanFacts.sorryAx ∈ d.axioms) &&
    !(after.any fun d' => d'.name == d.name && d'.isTheorem && !decide (LeanFacts.sorryAx ∈ d'.axioms)) &&
    !decide (pol.approved d.name)).map (·.name)

/-- Why the proof gate passes or fails. -/
structure GateReport where
  pinned : List Name
  axioms : List (Name × Name)
  lost : List Name
  deriving Repr, DecidableEq

def gateReport : GateReport :=
  ⟨pinnedViolations pol before after, axiomViolations pol before after,
    lossViolations pol before after⟩

def GateReport.ok (g : GateReport) : Bool := g.pinned.isEmpty && g.axioms.isEmpty && g.lost.isEmpty

end Gate

/-! ## Specifications -/

theorem mem_obligations {F : Facts} {d : Decl} :
    d ∈ obligations F ↔ d ∈ F ∧ LeanFacts.sorryAx ∈ d.axioms := by
  simp [obligations]

theorem mem_factsOf {F : Facts} {n : Name} {d : Decl} :
    d ∈ factsOf F n ↔ d ∈ F ∧ d.name = n := by
  simp [factsOf]

theorem mem_proved {F : Facts} {n : Name} :
    n ∈ proved F ↔ ∃ d ∈ F, d.name = n ∧ d.isTheorem = true ∧ LeanFacts.sorryAx ∉ d.axioms := by
  simp only [proved, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨d, ⟨hd, ht, hs⟩, rfl⟩; exact ⟨d, hd, rfl, ht, hs⟩
  · rintro ⟨d, hd, rfl, ht, hs⟩; exact ⟨d, ⟨hd, ht, hs⟩, rfl⟩

section GateSpec

variable {pol : Policy} [DecidablePred pol.approved] {before after : Facts}

theorem mem_pinnedViolations {n : Name} :
    n ∈ pinnedViolations pol before after ↔
      n ∈ pol.pinned ∧ (∃ d ∈ before, d.name = n ∧
        ¬ ∃ d' ∈ after, d'.name = n ∧ d'.stmtHash = d.stmtHash) ∧ ¬ pol.approved n := by
  simp only [pinnedViolations, List.mem_filter, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_false, decide_eq_false_iff_not]
  grind

theorem mem_axiomViolations {n ax : Name} :
    (n, ax) ∈ axiomViolations pol before after ↔
      ∃ d' ∈ after, d'.name = n ∧ ax ∈ d'.axioms ∧
        ¬ (∃ d ∈ before, d.name = n ∧ ax ∈ d.axioms) ∧
        ¬ (ax ∈ stdAxioms ∧ ax ≠ LeanFacts.sorryAx) ∧ ¬ pol.approved n := by
  simp only [axiomViolations, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_false, Prod.mk.injEq, decide_eq_false_iff_not]
  grind

theorem mem_lossViolations {n : Name} :
    n ∈ lossViolations pol before after ↔
      ∃ d ∈ before, d.name = n ∧ d.isTheorem = true ∧ LeanFacts.sorryAx ∉ d.axioms ∧
        ¬ (∃ d' ∈ after, d'.name = n ∧ d'.isTheorem = true ∧ LeanFacts.sorryAx ∉ d'.axioms) ∧
        ¬ pol.approved n := by
  simp only [lossViolations, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, decide_eq_false_iff_not]
  grind

theorem pinnedStable_iff :
    PinnedStable pol before after ↔ pinnedViolations pol before after = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [mem_pinnedViolations, PinnedStable]
  grind

theorem axiomConserving_iff :
    AxiomConserving pol before after ↔ axiomViolations pol before after = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨n, ax⟩ hm
    obtain ⟨d', hd', rfl, hax, hb, hs, ha⟩ := mem_axiomViolations.1 hm
    rcases h d' hd' ax hax with h' | h' | h'
    · exact hb h'
    · exact hs h'
    · exact ha h'
  · intro h d' hd' ax hax
    apply Classical.byContradiction
    intro hno
    simp only [not_or] at hno
    exact h (d'.name, ax) (mem_axiomViolations.2 ⟨d', hd', rfl, hax, hno.1, hno.2.1, hno.2.2⟩)

theorem noSilentLoss_iff :
    NoSilentLoss pol before after ↔ lossViolations pol before after = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h n hm
    obtain ⟨d, hd, rfl, ht, hs, hno, ha⟩ := mem_lossViolations.1 hm
    rcases h d hd ht hs with h' | h'
    · exact hno h'
    · exact ha h'
  · intro h d hd ht hs
    apply Classical.byContradiction
    intro hno
    simp only [not_or] at hno
    exact h d.name (mem_lossViolations.2 ⟨d, hd, rfl, ht, hs, hno.1, hno.2⟩)

/-- The report is empty exactly when the gate P1-P3 holds. -/
theorem gateReport_ok_iff :
    (gateReport pol before after).ok = true ↔ ProofGate pol before after := by
  simp only [GateReport.ok, gateReport, Bool.and_eq_true, List.isEmpty_iff, ProofGate,
    pinnedStable_iff, axiomConserving_iff, noSilentLoss_iff, and_assoc]

end GateSpec

end Mochi.Forge
