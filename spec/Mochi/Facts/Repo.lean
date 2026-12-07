import Mochi.Facts.Extract
import Mochi.Facts.Proof.Graph
import Mochi.Facts.Incr
import Mochi.Search.Cli
import Mochi.Search.Proof
import Mochi.Forge.Facts

/-!
# The facts of a Mochi repository

C9 already reads a loaded repository's files off the log (`Search.Source`),
and proves that the fast binary reads the same ones on twin repositories
(`fastSource_twin`). The elaborated facts are that source, elaborated:

* `leanSrc`: the Lean files of a source, each as one byte string.
* `factsOfState E st`: the facts of a loaded repository at its head, and
  `factsAtChange` at a landed change. Both are functions of the log
  (`facts_eq_f_log`), so any agent can recompute and check them (G7).
* `facts_twin`: on twin repositories, the facts the fast binary computes are
  the facts of the reference state the log replays to. So `leanfacts` answers
  from the same facts `Cli.load` would give.
* `obligationsOf`, `gateFor`: C14's P6 obligations and the P1-P3 report for
  landing a change, over the elaborated facts, through the proved queries of
  `Forge/Facts.lean` (`mem_obligations`, `gateReport_ok_iff`).
-/

namespace Mochi.Facts

open Mochi.Impl Mochi.Impl.Fast Mochi.Search Mochi.LeanFacts

/-- The Lean files of a source, each as one byte string. -/
def leanSrc (src : Source) : List (List String × Mochi.Impl.Bytes) :=
  src.files.filterMap fun f =>
    if isFactsFile f.1 then some (f.1, joinLines (f.2.map (·.2))) else none

theorem mem_leanSrc {src : Source} {p : List String} {b : Mochi.Impl.Bytes} :
    (p, b) ∈ leanSrc src ↔ ∃ f ∈ src.files, f.1 = p ∧ isFactsFile p ∧
      joinLines (f.2.map (·.2)) = b := by
  unfold leanSrc
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, hm⟩
    by_cases h : isFactsFile f.1
    · simp only [h, ite_true, Option.some.injEq, Prod.mk.injEq] at hm
      exact ⟨f, hf, hm.1, hm.1 ▸ h, hm.2⟩
    · simp only [h, Bool.false_eq_true, ite_false] at hm
      exact absurd hm (by simp)
  · rintro ⟨f, hf, rfl, h, rfl⟩
    exact ⟨f, hf, by simp [h]⟩

/-- The elaborated facts of a loaded repository at its head. -/
def factsOfState (E : Oracle) (st : Cli.State) : LeanFacts.Facts :=
  factsOf (E (leanSrc (Source.ofState st)))

/-- The facts at a landed change instead of the head. -/
def factsAtChange (E : Oracle) (st : Cli.State) (i : ChangeId) : LeanFacts.Facts :=
  factsOf (E (leanSrc (Source.atChange st i)))

/-- The facts the fast binary computes from a store's two files. -/
def fastFacts (E : Oracle) (st : FState) (v : FView) : LeanFacts.Facts :=
  factsOf (E (leanSrc (fastSource st v)))

/-- **Facts = f(log).** The facts of a repository are a function of the two
files it is loaded from, so they are derived data (G7). -/
theorem facts_eq_f_log (E : Oracle) (objBytes logBytes : Mochi.Impl.Bytes) :
    (Cli.load objBytes logBytes).map (factsOfState E) =
      (Cli.load objBytes logBytes).map
        (fun st => factsOf (E (leanSrc (Source.ofState st)))) := rfl

/-- **On twin repositories the fast facts are the reference facts**, at the
head and at every landed change. -/
theorem facts_twin {fd rd : Cli.Disk} (h : Fast.TwinInv fd rd) (E : Oracle) :
    ∃ fst cs, FState.load fd.objs fd.log = .ok fst ∧ Cli.load rd.objs rd.log = .ok cs ∧
      fastFacts E fst fst.headView = factsOfState E cs ∧
      ∀ i, fastFacts E fst (fst.changeView i) = factsAtChange E cs i := by
  obtain ⟨fst, cs, hf, hl, hhead, hat⟩ := fastSource_twin h
  refine ⟨fst, cs, hf, hl, ?_, fun i => ?_⟩
  · unfold fastFacts factsOfState; rw [hhead]
  · unfold fastFacts factsAtChange; rw [hat i]

/-! ## The queries C14 and the gates ask -/

/-- P6: the obligations of a repository's head, as `Forge.obligations`. -/
def obligationsOf (E : Oracle) (st : Cli.State) : LeanFacts.Facts :=
  Forge.obligations (factsOfState E st)

theorem mem_obligationsOf {E : Oracle} {st : Cli.State} {d : LeanFacts.Decl} :
    d ∈ obligationsOf E st ↔ d ∈ factsOfState E st ∧ LeanFacts.sorryAx ∈ d.axioms :=
  Forge.mem_obligations

/-- The elaborated obligations are exactly the declarations whose proof uses
`sorryAx`, which is Lean's own notion (`hasSorry_iff`). -/
theorem obligations_sorry {E : Oracle} {st : Cli.State} (hk : Keyed (E (leanSrc (Source.ofState st))))
    {d : LeanFacts.Decl} (h : d ∈ obligationsOf E st) :
    (Graph.of (E (leanSrc (Source.ofState st)))).hasSorry d.name = true := by
  obtain ⟨hf, hs⟩ := mem_obligationsOf.1 h
  exact (factsOf_sorry hk hf).1 hs

/-- The P1-P3 report for landing a change: the facts of `main` before, and of
`main` with the change landed, through `Forge.gateReport`. It is empty exactly
when the gate allows the landing (`Forge.gateReport_ok_iff`). -/
def gateFor (E : Oracle) (pol : Policy) [DecidablePred pol.approved]
    (before after : Cli.State) : Forge.GateReport :=
  Forge.gateReport pol (factsOfState E before) (factsOfState E after)

theorem gateFor_ok_iff {E : Oracle} {pol : Policy} [DecidablePred pol.approved]
    {before after : Cli.State} :
    (gateFor E pol before after).ok = true ↔
      ProofGate pol (factsOfState E before) (factsOfState E after) :=
  Forge.gateReport_ok_iff

end Mochi.Facts
