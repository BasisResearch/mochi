import Mochi.Facts.Graph
import Mochi.Impl.Landing

/-!
# The elaborated facts extractor, instantiated

`Spec/Facts.lean` states gates P1-P3 over an abstract extractor
`extract : Repo R → Facts`. This file instantiates it with the elaborated
facts of `Facts/Graph.lean`:

* An `Oracle` is what Lean's elaborator reports for a set of source files.
  It is a *pure function* of the files' bytes; the in-process elaborator is
  trusted to compute one (`docs/TCB.md`), and every theorem below holds for
  any oracle, so nothing here depends on how Lean elaborates.
* A `Src R` reads a repository's Lean files off its Level A content.
* `leanExtract S E r = factsOf (E (S.files r.content))`.

Proved:

* `leanExtract_submitInvariant`: D1. Submitting a change that is not on
  `main` leaves the facts alone, because the extractor factors through
  content (`SubmitInvariant.ofContent`). `submitInvariant_ofLanded` is the
  same for any extractor that reads only the landed changes.
* `extractB_mem`, **the membership law**: on content that holds a repository,
  the executable extractor reports exactly the spec extractor's facts. This
  is the hypothesis `ExecGate.facts` and `Forge/Engine.lean`'s fact queries
  ask for, so instantiating it carries all of their theorems over to the
  elaborated facts: `factsGate`, `facts_proofGate`, `facts_pinned`,
  `facts_axioms`, `facts_noLoss`.
-/

namespace Mochi.Facts

open Mochi.Impl Mochi.LeanFacts

/-- What Lean's elaborator reports for a set of Lean files, as a pure
function of their bytes. -/
abbrev Oracle := List (List String × Bytes) → Raw

/-- How a repository's Lean sources are read off its content. -/
structure Src (R : Registry) where
  files : ((p : Path) → (R.kindOf p).View) → List (List String × Bytes)

variable {R : Registry}

/-- The elaborated facts of a repository: elaborate its Lean files and derive
the facts (`Facts/Graph.lean`). -/
def leanExtract (S : Src R) (E : Oracle) (r : Repo R) : Facts := factsOf (E (S.files r.content))

/-- Any extractor that reads only the landed changes has D1. -/
theorem submitInvariant_ofLanded {extract : Repo R → Facts} (f : List (Change R) → Facts)
    (h : ∀ r, extract r = f r.landed) : SubmitInvariant extract := by
  intro r c hn
  rw [h, h, landed_submit hn]

/-- D1: submitting leaves the elaborated facts alone. -/
theorem leanExtract_submitInvariant (S : Src R) (E : Oracle) :
    SubmitInvariant (leanExtract S E) :=
  SubmitInvariant.ofContent (fun v => factsOf (E (S.files v))) (fun _ => rfl)

section Engine

variable (M : ∀ p, Merge (R.kindOf p))
  [inst : ∀ p (v : (R.kindOf p).View), Decidable ((R.kindOf p).Clean v)]

/-- The executable extractor over the snapshot backend: the same function of
content, applied to the backend's state. -/
def extractB (S : Src R) (E : Oracle) : (Backend.ofMerge M).σ → Facts :=
  fun s => factsOf (E (S.files s))

/-- **The membership law.** Whenever the backend's state holds a repository's
content, the executable extractor reports exactly the facts the spec
extractor reports. -/
theorem extractB_mem (S : Src R) (E : Oracle) :
    ∀ s r, Holds (Backend.ofMerge M) s r → ∀ d, d ∈ extractB M S E s ↔ d ∈ leanExtract S E r := by
  intro s r h d
  have hs : s = r.content := funext fun p => h p
  rw [extractB, leanExtract, hs]

/-- The proof gate P1-P3 over the elaborated facts, decided on backend data. -/
def factsGate (S : Src R) (E : Oracle) (pol : Policy) [DecidablePred pol.approved] :
    ExecGate (Backend.ofMerge M) (gate (leanExtract S E) pol) :=
  ExecGate.facts (leanExtract S E) (extractB M S E) (extractB_mem M S E) pol

/-- P1-P3 over the elaborated facts hold along every run of the landing
engine gated by them. -/
theorem facts_proofGate (S : Src R) (E : Oracle) (pol : Policy) [DecidablePred pol.approved]
    {s s' : State (Backend.ofMerge M)} (I : Inv s)
    (run : Exec (factsGate M S E pol) s s') :
    ProofGate pol (leanExtract S E s.repo) (leanExtract S E s'.repo) :=
  exec_proofGate (leanExtract S E) (extractB M S E) (extractB_mem M S E) pol
    (leanExtract_submitInvariant S E) I run

end Engine

/-! ## The gates at the level of the specification -/

variable (S : Src R) (E : Oracle) (pol : Policy)

/-- P1: a pinned theorem's elaborated statement does not change along a run,
unless approved. -/
theorem facts_pinned (r₀ r : Repo R) (h₀ : MainSub r₀)
    (run : Run (gate (leanExtract S E) pol) r₀ r) :
    PinnedStable pol (leanExtract S E r₀) (leanExtract S E r) :=
  pinned_invariant _ pol (leanExtract_submitInvariant S E) r₀ r h₀ run

/-- P2: no declaration gains an axiom, `sorryAx` included, unless approved. -/
theorem facts_axioms (r₀ r : Repo R) (h₀ : MainSub r₀)
    (run : Run (gate (leanExtract S E) pol) r₀ r) :
    AxiomConserving pol (leanExtract S E r₀) (leanExtract S E r) :=
  axiom_invariant _ pol (leanExtract_submitInvariant S E) r₀ r h₀ run

/-- P3: a theorem proved without `sorryAx` stays one, unless approved. -/
theorem facts_noLoss (r₀ r : Repo R) (h₀ : MainSub r₀)
    (run : Run (gate (leanExtract S E) pol) r₀ r) :
    NoSilentLoss pol (leanExtract S E r₀) (leanExtract S E r) :=
  noSilentLoss_invariant _ pol (leanExtract_submitInvariant S E) r₀ r h₀ run

/-- P1-P3 along every run of the logged system, restores included. -/
theorem facts_gate_logged (r₀ r : LRepo R) (I₀ : LInv r₀)
    (run : LRun (gate (leanExtract S E) pol) r₀ r) :
    ProofGate pol (leanExtract S E r₀.repo) (leanExtract S E r.repo) :=
  proofGate_invariant_logged _ pol (leanExtract_submitInvariant S E) r₀ r I₀ run

end Mochi.Facts
