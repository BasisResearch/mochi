import Mochi.Search.Cli
import Mochi.Search.Proof
import Mochi.Impl.Agent.Expand

/-!
# C14 P6: `sorry` obligations as a claimable work queue

`docs/proof-plan-c14.md`. Obligations are facts of `main`'s content; claims
and releases are changes in the log; the queue is a function of both.

* **Facts.** `DeclFact`: a declaration's id, statement hash, and whether it
  uses `sorry`. `textFacts` is the first provider, C9's syntactic index
  (`Search.Source.decls`, `HasSorry`); the statement is the declaration's text
  up to its first `:=`. The in-process elaborator (C17) is a later provider of
  the same type.
* **Obligations.** `obligations facts`: the declarations with `sorry`, keyed
  by `id@stmt` (`mem_obligations`: exactly those). A statement change makes a
  new key, so a claim never carries over to a different statement.
* **Claims.** A claim (release) of `O` by agent `a` is a landed change with no
  edits whose agent is `a` and whose intent is `claim O` (`release O`), made by
  the proved `merge-heads` command. `holder S M O` folds the landed changes in
  landing order: a claim sets the holder; a release by the holder clears it
  (`holder_snoc_claim`, `holder_snoc_release`). So the queue is a function of
  the log, and each obligation has at most one holder (an `Option`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Fast Mochi.Search

/-- What a facts provider reports about one declaration. -/
structure DeclFact where
  id : String
  stmt : String
  hasSorry : Bool
  path : List String
  line : Nat
  deriving DecidableEq, Repr

def nameStr (n : Search.Name) : String := ".".intercalate n

def hexStr (b : Bytes) : String :=
  String.ofList (b.flatMap fun x =>
    let d := fun (k : Nat) => if k < 10 then Char.ofNat (48 + k) else Char.ofNat (87 + k)
    [d (x.toNat / 16), d (x.toNat % 16)])

/-- A declaration's statement: its text up to the first `:=`. -/
def stmtText (lines : List (Nat × Bytes)) (d : Decl) : Bytes :=
  let text := ([10] : Bytes).intercalate (d.ids.filterMap fun x => lines.lookup x)
  let rec cut : Bytes → Bytes
    | [] => []
    | 58 :: 61 :: _ => []
    | c :: r => c :: cut r
  cut text

/-- C9's syntactic provider: the declarations of the source's Lean files. -/
def textFacts (src : Source) : List DeclFact :=
  src.files.flatMap fun f =>
    if isLeanPath f.1 then (fileDecls f.1 f.2).map fun d =>
      ⟨nameStr d.name, String.ofList ((hexStr (objHash (stmtText f.2 d))).toList.take 16), decide (HasSorry d), d.path, d.line⟩
    else []

/-- The obligations: the declarations that use `sorry`, keyed by `id@stmt`. -/
def obligations (facts : List DeclFact) : List (String × DeclFact) :=
  (facts.filter (·.hasSorry)).map fun d => (d.id ++ "@" ++ d.stmt, d)

theorem mem_obligations {facts : List DeclFact} {k : String} {d : DeclFact} :
    (k, d) ∈ obligations facts ↔ d ∈ facts ∧ d.hasSorry = true ∧ k = d.id ++ "@" ++ d.stmt := by
  unfold obligations
  simp only [List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨d', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, rfl⟩; exact ⟨d, ⟨h1, h2⟩, rfl, rfl⟩

/-- A text-provider obligation is a declaration of the source with `sorry`. -/
theorem textFacts_sorry {src : Source} {d : DeclFact} (h : d ∈ textFacts src) (hs : d.hasSorry = true) :
    ∃ f ∈ src.files, isLeanPath f.1 = true ∧ ∃ e ∈ fileDecls f.1 f.2, HasSorry e ∧ d.id = nameStr e.name := by
  unfold textFacts at h
  obtain ⟨f, hf, hd⟩ := List.mem_flatMap.1 h
  split at hd
  · next hl =>
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    exact ⟨f, hf, hl, e, he, of_decide_eq_true hs, rfl⟩
  · cases hd

/-! ## Claims -/

def claimIntent (o : String) : String := "claim " ++ o
def releaseIntent (o : String) : String := "release " ++ o

/-- One landed change's effect on the holder of `o`. -/
def holdStep (o : String) (h : Option String) (c : Change R) : Option String :=
  if c.info.intent = claimIntent o then some c.info.agent
  else if c.info.intent = releaseIntent o ∧ h = some c.info.agent then none
  else h

/-- The holder of `o`: the landed changes, in landing order. -/
def holder (S : List (Change R)) (M : List ChangeId) (o : String) : Option String :=
  (M.filterMap fun i => S.find? (·.id == i)).foldl (holdStep o) none

theorem holder_snoc (S : List (Change R)) (M : List ChangeId) (o : String) (c : Change R)
    (hc : S.find? (·.id == c.id) = some c) :
    holder S (M ++ [c.id]) o = holdStep o (holder S M o) c := by
  unfold holder
  rw [List.filterMap_append, List.foldl_append]
  simp [hc]

theorem holder_snoc_claim (S : List (Change R)) (M : List ChangeId) (o : String) (c : Change R)
    (hc : S.find? (·.id == c.id) = some c) (hi : c.info.intent = claimIntent o) :
    holder S (M ++ [c.id]) o = some c.info.agent := by
  rw [holder_snoc S M o c hc]; unfold holdStep; rw [if_pos hi]

theorem holder_snoc_release (S : List (Change R)) (M : List ChangeId) (o : String) (c : Change R)
    (hc : S.find? (·.id == c.id) = some c) (hi : c.info.intent = releaseIntent o)
    (hh : holder S M o = some c.info.agent) :
    holder S (M ++ [c.id]) o = none := by
  rw [holder_snoc S M o c hc]; unfold holdStep
  have : c.info.intent ≠ claimIntent o := by
    rw [hi]; simp [claimIntent, releaseIntent]
  rw [if_neg this, if_pos ⟨hi, hh⟩]

end Mochi.Impl.Agent
