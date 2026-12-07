import Mochi.Impl.Landing

/-!
# Running the landing engine

A test registry where every path is a multi-value register: the view is the
set of values written, clean when there is at most one. The same model as
`tools/land_check.py`. `#guard`s run the engine (no proofs depend on them).
-/

namespace Mochi.Impl.Tests

open Mochi.LeanFacts

/-- Multi-value register: a view is the set of values written. -/
abbrev Reg : Kind where
  Op := Nat
  View := Nat → Bool
  render l := fun v => decide (v ∈ l)
  render_perm h := funext fun v => by simp [h v]
  Reflected v o := v o = true
  conserve _ _ h := by simp [h]
  Clean v := ∀ a b, v a = true → v b = true → a = b

abbrev RR : Registry := ⟨fun _ => Reg⟩

/-- All elements equal. -/
def allEq : List Nat → Bool
  | [] => true
  | v :: vs => vs.all (· == v)

theorem allEq_iff (l : List Nat) : allEq l = true ↔ ∀ a b, a ∈ l → b ∈ l → a = b := by
  cases l with
  | nil => simp [allEq]
  | cons v vs =>
    simp only [allEq, List.all_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h a b ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (h b hb).symm
      · exact h a ha
      · exact (h a ha).trans (h b hb).symm
    · intro h x hx
      exact h x v (.inr hx) (.inl rfl)

theorem mem_opsAt (c : Change RR) (p : Path) (v : Nat) :
    v ∈ c.opsAt p ↔ (p, v) ∈ c.edits.map fun e => (e.path, e.op) := by
  simp only [Change.opsAt, List.mem_filterMap, List.mem_map, Prod.mk.injEq]
  apply exists_congr; intro e
  apply and_congr_right; intro _
  rcases e with ⟨path, op⟩
  by_cases h : path = p
  · subst h; simp
  · simp [h]

/-- Content as the list of `(path, value)` writes of the landed changes. -/
def regBackend : Backend RR where
  σ := List (Path × Nat)
  empty := []
  add s c := s ++ c.edits.map fun e => (e.path, e.op)
  clean s p := allEq ((s.filter (·.1 == p)).map (·.2))
  Rep s S := ∀ p v, (p, v) ∈ s ↔ v ∈ opsAt S p
  rep_empty p v := by simp [opsAt]
  rep_add s S c h p v := by
    rw [List.mem_append, h, ← mem_opsAt]
    unfold opsAt
    rw [List.flatMap_append, List.mem_append]
    simp
  rep_congr s S S' h h' p v := by
    rw [h]
    simp only [opsAt, List.mem_flatMap, h']
  clean_iff s S p h := by
    show allEq _ = true ↔ ∀ a b, decide (a ∈ opsAt S p) = true → decide (b ∈ opsAt S p) = true → a = b
    rw [allEq_iff]
    simp only [List.mem_map, List.mem_filter, beq_iff_eq, decide_eq_true_eq, ← h]
    constructor
    · intro H a b ha hb
      exact H a b ⟨(p, a), ⟨ha, rfl⟩, rfl⟩ ⟨(p, b), ⟨hb, rfl⟩, rfl⟩
    · rintro H a b ⟨⟨p₁, a⟩, ⟨ha, rfl⟩, rfl⟩ ⟨⟨p₂, b⟩, ⟨hb, rfl⟩, rfl⟩
      exact H a b ha hb

def ch (id : ChangeId) (deps : List ChangeId) (reads : List Path)
    (writes : List (Path × Nat)) : Change RR :=
  ⟨id, deps, writes.map fun (p, v) => ⟨p, v⟩, reads, ⟨"test", ""⟩⟩

def openGate : ExecGate regBackend (fun _ _ => True) := ExecGate.ofDecidable _

def contentOf (s : State regBackend) : List (Path × Nat) := s.content

def run (ops : List (State regBackend → Except Err (State regBackend))) :
    Except Err (State regBackend) :=
  ops.foldlM (fun s op => op s) State.init

def lastOps (r : Except Err (State regBackend)) : List String :=
  match r with
  | .error e => [match e with
    | .duplicate => "duplicate" | .casMismatch => "casMismatch" | .missing => "missing"
    | .alreadyLanded => "alreadyLanded" | .depMissing d => s!"depMissing {d}"
    | .gateRefused => "gateRefused" | .badIndex => "badIndex" | .nothingToUndo => "nothingToUndo"]
  | .ok s => s.log.map fun e => match e.op with
    | .init => "init"
    | .submit i => s!"submit {i}"
    | .land i fs => s!"land {i} {fs.map fun | .clean => "clean" | .stale => "stale" | .conflicted => "conflicted"}"
    | .restore k => s!"restore {k}"

-- 1 writes a, 2 read a without seeing 1: stale. 3 also writes a: conflicted.
#guard lastOps (run [(·.submit (ch 1 [] [] [(["a"], 1)])),
                     (·.submit (ch 2 [] [["a"]] [(["b"], 2)])),
                     (·.land openGate 1 none), (·.land openGate 2 none),
                     (·.submit (ch 3 [1] [["a"]] [(["a"], 3)])),
                     (·.land openGate 3 none)]) ==
  ["init", "submit 1", "submit 2", "land 1 [clean]", "land 2 [stale]", "submit 3",
   "land 3 [conflicted]"]

-- 3 saw 1 through 2: not stale.
#guard lastOps (run [(·.submit (ch 1 [] [] [(["a"], 1)])), (·.land openGate 1 none),
                     (·.submit (ch 2 [1] [] [(["b"], 2)])), (·.land openGate 2 none),
                     (·.submit (ch 3 [2] [["a"]] [(["c"], 3)])), (·.land openGate 3 none)]) ==
  ["init", "submit 1", "land 1 [clean]", "submit 2", "land 2 [clean]", "submit 3",
   "land 3 [clean]"]

-- CAS: a stale version is refused; dependencies must have landed.
#guard lastOps (run [(·.submit (ch 1 [] [] [])), (·.land openGate 1 (some 1))]) == ["casMismatch"]
#guard lastOps (run [(·.submit (ch 1 [] [] [])), (·.land openGate 1 (some 2))]) ==
  ["init", "submit 1", "land 1 [clean]"]
#guard lastOps (run [(·.submit (ch 1 [7] [] [])), (·.land openGate 1 none)]) == ["depMissing 7"]

-- Undo a landing, then undo the undo.
#guard (match run [(·.submit (ch 1 [] [] [(["a"], 1)])), (·.land openGate 1 none),
                   (·.undo openGate none)] with
  | .ok s => s.main == [] && contentOf s == []
  | _ => false)
#guard (match run [(·.submit (ch 1 [] [] [(["a"], 1)])), (·.land openGate 1 none),
                   (·.undo openGate none), (·.undo openGate none)] with
  | .ok s => s.main == [1] && contentOf s == [(["a"], 1)]
  | _ => false)

/-! The proof gate over facts derived from content: path `[n]` holding a
single value `v` is a declaration `n`, a theorem iff `v` is even, with
`sorryAx` iff `v % 4 = 2`. -/

/-- The value of a path when all its writes agree. -/
def pick (l : List Nat) : Option Nat :=
  match l with
  | [] => none
  | v :: _ => if allEq l then some v else none

theorem pick_congr {l₁ l₂ : List Nat} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : pick l₁ = pick l₂ := by
  have he : allEq l₁ = allEq l₂ := by
    apply Bool.eq_iff_iff.2
    rw [allEq_iff, allEq_iff]
    simp only [h]
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons w ws => exact absurd ((h w).2 (List.mem_cons_self ..)) List.not_mem_nil
  | cons v vs =>
    cases l₂ with
    | nil => exact absurd ((h v).1 (List.mem_cons_self ..)) List.not_mem_nil
    | cons w ws =>
      show (if allEq (v :: vs) then some v else none) = (if allEq (w :: ws) then some w else none)
      rw [he]
      by_cases ha : allEq (w :: ws) = true
      · have hw : w ∈ v :: vs := (h w).2 (List.mem_cons_self ..)
        rw [if_pos ha, if_pos ha, (allEq_iff _).1 (he ▸ ha) v w (List.mem_cons_self ..) hw]
      · rw [if_neg ha, if_neg ha]

def vals (s : List (Path × Nat)) (p : Path) : List Nat := (s.filter (·.1 == p)).map (·.2)

def mkDecl (p : Path) (v : Nat) : Decl :=
  ⟨String.intercalate "/" p, "", [], if v % 4 = 2 then [sorryAx] else [], v % 2 == 0⟩

/-- Facts from content: path `p` whose writes all agree on `v` is a
declaration, a theorem iff `v` is even, with `sorryAx` iff `v % 4 = 2`. -/
def regFacts (s : List (Path × Nat)) : Facts :=
  (s.map (·.1)).eraseDups.filterMap fun p => (pick (vals s p)).map (mkDecl p)

theorem regFacts_congr {s s' : List (Path × Nat)} (h : ∀ x, x ∈ s ↔ x ∈ s') (d : Decl) :
    d ∈ regFacts s ↔ d ∈ regFacts s' := by
  have hv : ∀ p, pick (vals s p) = pick (vals s' p) := fun p => pick_congr fun x => by
    simp only [vals, List.mem_map, List.mem_filter, h]
  unfold regFacts
  simp only [List.mem_filterMap, List.mem_eraseDups, List.mem_map, hv, h]

def pol : Policy := ⟨[], fun _ => False⟩
instance : DecidablePred pol.approved := fun _ => isFalse id

def landedWrites (r : Repo RR) : List (Path × Nat) :=
  r.landed.flatMap fun c => c.edits.map fun e => (e.path, e.op)

def extractR (r : Repo RR) : Facts := regFacts (landedWrites r)

theorem holds_facts (s : List (Path × Nat)) (r : Repo RR) (h : Holds regBackend s r) (d : Decl) :
    d ∈ regFacts s ↔ d ∈ extractR r := by
  apply regFacts_congr
  rintro ⟨p, v⟩
  rw [h p v]
  unfold landedWrites opsAt
  simp only [List.mem_flatMap]
  exact exists_congr fun a => and_congr_right fun _ => mem_opsAt a p v

/-- The P1-P3 gate, decided on the engine's content. -/
abbrev proofGate : ExecGate regBackend (gate extractR pol) :=
  ExecGate.facts extractR regFacts holds_facts pol

theorem extractR_submit : SubmitInvariant extractR := by
  intro r c hn
  unfold extractR landedWrites
  rw [landed_submit hn]

/-- Every run of the test engine from `init` keeps P1-P3 against the initial
facts. -/
theorem test_engine_proofGate {s : State regBackend} (run : Exec proofGate State.init s) :
    ProofGate pol (extractR (State.init : State regBackend).repo) (extractR s.repo) :=
  exec_proofGate extractR regFacts holds_facts pol extractR_submit inv_init run

-- Proving `t` (0) then landing a conflicting write to it loses the proof: refused.
#guard lastOps (run [(·.submit (ch 1 [] [] [(["t"], 0)])), (·.land proofGate 1 none),
                     (·.submit (ch 2 [] [] [(["t"], 4)])), (·.land proofGate 2 none)]) ==
  ["gateRefused"]
-- Introducing a `sorry` theorem is refused (P2); a sorry-free one lands.
#guard lastOps (run [(·.submit (ch 1 [] [] [(["t"], 2)])), (·.land proofGate 1 none)]) ==
  ["gateRefused"]
-- Undoing the landing that proved `t` is refused too (P3 covers restores).
#guard lastOps (run [(·.submit (ch 1 [] [] [(["t"], 0)])), (·.land proofGate 1 none),
                     (·.undo proofGate none)]) == ["gateRefused"]

end Mochi.Impl.Tests
