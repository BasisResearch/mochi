import Mochi.Remote.PlanChild

/-! Speculative planning with FIFO validation. The generation indexes a ghost
history of immutable snapshot bundles; it is not a hash or a workspace base. -/
namespace Mochi.Remote.ParallelPlan

/-- A computed value with its original planner equation. Proofs erase at runtime. -/
structure Ticket {Q A : Type} (old : Nat → Q → A) (req : Q) where
  generation : Nat
  value : A
  sound : value = old generation req

def capture {Q A : Type} (old : Nat → Q → A) (generation : Nat) (req : Q) : Ticket old req :=
  ⟨generation, old generation req, rfl⟩

theorem capture_eq {Q A : Type} (old : Nat → Q → A) (generation : Nat) (req : Q) :
    (capture old generation req).value = old generation req := rfl

/-- The commit lane checks the publication generation, and recomputes if stale. -/
def recheck {Q A : Type} (old : Nat → Q → A) (current : Nat) {req : Q}
    (candidate : Ticket old req) : A :=
  if candidate.generation = current then candidate.value else old current req

/-- Either branch gives exactly the old planner on the current snapshot. -/
theorem recheck_eq {Q A : Type} (old : Nat → Q → A) (current : Nat) {req : Q}
    (candidate : Ticket old req) : recheck old current candidate = old current req := by
  unfold recheck
  split
  · rename_i h
    rw [candidate.sound, h]
  · rfl

/-- Successful commits consume candidates in FIFO order. `advance` models the
unchanged serial commit's next generation; a batchless plan need not advance it. -/
def runFIFO {Q A : Type} (old : Nat → Q → A) (advance : Nat → A → Nat)
    (candidates : List (Sigma fun req => Ticket old req)) (initial : Nat × List A) : Nat × List A :=
  candidates.foldl (fun state c =>
    let value := recheck old state.1 c.2
    (advance state.1 value, state.2 ++ [value])) initial

/-- The entire ordered list of accepted values and the final generation equal
the ordinary serial FIFO fold, for any speculative completion order/generations. -/
theorem runFIFO_eq_serial {Q A : Type} (old : Nat → Q → A) (advance : Nat → A → Nat)
    (candidates : List (Sigma fun req => Ticket old req)) (initial : Nat × List A) :
    runFIFO old advance candidates initial =
      (candidates.map Sigma.fst).foldl (fun state req =>
        let value := old state.1 req
        (advance state.1 value, state.2 ++ [value])) initial := by
  simp only [runFIFO, recheck_eq, List.foldl_map]

/-- Feed the validated value into the existing durable daemon machine. -/
def validatedWait (snapshots : Nat → SnapT) (old : Nat → ReqB → SnapT → Plan)
    (current now : Nat) (req : ReqB)
    (candidate : Ticket (fun g (x : Nat × ReqB) => old x.1 x.2 (snapshots g)) (now, req))
    (s : DStateT) : Option DStateT :=
  waitStep (dNextT (fun _ _ _ => recheck _ current candidate) s) (now, req)

/-- The state entering commit is exactly the old serial worker's state. Hence
its WAL calls, begin/ack, resulting snapshot and reply use the existing proofs. -/
theorem validatedWait_eq (snapshots : Nat → SnapT) (old : Nat → ReqB → SnapT → Plan)
    (current now : Nat) (req : ReqB)
    (candidate : Ticket (fun g (x : Nat × ReqB) => old x.1 x.2 (snapshots g)) (now, req))
    {s : DStateT} (hs : planSnapT s = some (snapshots current)) :
    validatedWait snapshots old current now req candidate s =
      waitStep (dNextT old s) (now, req) := by
  unfold validatedWait
  rw [recheck_eq]
  exact waitStep_const hs now req

/-- A minimal writer control: all nine candidates were made at generation zero,
but every successful commit advances the generation. Validation returns the
serial sequence, rather than reusing nine copies of the zero-generation value. -/
theorem nine_stale_candidates :
    let old : Nat → Nat → Nat := fun generation _ => generation
    let candidates := (List.range 9).map fun req =>
      (⟨req, capture old 0 req⟩ : Sigma fun req => Ticket old req)
    runFIFO old (fun generation _ => generation + 1) candidates (0, []) = (9, List.range 9) := by
  decide

end Mochi.Remote.ParallelPlan
