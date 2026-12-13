import Mochi.Remote.ParallelPlan

/-! # C27-R-readlane: a read-only request needs no place in the commit order

`ParallelPlan` (change 671) proves that planning in parallel and committing in FIFO
order gives the serial FIFO's answers. It keeps *every* request in that order, and
production showed what that costs: on 2026-12-13 between 04:05 and 04:16 box time a
`conflicts` planned for 585 s, and a landing, three `workspace new`s and a refresh
that arrived after it waited behind it — `queue_ms` 486,156 to 558,112 — with their
own plans already finished (`plan_ms` under 1 s for the `workspace new`s). They all
answered within a second of the `conflicts`. The queue was held by a request that
writes nothing.

This module says when a request may be taken out of that order, and what is then
true. The answer is: when running it changes no state. Such a request **commutes**
with everything around it, so answering it from the snapshot it read — linearised at
that snapshot's generation — is a serial FIFO answer, not an approximation of one.

Nothing in `ParallelPlan` changes; this imports it and adds to it.
-/

namespace Mochi.Remote.ReadLane

variable {Q A : Type}

/-- The generation after running `reqs` one at a time from `g`, each on the
generation the one before it left. This is the generation component of the serial
FIFO fold `ParallelPlan.runFIFO_eq_serial` reduces `runFIFO` to (`serial_eq`). -/
def gen (old : Nat → Q → A) (advance : Nat → A → Nat) : List Q → Nat → Nat
  | [], g => g
  | r :: rest, g => gen old advance rest (advance g (old g r))

/-- The answers `reqs` produce, run that same way. -/
def vals (old : Nat → Q → A) (advance : Nat → A → Nat) : List Q → Nat → List A
  | [], _ => []
  | r :: rest, g => old g r :: vals old advance rest (advance g (old g r))

/-- **A request that changes nothing.** `advance` is the commit's next generation,
so a request whose answer leaves the generation where it was is one that wrote
nothing: no batch, no server action, no append. In the daemon these are `conflicts`,
`obligations` and `status`, whose plans are `outJ`/`say` and an exit code and
nothing else. `workspace new` is **not** one of them: it appends an audit event, so
its place in the order is observable. -/
def ReadOnly (old : Nat → Q → A) (advance : Nat → A → Nat) (q : Q) : Prop :=
  ∀ g, advance g (old g q) = g

theorem gen_append (old : Nat → Q → A) (advance : Nat → A → Nat) (a b : List Q) (g : Nat) :
    gen old advance (a ++ b) g = gen old advance b (gen old advance a g) := by
  induction a generalizing g with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, gen, ih]

theorem vals_append (old : Nat → Q → A) (advance : Nat → A → Nat) (a b : List Q) (g : Nat) :
    vals old advance (a ++ b) g
      = vals old advance a g ++ vals old advance b (gen old advance a g) := by
  induction a generalizing g with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, vals, gen, ih, List.cons_append]

/-- A read-only request leaves the generation exactly where it found it. -/
theorem gen_cons_readOnly {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (hr : ReadOnly old advance r) (rest : List Q) (g : Nat) :
    gen old advance (r :: rest) g = gen old advance rest g := by
  simp only [gen, hr g]

/-- Its answer, too, is the one the serial order gives it on the generation it read:
the requests after it are planned on that same generation. -/
theorem vals_cons_readOnly {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (hr : ReadOnly old advance r) (rest : List Q) (g : Nat) :
    vals old advance (r :: rest) g = old g r :: vals old advance rest g := by
  simp only [vals, hr g]

/-- **Taking a read-only request out of the commit order changes nothing for anyone
else.** Wherever it sat, the generation the rest of the queue runs on is the same,
so every other request's answer is the same, and the final generation is the same.
-/
theorem gen_drop_readOnly {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (hr : ReadOnly old advance r) (pre post : List Q) (g : Nat) :
    gen old advance (pre ++ r :: post) g = gen old advance (pre ++ post) g := by
  rw [gen_append, gen_append, gen_cons_readOnly hr]

/-- And its own answer is `old` on the generation it read — the value the serial
order gives it at that point. So the daemon may answer it from the bundle it pinned,
outside the order, and still be answering serially. -/
theorem vals_drop_readOnly {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (hr : ReadOnly old advance r) (pre post : List Q) (g : Nat) :
    vals old advance (pre ++ r :: post) g
      = vals old advance pre g
          ++ old (gen old advance pre g) r :: vals old advance post (gen old advance pre g) := by
  rw [vals_append, vals_cons_readOnly hr]

/-- The three facts together, which is what the shell relies on: the writes see the
same generations, they produce the same answers, and the read's answer is the serial
one for the generation it read. `vals_append` is the "without it" side, so the two
differ by exactly the read's own entry. -/
theorem readOnly_outside_commit {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (hr : ReadOnly old advance r) (pre post : List Q) (g : Nat) :
    gen old advance (pre ++ r :: post) g = gen old advance (pre ++ post) g
    ∧ vals old advance (pre ++ r :: post) g
        = vals old advance pre g
            ++ old (gen old advance pre g) r :: vals old advance post (gen old advance pre g)
    ∧ vals old advance (pre ++ post) g
        = vals old advance pre g ++ vals old advance post (gen old advance pre g) :=
  ⟨gen_drop_readOnly hr pre post g, vals_drop_readOnly hr pre post g,
    vals_append old advance pre post g⟩

/-- `gen` and `vals` are the serial FIFO fold that `ParallelPlan.runFIFO_eq_serial`
reduces `runFIFO` to, so the theorems above are about the same serial order 671's
are. `runFIFO_eq_serial`'s right-hand side is this fold on the request list. -/
theorem serial_eq (old : Nat → Q → A) (advance : Nat → A → Nat) (reqs : List Q)
    (g : Nat) (vs : List A) :
    reqs.foldl (fun state req =>
      let value := old state.1 req
      (advance state.1 value, state.2 ++ [value])) (g, vs)
      = (gen old advance reqs g, vs ++ vals old advance reqs g) := by
  induction reqs generalizing g vs with
  | nil => simp [gen, vals]
  | cons x xs ih => simp only [List.foldl_cons, ih, gen, vals, List.append_assoc,
      List.cons_append, List.nil_append]

/-- The 04:05 incident as a closed control. Request `0` is read-only (its answer is
a multiple of ten, which `advance` leaves alone); `1, 2, 3` are writes. With the read
at the head of the queue the writes answer `1, 12, 23` and the queue ends at
generation 3 — exactly what they answer with the read taken out of the order
altogether. The read's own answer is the generation it read. So nothing was gained by
making them wait for it. -/
theorem head_read_does_not_block :
    let old : Nat → Nat → Nat := fun g q => g * 10 + q
    let advance : Nat → Nat → Nat := fun g v => if v % 10 == 0 then g else g + 1
    gen old advance (0 :: [1, 2, 3]) 0 = gen old advance [1, 2, 3] 0
    ∧ gen old advance [1, 2, 3] 0 = 3
    ∧ vals old advance (0 :: [1, 2, 3]) 0 = 0 :: vals old advance [1, 2, 3] 0
    ∧ vals old advance [1, 2, 3] 0 = [1, 12, 23] := by
  decide

/-- A read-only request is read-only wherever it is put, so a queue of them in any
order answers as the serial order does and never moves the generation. -/
theorem gen_all_readOnly {old : Nat → Q → A} {advance : Nat → A → Nat}
    (reqs : List Q) (hr : ∀ r ∈ reqs, ReadOnly old advance r) (g : Nat) :
    gen old advance reqs g = g := by
  induction reqs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [gen_cons_readOnly (hr x (List.mem_cons_self ..))]
    exact ih (fun r hm => hr r (List.mem_cons_of_mem _ hm)) g

end Mochi.Remote.ReadLane
