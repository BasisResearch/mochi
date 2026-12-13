import Mochi.Remote.ReadLane

/-! # C27-R-writelane: a write that commutes need not wait its turn

`ParallelPlan` (change 671) proves that planning in parallel and committing in FIFO
order gives the serial FIFO's answers, and 673 built that lane. `ReadLane`
(C27-R-readlane) took requests that change nothing out of the commit order
altogether. What is left is the write side, and production shows the cost: a refresh
planned for 677 s, and a land and a resolve whose own plans took 297 s and 40 s
waited behind it with `queue_ms` 664 s and 568 s. Their plans were finished; they
were waiting for a turn.

A write cannot simply leave the order the way a read can: it moves the generation,
so the requests after it are planned on a different snapshot and `ReadOnly`'s
argument does not apply. What this module says is when a write may be committed
**early** — before earlier writes that are still pending — and have that be the
serial FIFO result rather than a different serial order.

The condition is commutation. If `r`'s footprint commutes with every earlier
still-pending write, then running `r` first changes no other request's answer and
leaves the same final generation, and `r`'s own answer is the one the serial order
gives it. `writeEarly_eq` is that statement: the two orders differ by moving `r`'s
entry in the answer list and by nothing else.

Why this is not `ReadLane`'s theorem with a different name: a read-only request is
answered at the generation it *read*, which `ReadLane` is explicit is weaker than
the serial answer at its turn. Here the commuting write's answer **is** its serial
answer (`old_after_commute`), because commutation says the earlier writes do not
change it. Note also that `ReadOnly` does not imply `Commutes`: a read's answer does
depend on the generation it reads, so it fails `ansR` below.

Nothing in `ParallelPlan` or `ReadLane` changes; this imports them and adds to them.
The serial fold is theirs (`ReadLane.gen`/`ReadLane.vals`, tied to
`ParallelPlan.runFIFO_eq_serial` by `ReadLane.serial_eq`), so these theorems are
about the same serial order 671's are.
-/

namespace Mochi.Remote.WriteLane

open Mochi.Remote.ReadLane

variable {Q A : Type}

/-- **Two requests commute.** `old g q` is the plan for `q` on generation `g` and
`advance g v` is the generation the commit of `v` leaves, so this says: running `a`
first does not change `b`'s answer, running `b` first does not change `a`'s, and
either order leaves the same generation. In the daemon this is the footprint test —
neither request writes a key the other reads or writes — and the shell owns that
test, exactly as it owns `recheck`'s two premises in 673. -/
structure Commutes (old : Nat → Q → A) (advance : Nat → A → Nat) (a b : Q) : Prop where
  /-- `b`'s answer is the same whether or not `a` committed first. -/
  ansR : ∀ g, old (advance g (old g a)) b = old g b
  /-- `a`'s answer is the same whether or not `b` committed first. -/
  ansW : ∀ g, old (advance g (old g b)) a = old g a
  /-- Both orders leave the same generation. -/
  genEq : ∀ g, advance (advance g (old g a)) (old (advance g (old g a)) b)
      = advance (advance g (old g b)) (old (advance g (old g b)) a)

/-- Commutation is symmetric, so "commutes with every earlier pending write" does
not depend on which side the lane asks about. -/
theorem Commutes.symm {old : Nat → Q → A} {advance : Nat → A → Nat} {a b : Q}
    (h : Commutes old advance a b) : Commutes old advance b a :=
  ⟨h.ansW, h.ansR, fun g => (h.genEq g).symm⟩

/-- **A commuting write's answer is its serial answer.** Committing it before the
earlier pending writes `pre` gives it the same plan it would have got at its own
turn, so nothing is approximated here. -/
theorem old_after_commute {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (pre : List Q) (h : ∀ w ∈ pre, Commutes old advance w r) (g : Nat) :
    old (gen old advance pre g) r = old g r := by
  induction pre generalizing g with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (List.mem_cons_self ..)
    have hrest : ∀ x ∈ ws, Commutes old advance x r :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [gen]
    rw [ih hrest (advance g (old g w)), hw.ansR g]

/-- **The earlier writes' answers do not change.** Running `r` first leaves every
request in `pre` with the answer it had. -/
theorem vals_after_commute {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (pre : List Q) (h : ∀ w ∈ pre, Commutes old advance w r) (g : Nat) :
    vals old advance pre (advance g (old g r)) = vals old advance pre g := by
  induction pre generalizing g with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (List.mem_cons_self ..)
    have hrest : ∀ x ∈ ws, Commutes old advance x r :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    -- rewrite the generation first: `ansW` would otherwise rewrite inside it and
    -- destroy the pattern `genEq` matches on.
    have hG : advance (advance g (old g r)) (old (advance g (old g r)) w)
        = advance (advance g (old g w)) (old (advance g (old g w)) r) := (hw.genEq g).symm
    simp only [vals]
    rw [hG, ih hrest (advance g (old g w)), hw.ansW g]

/-- **And the generation ends up the same.** Running `r` then `pre` reaches exactly
the generation `pre` then `r` reaches. -/
theorem gen_after_commute {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (pre : List Q) (h : ∀ w ∈ pre, Commutes old advance w r) (g : Nat) :
    gen old advance pre (advance g (old g r))
      = advance (gen old advance pre g) (old (gen old advance pre g) r) := by
  induction pre generalizing g with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (List.mem_cons_self ..)
    have hrest : ∀ x ∈ ws, Commutes old advance x r :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [gen]
    rw [← hw.genEq g]
    exact ih hrest (advance g (old g w))

/-- The generation the tail of the queue starts from, written once: it is where the
queue stands after `pre` and `r` have both committed, in either order. -/
theorem gen_pre_append_single {old : Nat → Q → A} {advance : Nat → A → Nat} (r : Q)
    (pre : List Q) (g : Nat) :
    gen old advance (pre ++ [r]) g
      = advance (gen old advance pre g) (old (gen old advance pre g) r) := by
  rw [gen_append]; rfl

/-- **The theorem.** `r` is a write whose footprint commutes with every earlier
still-pending write `pre`. Committing `r` as soon as it is planned — ahead of `pre` —
gives the serial FIFO's final generation, and an answer list that is the serial
FIFO's with `r`'s own entry moved to the front and **no other change**: `pre`'s
answers are the same, `post`'s are the same and start from the same generation, and
`r`'s own answer is `old g r`, the plan it was already holding. -/
theorem writeEarly_eq {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (pre : List Q) (h : ∀ w ∈ pre, Commutes old advance w r) (post : List Q) (g : Nat) :
    gen old advance (r :: (pre ++ post)) g = gen old advance (pre ++ r :: post) g
    ∧ vals old advance (r :: (pre ++ post)) g
        = old g r :: (vals old advance pre g
            ++ vals old advance post (gen old advance (pre ++ [r]) g))
    ∧ vals old advance (pre ++ r :: post) g
        = vals old advance pre g
            ++ old g r :: vals old advance post (gen old advance (pre ++ [r]) g) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gen, gen_append]
    rw [gen_after_commute pre h g]
  · simp only [vals, vals_append]
    rw [vals_after_commute pre h g, gen_after_commute pre h g, gen_pre_append_single]
  · rw [vals_append, gen_pre_append_single]
    simp only [vals]
    rw [old_after_commute pre h g]

/-- The final generation alone, for the shell: a commuting write committed early
leaves the queue where the serial FIFO leaves it. -/
theorem writeEarly_gen {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (pre : List Q) (h : ∀ w ∈ pre, Commutes old advance w r) (post : List Q) (g : Nat) :
    gen old advance (r :: (pre ++ post)) g = gen old advance (pre ++ r :: post) g :=
  (writeEarly_eq pre h post g).1

/-- A whole block of pending writes that all commute with `r` may be bypassed at
once, which is what the lane does: it tests `r` against every write still in the
queue ahead of it, not against one. This is `writeEarly_eq` read with `pre` as that
block, stated separately because it is the shell's actual precondition. -/
theorem writeEarly_past_block {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (pending : List Q) (h : ∀ w ∈ pending, Commutes old advance w r) (g : Nat) :
    gen old advance (r :: pending) g = gen old advance (pending ++ [r]) g
    ∧ vals old advance (r :: pending) g = old g r :: vals old advance pending g
    ∧ vals old advance (pending ++ [r]) g = vals old advance pending g ++ [old g r] := by
  have hx := writeEarly_eq pending h [] g
  simp only [List.append_nil, vals, List.append_nil] at hx
  exact hx

/-- **The production incident as a closed control.** `old g q = q`: each write's plan
does not depend on the generation it was planned on, and `advance g v = g + v`, so
any two of these writes commute (addition is commutative and the answers are
generation-independent). Request `3` is the slow one at the head; `1` and `2` are
behind it. Committing them ahead of it gives the same answers and the same final
generation as the serial FIFO — so the 664 s and 568 s waits bought nothing. -/
theorem commuting_writes_need_not_wait :
    let old : Nat → Nat → Nat := fun _ q => q
    let advance : Nat → Nat → Nat := fun g v => g + v
    gen old advance ([1, 2] ++ [3]) 0 = gen old advance (3 :: [1, 2]) 0
    ∧ gen old advance ([1, 2] ++ [3]) 0 = 6
    ∧ vals old advance ([1, 2] ++ [3]) 0 = [1, 2, 3]
    ∧ vals old advance (3 :: [1, 2]) 0 = [3, 1, 2] := by
  decide

/-- **Why the condition is needed**, as a closed control: with answers that depend
on the generation (`old g q = g * 10 + q`) two writes do not commute, and reordering
them changes what the requests are told — `[1, 12]` against `[2, 11]`. So the lane
may not reorder writes it has not tested. -/
theorem non_commuting_writes_may_not_be_reordered :
    let old : Nat → Nat → Nat := fun g q => g * 10 + q
    let advance : Nat → Nat → Nat := fun g _ => g + 1
    vals old advance ([2] ++ [1]) 0 ≠ vals old advance (1 :: [2]) 0
    ∧ vals old advance ([2] ++ [1]) 0 = [2, 11]
    ∧ vals old advance (1 :: [2]) 0 = [1, 12] := by
  decide

end Mochi.Remote.WriteLane
