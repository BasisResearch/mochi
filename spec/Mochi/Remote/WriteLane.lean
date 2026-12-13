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



/-! ## From footprints to commutation

`Commutes` is what the lane needs, but it is not what the lane can *test*: it
quantifies over every generation. What the lane can test is footprints — the keys a
request's plan reads and the keys its commit writes. This section proves the bridge,
so the shell's test is a theorem rather than a comment.

The reading of the three hypotheses, and which part of the system owes each:

* `det` — a request's plan depends only on the state at the keys its footprint
  names. This is footprint determinism, and it is exactly what `Foot.PartSound`
  says about the daemon's planner (`planF` on a `FootOK` state plans what
  `daemonPlan` plans on the full state). C27-S4 is proving it part by part.
* `loc` — a commit changes the state only at the keys the committer writes.
* `swap` — two commits whose write sets are disjoint reach the same state in either
  order. This is a property of the store's update operation, not of footprints, so
  it cannot be derived here; it is the one obligation that remains.

What is bought: **`det` and `loc` alone discharge two of `Commutes`'s three clauses**
(`ansR` and `ansW` — neither request's answer changes), from nothing but Bernstein's
disjointness. Only `genEq` needs `swap`. So the shell's obligation shrinks from "these
two requests commute" to "the store applies disjoint updates in either order", which
is a much smaller and much more checkable claim.

What is **not** covered, and the lane must not pretend otherwise: the event log.
`gen`/`vals` are the generation and the answers; a request's appended events are
neither. Two requests that commute in this sense still land their audit events in
commit order rather than admission order, so for a request whose only side effect is
an `appendAfter` — `workspace new` is the one that matters — reordering is observable
in the log even though every answer and the final generation are unchanged. That is a
weakening of 671's acceptance criterion (which includes the ordered event log) and is
the lead's to accept before such a request is enabled, exactly as C27-R-planlane says
of the read case.
-/

section Footprint

variable {S K V : Type}

/-- `Commutes` over an arbitrary state rather than a generation index. At `S := Nat`
with `plan := old` and `commit := advance` it is `Commutes` clause for clause
(`commutes_of_commutesOn`). -/
structure CommutesOn (plan : S → Q → A) (commit : S → A → S) (a b : Q) : Prop where
  ansR : ∀ s, plan (commit s (plan s a)) b = plan s b
  ansW : ∀ s, plan (commit s (plan s b)) a = plan s a
  genEq : ∀ s, commit (commit s (plan s a)) (plan (commit s (plan s a)) b)
      = commit (commit s (plan s b)) (plan (commit s (plan s b)) a)

theorem commutes_of_commutesOn {old : Nat → Q → A} {advance : Nat → A → Nat} {a b : Q}
    (h : CommutesOn old advance a b) : Commutes old advance a b :=
  ⟨h.ansR, h.ansW, h.genEq⟩

/-- **Bernstein's conditions** on two requests' footprints: neither writes a key the
other reads, and they do not write a common key. This is what the lane tests. -/
def FpDisjoint (reads writes : Q → List K) (a b : Q) : Prop :=
  (∀ k ∈ writes a, k ∉ reads b) ∧ (∀ k ∈ writes b, k ∉ reads a)
    ∧ (∀ k ∈ writes a, k ∉ writes b)

theorem FpDisjoint.symm {reads writes : Q → List K} {a b : Q}
    (h : FpDisjoint reads writes a b) : FpDisjoint reads writes b a :=
  ⟨h.2.1, h.1, fun k hk hk' => h.2.2 k hk' hk⟩

/-- **The footprint test is sound.** Disjoint footprints commute, given footprint
determinism (`det`), write locality (`loc`) and the store's disjoint-update
commutation (`swap`). Note where each hypothesis is used: `ansR` and `ansW` come from
`det` and `loc` alone, so the answers are safe on footprints; only `genEq` appeals to
`swap`. -/
theorem commutesOn_of_disjoint
    {plan : S → Q → A} {commit : S → A → S}
    {reads writes : Q → List K} {view : S → K → V}
    (det : ∀ (s s' : S) (q : Q), (∀ k ∈ reads q, view s k = view s' k) → plan s q = plan s' q)
    (loc : ∀ (s : S) (q : Q) (k : K), k ∉ writes q → view (commit s (plan s q)) k = view s k)
    (swap : ∀ (s : S) (x y : Q), (∀ k ∈ writes x, k ∉ writes y) →
        commit (commit s (plan s x)) (plan (commit s (plan s x)) y)
      = commit (commit s (plan s y)) (plan (commit s (plan s y)) x))
    {a b : Q} (h : FpDisjoint reads writes a b) :
    CommutesOn plan commit a b where
  ansR := fun s => det _ _ b (fun k hk => loc s a k (fun hw => h.1 k hw hk))
  ansW := fun s => det _ _ a (fun k hk => loc s b k (fun hw => h.2.1 k hw hk))
  genEq := fun s => swap s a b h.2.2

/-- **What the lane relies on, end to end.** A write whose footprint is disjoint from
every earlier still-pending write's may be committed as soon as it is planned, and
the queue then gives the serial FIFO's final generation and every request the serial
FIFO's answer, with the early write's own entry moved to the front of the answer list
and nothing else changed. This is `writeEarly_eq` with its commutation hypothesis
discharged by the footprint test. -/
theorem writeEarly_footprint {old : Nat → Q → A} {advance : Nat → A → Nat}
    {reads writes : Q → List K} {view : Nat → K → V}
    (det : ∀ (s s' : Nat) (q : Q), (∀ k ∈ reads q, view s k = view s' k) → old s q = old s' q)
    (loc : ∀ (s : Nat) (q : Q) (k : K), k ∉ writes q → view (advance s (old s q)) k = view s k)
    (swap : ∀ (s : Nat) (x y : Q), (∀ k ∈ writes x, k ∉ writes y) →
        advance (advance s (old s x)) (old (advance s (old s x)) y)
      = advance (advance s (old s y)) (old (advance s (old s y)) x))
    (pre : List Q) {r : Q} (h : ∀ w ∈ pre, FpDisjoint reads writes w r)
    (post : List Q) (g : Nat) :
    gen old advance (r :: (pre ++ post)) g = gen old advance (pre ++ r :: post) g
    ∧ vals old advance (r :: (pre ++ post)) g
        = old g r :: (vals old advance pre g
            ++ vals old advance post (gen old advance (pre ++ [r]) g))
    ∧ vals old advance (pre ++ r :: post) g
        = vals old advance pre g
            ++ old g r :: vals old advance post (gen old advance (pre ++ [r]) g) :=
  writeEarly_eq pre
    (fun w hw => commutes_of_commutesOn (commutesOn_of_disjoint det loc swap (h w hw))) post g

/-- A request that writes nothing at all has an empty write set, so it is footprint
disjoint from every request whose reads it does not write — vacuously, from every
request. This is the degenerate case the read lane already handles, kept here so the
write lane's test subsumes it rather than special-casing it. -/
theorem fpDisjoint_of_no_writes {reads writes : Q → List K} {a b : Q}
    (ha : writes a = []) (hb : writes b = []) : FpDisjoint reads writes a b := by
  refine ⟨?_, ?_, ?_⟩ <;> intro k hk <;> simp [ha, hb] at hk

end Footprint

/-! ## The case the lane actually enables, and why it is only that one

The footprint bridge above is general, but one of its hypotheses is **false** for
Mochi's real writes, and it is worth saying exactly where. `swap` asks that two
commits with disjoint write sets reach the same state in either order. Mochi's store
is an append-only log: a commit that appends a change gives it the next change id.
Append `a` then `b` and append `b` then `a` and the two changes carry *swapped ids*,
so the states are not equal and `swap` fails — whatever the footprints say. Two
appending writes therefore do not commute, and no footprint test can make them.

What is left, and it is exactly the lead's two cases, is the writes that append no
change: a plan with `batch = none`. Those leave the generation where they found it,
which is `ReadLane.ReadOnly`, and **two such requests always commute, with no further
hypothesis** (`commutes_of_readOnly`). `workspace new` is one: no batch, only an
audit `appendAfter`. A `refresh` is another while it does not have to merge heads.
"Refresh or resolve of different workspaces with no land between" is precisely the
condition that no appending write sits between them, i.e. that every earlier pending
request is batchless too — which is what `writeEarly_noAdvance` assumes and what the
shell tests.

So the lane's test is on plans, not on a footprint computation: commit a candidate
early only when its own plan has `batch = none` **and** every earlier still-pending
candidate's plan has `batch = none`. The footprint section stays because it is what a
future lane would need if the store ever grows an update that does commute, and
because `det`/`loc` already discharge two of the three clauses for free.
-/

/-- **Two requests that append nothing always commute.** No footprint hypothesis is
needed: each leaves the generation where it found it, so neither can change the
other's plan and both orders end in the same place. This is what licenses the write
lane's enabled case. -/
theorem commutes_of_readOnly {old : Nat → Q → A} {advance : Nat → A → Nat} {a b : Q}
    (ha : ReadOnly old advance a) (hb : ReadOnly old advance b) :
    Commutes old advance a b where
  ansR := fun g => by rw [ha g]
  ansW := fun g => by rw [hb g]
  genEq := fun g => by rw [ha g, hb g, ha g]

/-- **The lane's statement, fully proved.** `r` appends nothing and so does every
earlier still-pending request. Then committing `r` as soon as it is planned gives the
serial FIFO's final generation; `r`'s answer computed at admission **is** its serial
answer (`old g r`, not merely its answer at the generation it read); and every other
request's answer is unchanged. There is no leftover hypothesis here — this is the
case the shell enables. -/
theorem writeEarly_noAdvance {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (pre : List Q) (hpre : ∀ w ∈ pre, ReadOnly old advance w)
    (hr : ReadOnly old advance r) (post : List Q) (g : Nat) :
    gen old advance (r :: (pre ++ post)) g = gen old advance (pre ++ r :: post) g
    ∧ old (gen old advance pre g) r = old g r
    ∧ vals old advance (pre ++ r :: post) g
        = vals old advance pre g ++ old g r :: vals old advance post g
    ∧ vals old advance (r :: (pre ++ post)) g
        = old g r :: (vals old advance pre g ++ vals old advance post g) := by
  have hg : gen old advance pre g = g := gen_all_readOnly pre hpre g
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact writeEarly_gen pre (fun w hw => commutes_of_readOnly (hpre w hw) hr) post g
  · rw [hg]
  · rw [vals_append, hg, vals_cons_readOnly hr]
  · simp only [vals, hr g, vals_append, hg]

/-- The lane's test is on plans: a candidate may be committed early when it appends
nothing and every earlier pending candidate appends nothing. Stated as the shell
uses it, over the whole pending block. -/
theorem writeEarly_block_noAdvance {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (pending : List Q) (hp : ∀ w ∈ pending, ReadOnly old advance w)
    (hr : ReadOnly old advance r) (g : Nat) :
    gen old advance (r :: pending) g = gen old advance (pending ++ [r]) g
    ∧ vals old advance (pending ++ [r]) g = vals old advance pending g ++ [old g r]
    ∧ vals old advance (r :: pending) g = old g r :: vals old advance pending g := by
  have hx := writeEarly_noAdvance pending hp hr [] g
  simp only [List.append_nil, vals] at hx
  exact ⟨hx.1, hx.2.2.1, hx.2.2.2⟩

/-- **Why an appending write is left disabled**, as a closed control. `old g q = g`
(a plan sees the generation it was made on) and `advance g v = g + 1` (every commit
appends). Request `7` committed ahead of `5` gets answer `0` where the serial order
gives it `1`, and `5` gets `1` where the serial order gives it `0`: the ids are
swapped, which is the append-only log in miniature. So the lane must refuse to
reorder a candidate that carries a batch. -/
theorem appending_writes_do_not_commute :
    let old : Nat → Nat → Nat := fun g _ => g
    let advance : Nat → Nat → Nat := fun g _ => g + 1
    vals old advance ([5] ++ [7]) 0 = [0, 1]
    ∧ vals old advance (7 :: [5]) 0 = [0, 1]
    ∧ old (gen old advance [5] 0) 7 ≠ old 0 7 := by
  decide


/-! ## What the lane can test, and the one thing it cannot

The theorems above need to know that the **earlier** pending requests append nothing.
The lane cannot know that: the earlier requests are precisely the ones whose plans are
not finished yet — that is why it is blocked on them. So the test has to be one-sided,
and this is what a one-sided test buys.

If the candidate `r` appends nothing, then committing it ahead of everything still
pending leaves the generation exactly where it was and gives **every other request its
serial FIFO answer**, whatever those other requests are (`batchless_early_harmless`).
Two of `Commutes`'s three clauses hold from `r` alone: `ansW` (no earlier request's
answer can change, because the state did not move) and `genEq`. The clause that does
**not** follow is `ansR`, about `r`'s *own* answer: `r` is answered `old g r`, the plan
it made when it was admitted, where the serial order would answer it
`old (gen pre g) r`, at its turn. Those agree exactly when the earlier writes change
nothing `r` reads — which is `FpDisjoint`, untestable here, or `pre` all batchless,
which is `writeEarly_noAdvance`.

That is the same weakening `ReadLane` took for reads and that C27-R-planlane says the
lead should accept explicitly: the request is answered at the generation it was
admitted on rather than at its turn. For a batchless write it costs, in addition, the
audit event's place in the log. Nothing else is given up, and nothing any other
request sees changes.
-/

/-- **A batchless candidate may be committed early without disturbing anyone.** The
generation does not move and every other request gets exactly its serial FIFO answer.
The early request's own answer is `old g r`, the plan it was holding.

**The weakening this licenses, and its acceptance.** `old g r` is the plan the request
made on the generation it was *admitted* on; the serial order would answer it
`old (gen pre g) r`, on the generation of its turn. The two agree when the earlier
pending writes change nothing it reads (`FpDisjoint`) or when they are all batchless
(`writeEarly_noAdvance`), and the lane can test neither, because the earlier requests
are the ones still being planned. In addition, the request's audit event takes its
place in the event log at the commit rather than at the admission, so 671's ordered
event log records the commit order.

Nothing any other request sees changes: that is the content of this theorem. The lead
accepted this weakening for the write lane on 2026-12-13, as the same weakening
accepted for the read lane in change 684. `--no-write-lane` restores 673's strict
admission order. -/
theorem batchless_early_harmless {old : Nat → Q → A} {advance : Nat → A → Nat} {r : Q}
    (hr : ReadOnly old advance r) (rest : List Q) (g : Nat) :
    gen old advance (r :: rest) g = gen old advance rest g
    ∧ vals old advance (r :: rest) g = old g r :: vals old advance rest g :=
  ⟨gen_cons_readOnly hr rest g, vals_cons_readOnly hr rest g⟩

end Mochi.Remote.WriteLane
