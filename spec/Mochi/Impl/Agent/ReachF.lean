import Mochi.Impl.Agent.Reach
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Reachability by breadth-first search (C16)

`reachB es a b` closes a list of vertices under the whole edge list, round after round, with list
membership tests: its cost is edges × reached vertices × depth, and callers ask it once per pair
(`staleBy`, `diffOf` in `mochi forge site`). `pastF adj n a` searches from `a` once over an
adjacency map (`adjOf`, `mem_adjOf`), expanding only the newest vertices, with `n` rounds of fuel;
`reachA adj n es a` is its membership test, or `reachB es a` if the fuel ran out. `reachA_eq`:
for the adjacency of `es` it is `reachB es a`, for every edge list and any fuel, with no
assumption on the graph.
-/

namespace Mochi.Impl.Agent

/-- The successors of each vertex. -/
def adjOf (es : List (Nat × Nat)) : Std.HashMap Nat (List Nat) :=
  es.foldr (fun e m => m.insert e.1 (e.2 :: m.getD e.1 [])) {}

theorem mem_adjOf (x y : Nat) : ∀ es : List (Nat × Nat), y ∈ (adjOf es).getD x [] ↔ (x, y) ∈ es
  | [] => by simp [adjOf]
  | (e1, e2) :: es => by
    have ih := mem_adjOf x y es
    unfold adjOf at ih ⊢
    rw [List.foldr_cons, Std.HashMap.getD_insert]
    by_cases hx : e1 = x
    · subst hx
      simp only [beq_self_eq_true, if_true, List.mem_cons, ih, Prod.mk.injEq, true_and]
    · have hb : (e1 == x) = false := by simpa using hx
      simp only [hb, Bool.false_eq_true, if_false, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · exact .inr
      · rintro (⟨h, -⟩ | h)
        · exact absurd h.symm hx
        · exact h

/-- One round: every successor of the frontier not yet seen joins the next frontier. -/
def expand (adj : Std.HashMap Nat (List Nat)) (fr : List Nat) (seen : Std.HashSet Nat) :
    List Nat × Std.HashSet Nat :=
  fr.foldl (fun acc x => (adj.getD x []).foldl (fun acc y =>
    if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc) ([], seen)

def pastGo (adj : Std.HashMap Nat (List Nat)) : Nat → List Nat → Std.HashSet Nat → Option (Std.HashSet Nat)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n + 1, fr, seen =>
    let r := expand adj fr seen
    pastGo adj n r.1 r.2

/-- The vertices one or more edges from `a`, when the search ends within `n` rounds. -/
def pastF (adj : Std.HashMap Nat (List Nat)) (n : Nat) (a : Nat) : Option (Std.HashSet Nat) :=
  let s0 := adj.getD a []
  pastGo adj n s0 (s0.foldl (·.insert ·) {})

/-- Reachability from `a`: the search's set, or `reachB` if the fuel ran out. -/
def reachA (adj : Std.HashMap Nat (List Nat)) (n : Nat) (es : List (Nat × Nat)) (a : Nat) : Nat → Bool :=
  match pastF adj n a with
  | some s => fun b => s.contains b
  | none => reachB es a

/-! ## Proofs -/

theorem contains_fold_insert (l : List Nat) (x : Nat) : ∀ s : Std.HashSet Nat,
    (l.foldl (·.insert ·) s).contains x = true ↔ x ∈ l ∨ s.contains x = true := by
  induction l with
  | nil => intro s; simp
  | cons y l ih =>
    intro s
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    simp only [List.mem_cons, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)

abbrev RAcc := List Nat × Std.HashSet Nat

def stepY (acc : RAcc) (y : Nat) : RAcc := if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)

/-- What one vertex's successors `ys` do to the frontier and the seen set. -/
structure Facts (ys : List Nat) (acc r : RAcc) : Prop where
  mono : ∀ z, acc.2.contains z = true → r.2.contains z = true
  all : ∀ y ∈ ys, r.2.contains y = true
  new : ∀ z, r.2.contains z = true → acc.2.contains z = true ∨ (z ∈ r.1 ∧ z ∈ ys)
  from_ : ∀ z ∈ r.1, z ∈ acc.1 ∨ z ∈ ys
  keep : ∀ z ∈ acc.1, z ∈ r.1
  inSeen : (∀ z ∈ acc.1, acc.2.contains z = true) → ∀ z ∈ r.1, r.2.contains z = true

theorem inner_facts : ∀ (ys : List Nat) (acc : RAcc), Facts ys acc (ys.foldl stepY acc)
  | [], acc => ⟨fun _ h => h, by simp, fun _ h => .inl h, fun _ h => .inl h, fun _ h => h, fun h => h⟩
  | y :: ys, acc => by
    rw [List.foldl_cons]
    unfold stepY
    by_cases hy : acc.2.contains y = true
    · rw [if_pos hy]
      have F := inner_facts ys acc
      unfold stepY at F
      refine ⟨F.mono, ?_, ?_, ?_, F.keep, F.inSeen⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact F.mono _ hy
        · exact F.all z hz
      · intro z hz
        rcases F.new z hz with h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr ⟨h, List.mem_cons_of_mem _ h'⟩
      · intro z hz
        rcases F.from_ z hz with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    · rw [if_neg hy]
      have F := inner_facts ys (y :: acc.1, acc.2.insert y)
      unfold stepY at F
      have hins : ∀ z, (acc.2.insert y).contains z = true ↔ z = y ∨ acc.2.contains z = true := by
        intro z
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
        exact ⟨fun h => h.imp_left Eq.symm, fun h => h.imp_left Eq.symm⟩
      refine ⟨fun z hz => F.mono z ((hins z).2 (.inr hz)), ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact F.mono _ ((hins _).2 (.inl rfl))
        · exact F.all z hz
      · intro z hz
        rcases F.new z hz with h | ⟨h, h'⟩
        · rcases (hins z).1 h with rfl | h
          · exact .inr ⟨F.keep _ (List.mem_cons_self ..), List.mem_cons_self ..⟩
          · exact .inl h
        · exact .inr ⟨h, List.mem_cons_of_mem _ h'⟩
      · intro z hz
        rcases F.from_ z hz with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · intro z hz; exact F.keep z (List.mem_cons_of_mem _ hz)
      · intro hacc
        apply F.inSeen
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact (hins _).2 (.inl rfl)
        · exact (hins _).2 (.inr (hacc z hz))

/-- What a round over frontier `xs` does. -/
structure OFacts (adj : Std.HashMap Nat (List Nat)) (xs : List Nat) (acc r : RAcc) : Prop where
  mono : ∀ z, acc.2.contains z = true → r.2.contains z = true
  all : ∀ x ∈ xs, ∀ y ∈ adj.getD x [], r.2.contains y = true
  new : ∀ z, r.2.contains z = true → acc.2.contains z = true ∨ (z ∈ r.1 ∧ ∃ x ∈ xs, z ∈ adj.getD x [])
  from_ : ∀ z ∈ r.1, z ∈ acc.1 ∨ ∃ x ∈ xs, z ∈ adj.getD x []
  keep : ∀ z ∈ acc.1, z ∈ r.1
  inSeen : (∀ z ∈ acc.1, acc.2.contains z = true) → ∀ z ∈ r.1, r.2.contains z = true

theorem outer_facts (adj : Std.HashMap Nat (List Nat)) : ∀ (xs : List Nat) (acc : RAcc),
    OFacts adj xs acc (xs.foldl (fun acc x => (adj.getD x []).foldl stepY acc) acc)
  | [], acc => ⟨fun _ h => h, by simp, fun _ h => .inl h, fun _ h => .inl h, fun _ h => h, fun h => h⟩
  | x :: xs, acc => by
    rw [List.foldl_cons]
    have I := inner_facts (adj.getD x []) acc
    have O := outer_facts adj xs ((adj.getD x []).foldl stepY acc)
    refine ⟨fun z hz => O.mono z (I.mono z hz), ?_, ?_, ?_, fun z hz => O.keep z (I.keep z hz),
      fun h => O.inSeen (I.inSeen h)⟩
    · intro x' hx' y hy
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact O.mono _ (I.all y hy)
      · exact O.all x' hx' y hy
    · intro z hz
      rcases O.new z hz with h | ⟨h, x', hx', hy⟩
      · rcases I.new z h with h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr ⟨O.keep z h, x, List.mem_cons_self .., h'⟩
      · exact .inr ⟨h, x', List.mem_cons_of_mem _ hx', hy⟩
    · intro z hz
      rcases O.from_ z hz with h | ⟨x', hx', hy⟩
      · rcases I.from_ z h with h | h
        · exact .inl h
        · exact .inr ⟨x, List.mem_cons_self .., h⟩
      · exact .inr ⟨x', List.mem_cons_of_mem _ hx', hy⟩

theorem expand_eq (adj : Std.HashMap Nat (List Nat)) (fr : List Nat) (seen : Std.HashSet Nat) :
    expand adj fr seen = fr.foldl (fun acc x => (adj.getD x []).foldl stepY acc) ([], seen) := rfl

section
variable (es : List (Nat × Nat))

/-- The search's invariant, for a frontier `fr` and set `seen`. -/
structure SInv (a : Nat) (fr : List Nat) (seen : Std.HashSet Nat) : Prop where
  sound : ∀ x, seen.contains x = true → Path' es a x
  front : ∀ x ∈ fr, seen.contains x = true
  closed : ∀ x, seen.contains x = true → x ∉ fr → ∀ y, (x, y) ∈ es → seen.contains y = true

theorem pastGo_spec (a : Nat) : ∀ (n : Nat) (fr : List Nat) (seen s : Std.HashSet Nat),
    SInv es a fr seen → pastGo (adjOf es) n fr seen = some s →
    (∀ x, s.contains x = true → Path' es a x) ∧
    (∀ x, s.contains x = true → ∀ y, (x, y) ∈ es → s.contains y = true) ∧
    (∀ x, seen.contains x = true → s.contains x = true)
  | _, [], seen, s, I, h => by
    simp only [pastGo, Option.some.injEq] at h
    subst h
    exact ⟨I.sound, fun x hx y hy => I.closed x hx (by simp) y hy, fun _ h => h⟩
  | 0, _ :: _, _, _, _, h => by simp [pastGo] at h
  | n + 1, x0 :: fr, seen, s, I, h => by
    simp only [pastGo] at h
    have O := outer_facts (adjOf es) (x0 :: fr) ([], seen)
    rw [← expand_eq] at O
    generalize hr : expand (adjOf es) (x0 :: fr) seen = r at O h
    have I' : SInv es a r.1 r.2 := by
      refine ⟨?_, O.inSeen (by simp), ?_⟩
      · intro z hz
        rcases O.new z hz with h | ⟨-, x, hx, hy⟩
        · exact I.sound z h
        · exact .trans (I.sound x (I.front x hx)) (.edge ((mem_adjOf x z es).1 hy))
      · intro x hx hxn y hy
        rcases O.new x hx with h | ⟨h, -⟩
        · by_cases hf : x ∈ x0 :: fr
          · exact O.all x hf y ((mem_adjOf x y es).2 hy)
          · exact O.mono y (I.closed x h hf y hy)
        · exact absurd h hxn
    obtain ⟨h1, h2, h3⟩ := pastGo_spec a n r.1 r.2 s I' h
    exact ⟨h1, h2, fun x hx => h3 x (O.mono x hx)⟩

theorem pastF_spec (a : Nat) (n : Nat) (s : Std.HashSet Nat) (h : pastF (adjOf es) n a = some s) :
    ∀ b, s.contains b = true ↔ Path' es a b := by
  unfold pastF at h
  have I : SInv es a ((adjOf es).getD a []) (((adjOf es).getD a []).foldl (·.insert ·) {}) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases (contains_fold_insert _ x {}).1 hx with h | h
      · exact .edge ((mem_adjOf a x es).1 h)
      · simp at h
    · intro x hx; exact (contains_fold_insert _ x {}).2 (.inl hx)
    · intro x hx hxn
      rcases (contains_fold_insert _ x {}).1 hx with h | h
      · exact absurd h hxn
      · simp at h
  obtain ⟨hs, hc, hm⟩ := pastGo_spec es a n _ _ s I h
  intro b
  refine ⟨hs b, fun hp => ?_⟩
  have key : ∀ u b, Path' es u b → (u = a ∨ s.contains u = true) → s.contains b = true := by
    intro u b hp
    induction hp with
    | @edge u b he =>
      rintro (rfl | hu)
      · exact hm b ((contains_fold_insert _ b {}).2 (.inl ((mem_adjOf u b es).2 he)))
      · exact hc u hu b he
    | trans _ _ ih1 ih2 => intro hu; exact ih2 (.inr (ih1 hu))
  exact key a b hp (.inl rfl)

/-- **The search is `reachB`**, for every edge list and any fuel. -/
theorem reachA_eq (n : Nat) (a : Nat) : reachA (adjOf es) n es a = reachB es a := by
  unfold reachA
  cases h : pastF (adjOf es) n a with
  | none => rfl
  | some s =>
    funext b
    apply Bool.eq_iff_iff.2
    rw [pastF_spec es a n s h b, reachB_iff]

end

end Mochi.Impl.Agent
