import Mochi.Impl.Fast.LinesOrderPersistent

/-! The serial-order fold can be extended over appended operations. The cache
also records that its operation lookups are defined, so adding fresh operations
to the environment preserves it. A caller must invalidate it on overwrites. -/
namespace Mochi.Impl.Fast.FL

def revHeads : List Nat → List Nat → Bool
  | [], [] => true
  | x :: _, y :: _ => x == y
  | _, _ => false

theorem revHeads_refl (a : List Nat) : revHeads a a = true := by
  cases a <;> simp [revHeads]

def sameRev (a b : List Nat) : Bool :=
  withPtrEq a b (fun _ => revHeads a b && decide (a = b)) (fun h => by
    cases h
    simp only [revHeads_refl, decide_eq_true_eq, Bool.true_and])

theorem sameRev_true (a b : List Nat) : sameRev a b = true ↔ a = b := by
  change (revHeads a b && decide (a = b)) = true ↔ a = b
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨by cases h; exact revHeads_refl a, h⟩⟩

/-- Recover only the new chronological suffix. Persistent list tails normally
make the successful comparison constant time. -/
def appendedGo (old : List Nat) : List Nat → List Nat → Option (List Nat)
  | rest, acc =>
    if sameRev old rest then some acc else
      match rest with
      | [] => none
      | i :: rest => appendedGo old rest (i :: acc)

theorem appendedGo_spec (old : List Nat) : ∀ rest acc delta,
    appendedGo old rest acc = some delta →
    rest.reverse ++ acc = old.reverse ++ delta := by
  intro rest
  induction rest with
  | nil =>
    intro acc delta h
    simp only [appendedGo] at h
    split at h
    · next he =>
      have he := (sameRev_true _ _).1 he
      cases h
      rw [he]
    · cases h
  | cons i rest ih =>
    intro acc delta h
    simp only [appendedGo] at h
    split at h
    · next he =>
      have he := (sameRev_true _ _).1 he
      cases h
      rw [he]
    · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
        ih (i :: acc) delta h

def appended (old rest : List Nat) : Option (List Nat) := appendedGo old rest []

theorem appended_spec {old rest delta : List Nat}
    (h : appended old rest = some delta) : rest.reverse = old.reverse ++ delta := by
  simpa only [List.append_nil] using appendedGo_spec old rest [] delta h

structure OrdMemo where
  rev : List Nat
  state : Option POrdSt

def OrdMemo.OK (E : Env) (m : OrdMemo) : Prop :=
  m.state = m.rev.reverse.foldlM (pOrdStep E) {} ∧
    ∀ i ∈ m.rev, ∃ o, E.ops[i]? = some o

def MemoOK (E : Env) (memo : Option OrdMemo) : Prop :=
  ∀ m, memo = some m → m.OK E

def ordCached (E : Env) (rev : List Nat) (old : Option OrdMemo) :
    Option POrdSt × Option OrdMemo :=
  match old with
  | some m => match appended m.rev rev with
    | some delta =>
      let state := m.state.bind fun s => delta.foldlM (pOrdStep E) s
      (state, if delta.all (fun i => E.ops[i]?.isSome) then some ⟨rev, state⟩ else none)
    | none =>
      let state := rev.reverse.foldlM (pOrdStep E) {}
      (state, if rev.all (fun i => E.ops[i]?.isSome) then some ⟨rev, state⟩ else none)
  | none =>
    let state := rev.reverse.foldlM (pOrdStep E) {}
    (state, if rev.all (fun i => E.ops[i]?.isSome) then some ⟨rev, state⟩ else none)

theorem ordCached_eq (E : Env) (rev : List Nat) (old : Option OrdMemo)
    (h : MemoOK E old) :
    (ordCached E rev old).1 = rev.reverse.foldlM (pOrdStep E) {} := by
  cases old with
  | none => rfl
  | some m =>
    simp only [ordCached]
    cases hd : appended m.rev rev with
    | none => rfl
    | some delta =>
      simp only
      rw [(h m rfl).1, appended_spec hd, List.foldlM_append]
      cases m.rev.reverse.foldlM (pOrdStep E) {} <;> rfl

theorem ordCached_ok (E : Env) (rev : List Nat) (old : Option OrdMemo)
    (h : MemoOK E old) : MemoOK E (ordCached E rev old).2 := by
  have hv := ordCached_eq E rev old h
  cases old with
  | none =>
    simp only [ordCached, MemoOK]
    split
    · next hp =>
      intro m hm
      cases hm
      refine ⟨rfl, ?_⟩
      intro i hi
      have := List.all_eq_true.1 hp i hi
      exact Option.isSome_iff_exists.1 this
    · intro m hm; cases hm
  | some m =>
    have hm := h m rfl
    simp only [ordCached, MemoOK]
    cases hd : appended m.rev rev with
    | none =>
      simp only
      split
      · next hp =>
        intro n hn
        cases hn
        refine ⟨rfl, ?_⟩
        intro i hi
        exact Option.isSome_iff_exists.1 (List.all_eq_true.1 hp i hi)
      · intro n hn; cases hn
    | some delta =>
      simp only
      split
      · next hp =>
        intro n hn
        cases hn
        refine ⟨?_, ?_⟩
        · simpa only [ordCached, hd] using hv
        · intro i hi
          have he : rev = delta.reverse ++ m.rev := by
            have he := congrArg List.reverse (appended_spec hd)
            simpa only [List.reverse_reverse, List.reverse_append] using he
          rw [he] at hi
          rcases List.mem_append.1 hi with hi | hi
          · exact Option.isSome_iff_exists.1
              (List.all_eq_true.1 hp i (List.mem_reverse.1 hi))
          · exact hm.2 i hi
      · intro n hn; cases hn

def orderFromState (state : Option POrdSt) : Option (Array Nat) :=
  state.map fun s => pWalk s.next (s.size + 1)
    (s.next.getD (aKey .start) (aKey .stop)) #[]

theorem orderFromState_eq (E : Env) (s : FL) (old : Option OrdMemo)
    (h : MemoOK E old) :
    orderFromState (ordCached E s.opsRev old).1 = order E s := by
  rw [ordCached_eq E s.opsRev old h]
  change pOrder E s.opsRev = order E s
  exact pOrder_eq E s

theorem pOrdStep_congr {E E' : Env} (s : POrdSt) (i : Nat)
    (h : E.ops[i]? = E'.ops[i]?) : pOrdStep E s i = pOrdStep E' s i := by
  simp only [pOrdStep, h]

theorem pOrdFold_congr {E E' : Env} : ∀ (ids : List Nat) (s : POrdSt),
    (∀ i ∈ ids, E.ops[i]? = E'.ops[i]?) →
    ids.foldlM (pOrdStep E) s = ids.foldlM (pOrdStep E') s := by
  intro ids
  induction ids with
  | nil => intro s _; rfl
  | cons i ids ih =>
    intro s h
    simp only [List.foldlM_cons, pOrdStep_congr s i (h i (by simp))]
    cases hs : pOrdStep E' s i with
    | none => rfl
    | some next =>
      simp only [bind, Option.bind]
      exact ih next (fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Fresh registrations preserve every lookup used by a cached fold. -/
theorem OrdMemo.OK.extend {E E' : Env} {m : OrdMemo} (h : m.OK E)
    (he : ∀ (i : Nat) (o : COp), E.ops[i]? = some o → E'.ops[i]? = some o) : m.OK E' := by
  refine ⟨h.1.trans (pOrdFold_congr _ _ ?_), ?_⟩
  · intro i hi
    obtain ⟨o, ho⟩ := h.2 i (List.mem_reverse.1 hi)
    exact ho.trans (he i o ho).symm
  · intro i hi
    obtain ⟨o, ho⟩ := h.2 i hi
    exact ⟨o, he i o ho⟩

def flattenFromOrder (s : FL) (ord : Option (Array Nat)) : Option Mochi.Lines.Doc :=
  if zombie s then none else
  match ord with
  | none => none
  | some ord =>
    let rank := rankList ord.toList 1 {}
    let live := liveOf s ord
    if rankedOK s rank ord.size && (s.verts.toList.all fun x => rank.contains x) && chainF s ord live
    then some (live.map (·.1)).toList else none

theorem flattenFromOrder_eq (E : Env) (s : FL) :
    flattenFromOrder s (order E s) = flatten E s := rfl

def flattenCached (E : Env) (s : FL) (old : Option OrdMemo) :
    Option Mochi.Lines.Doc × Option OrdMemo :=
  let result := ordCached E s.opsRev old
  (flattenFromOrder s (orderFromState result.1), result.2)

theorem flattenCached_eq (E : Env) (s : FL) (old : Option OrdMemo) (h : MemoOK E old) :
    (flattenCached E s old).1 = flatten E s := by
  rw [flattenCached, orderFromState_eq E s old h]
  rfl

theorem flattenCached_ok (E : Env) (s : FL) (old : Option OrdMemo) (h : MemoOK E old) :
    MemoOK E (flattenCached E s old).2 := ordCached_ok E s.opsRev old h

/-- Flags need only the existence of a flattening, not a freshly allocated
document containing every live line. -/
def cleanFromOrder (s : FL) (ord : Option (Array Nat)) : Bool :=
  if zombie s then false else
  match ord with
  | none => false
  | some ord =>
    let rank := rankList ord.toList 1 {}
    let live := liveOf s ord
    rankedOK s rank ord.size && (s.verts.toList.all fun x => rank.contains x) && chainF s ord live

theorem cleanFromOrder_eq (s : FL) (ord : Option (Array Nat)) :
    cleanFromOrder s ord = (flattenFromOrder s ord).isSome := by
  unfold cleanFromOrder flattenFromOrder
  split
  · rfl
  · cases ord with
    | none => rfl
    | some ord =>
      dsimp only
      split <;> rename_i h <;> simp only [h] <;> rfl

def cleanCached (E : Env) (s : FL) (old : Option OrdMemo) : Bool × Option OrdMemo :=
  let result := ordCached E s.opsRev old
  (cleanFromOrder s (orderFromState result.1), result.2)

theorem cleanCached_eq (E : Env) (s : FL) (old : Option OrdMemo) (h : MemoOK E old) :
    (cleanCached E s old).1 = (flatten E s).isSome := by
  rw [cleanCached, cleanFromOrder_eq, orderFromState_eq E s old h, flattenFromOrder_eq]

theorem cleanCached_ok (E : Env) (s : FL) (old : Option OrdMemo) (h : MemoOK E old) :
    MemoOK E (cleanCached E s old).2 := ordCached_ok E s.opsRev old h

#print axioms ordCached_eq
#print axioms ordCached_ok
#print axioms orderFromState_eq
#print axioms OrdMemo.OK.extend
#print axioms flattenCached_eq
#print axioms flattenCached_ok
#print axioms cleanCached_eq
#print axioms cleanCached_ok
end Mochi.Impl.Fast.FL
