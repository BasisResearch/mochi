import Mochi.Impl.Fast.Lines

/-! The carried serial-order state uses persistent trees. The batch reader's
hash tables are efficient when unique, but saved states must support shared
updates. Readout remains exactly the original linked-list order. -/
namespace Mochi.Impl.Fast.FL
open Mochi.Lines

structure POrdSt where
  next : NMap Nat := ({} : NMap Nat).insert (aKey .start) (aKey .stop)
  present : NSet := {}
  size : Nat := 0

def pOkUp (p : NSet) : Anchor → Bool
  | .atom y => p.contains y
  | .start => true
  | .stop => false

def pOkDown (p : NSet) : Anchor → Bool
  | .atom y => p.contains y
  | .stop => true
  | .start => false

def pOrdStep (E : Env) (st : POrdSt) (i : Nat) : Option POrdSt :=
  match E.ops[i]? with
  | none => none
  | some o => match o.raw with
    | .ins u v =>
      if st.present.contains o.id then none else
      if !(pOkUp st.present u && pOkDown st.present v) then none else
      let n := st.next.getD (aKey u) (aKey .stop)
      some ⟨(st.next.insert (aKey u) (o.id + 2)).insert (o.id + 2) n,
        st.present.insert o.id, st.size + 1⟩
    | .del x => if st.present.contains x then some st else none

structure POrdSt.Rel (p : POrdSt) (s : OrdSt) : Prop where
  next : ∀ i, p.next.getD i (aKey .stop) = s.next.getD i (aKey .stop)
  present : ∀ i, p.present.contains i = s.present.contains i
  size : p.size = s.size

theorem pNext_insert (m : NMap Nat) (k v i d : Nat) :
    (m.insert k v).getD i d = if k = i then v else m.getD i d := by
  rw [Std.TreeMap.getD_insert]
  simp only [Std.compare_eq_iff_eq]

theorem pPresent_insert (m : NSet) (k i : Nat) :
    (m.insert k).contains i = (k == i || m.contains i) := by
  rw [Std.TreeSet.contains_insert]
  have hb : (compare k i == Ordering.eq) = (k == i) := by
    apply Bool.eq_iff_iff.2
    simp only [beq_iff_eq, Std.compare_eq_iff_eq]
  exact congrArg (fun b => b || m.contains i) hb

theorem hNext_insert (m : Std.HashMap Nat Nat) (k v i d : Nat) :
    (m.insert k v).getD i d = if k = i then v else m.getD i d := by
  rw [Std.HashMap.getD_insert]
  by_cases h : k = i <;> simp [h, Ne.symm]

theorem hPresent_insert (m : Std.HashSet Nat) (k i : Nat) :
    (m.insert k).contains i = (k == i || m.contains i) := by
  rw [Std.HashSet.contains_insert]

theorem pOrd_empty : POrdSt.Rel {} {} := by
  refine ⟨?_, ?_, rfl⟩
  · intro i
    change (({} : NMap Nat).insert 0 1).getD i 1 =
      (({} : Std.HashMap Nat Nat).insert 0 1).getD i 1
    rw [pNext_insert, hNext_insert]
    split <;> simp
  · intro i
    change ({} : NSet).contains i = ({} : Std.HashSet Nat).contains i
    simp

theorem pOkUp_eq {p : POrdSt} {s : OrdSt} (h : p.Rel s) (a : Anchor) :
    pOkUp p.present a = okUp s.present a := by
  cases a <;> simp only [pOkUp, okUp, h.present]

theorem pOkDown_eq {p : POrdSt} {s : OrdSt} (h : p.Rel s) (a : Anchor) :
    pOkDown p.present a = okDown s.present a := by
  cases a <;> simp only [pOkDown, okDown, h.present]

theorem pOrdStep_sim (E : Env) {p : POrdSt} {s : OrdSt} (h : p.Rel s) (i : Nat) :
    (pOrdStep E p i = none ∧ ordStep E s i = none) ∨
      ∃ p' s', pOrdStep E p i = some p' ∧ ordStep E s i = some s' ∧ p'.Rel s' := by
  unfold pOrdStep ordStep
  cases ho : E.ops[i]? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some o =>
    cases hr : o.raw with
    | del x =>
      simp only [hr, h.present]
      split
      · exact .inr ⟨p, s, rfl, rfl, h⟩
      · exact .inl ⟨rfl, rfl⟩
    | ins u v =>
      simp only [hr, h.present, pOkUp_eq h, pOkDown_eq h]
      split
      · exact .inl ⟨rfl, rfl⟩
      · split
        · exact .inl ⟨rfl, rfl⟩
        · refine .inr ⟨_, _, rfl, rfl, ?_, ?_, ?_⟩
          · intro k
            simp only [pNext_insert, hNext_insert, h.next]
          · intro k
            simp only [pPresent_insert, hPresent_insert, h.present]
          · rw [h.size]

theorem pOrdFold_sim (E : Env) : ∀ (ids : List Nat) {p : POrdSt} {s : OrdSt}, p.Rel s →
    (ids.foldlM (pOrdStep E) p = none ∧ ids.foldlM (ordStep E) s = none) ∨
      ∃ p' s', ids.foldlM (pOrdStep E) p = some p' ∧
        ids.foldlM (ordStep E) s = some s' ∧ p'.Rel s' := by
  intro ids
  induction ids with
  | nil => intro p s h; exact .inr ⟨p, s, rfl, rfl, h⟩
  | cons i ids ih =>
    intro p s h
    simp only [List.foldlM_cons]
    rcases pOrdStep_sim E h i with ⟨hp, hs⟩ | ⟨p', s', hp, hs, hr⟩
    · simp only [hp, hs, bind, Option.bind_none, and_self, true_or]
    · simpa only [hp, hs, bind, Option.bind_some] using ih hr

def pWalk (next : NMap Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, out => out
  | fuel + 1, cur, out =>
    if cur < 2 then out else
      pWalk next fuel (next.getD cur (aKey .stop)) (out.push (cur - 2))

theorem pWalk_eq (p : POrdSt) (s : OrdSt) (h : p.Rel s) :
    ∀ fuel cur out, pWalk p.next fuel cur out = walk s.next fuel cur out := by
  intro fuel
  induction fuel with
  | zero => intro cur out; rfl
  | succ fuel ih =>
    intro cur out
    simp only [pWalk, walk]
    split
    · rfl
    · rw [h.next]; exact ih _ _

def pOrder (E : Env) (rev : List Nat) : Option (Array Nat) :=
  (rev.reverse.foldlM (pOrdStep E) {}).map fun p =>
    pWalk p.next (p.size + 1) (p.next.getD (aKey .start) (aKey .stop)) #[]

theorem pOrder_eq (E : Env) (s : FL) : pOrder E s.opsRev = order E s := by
  unfold pOrder order ops
  rcases pOrdFold_sim E s.opsRev.reverse pOrd_empty with ⟨hp, hs⟩ | ⟨p, st, hp, hs, hr⟩
  · rw [hp, hs]; rfl
  · rw [hp, hs]
    simp only [Option.map_some]
    rw [pWalk_eq p st hr, hr.size, hr.next]

#print axioms pOrdStep_sim
#print axioms pOrdFold_sim
#print axioms pOrder_eq
end Mochi.Impl.Fast.FL
