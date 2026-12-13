import Mochi.Impl.Fast.Compact
namespace Mochi.Impl.Fast.FL
open Mochi Mochi.Impl Mochi.Impl.LinesS

def ordRead (op : Nat → Option COp) (st : OrdSt) (i : Nat) : Option OrdSt :=
  match op i with
  | none => none
  | some o =>
    match o.raw with
    | .ins u v =>
      if st.present.contains o.id then none else
      if !(okUp st.present u && okDown st.present v) then none else
      let n := st.next.getD (aKey u) (aKey .stop)
      some ⟨(st.next.insert (aKey u) (o.id+2)).insert (o.id+2) n,st.present.insert o.id,st.size+1⟩
    | .del x => if st.present.contains x then some st else none

theorem ordRead_eq (op : Nat → Option COp) (E : Env) (st : OrdSt) (i : Nat)
    (h : op i = E.ops[i]?) : ordRead op st i = ordStep E st i := by
  rw [ordRead,h]
  rfl

theorem ordRead_fold (op : Nat → Option COp) (E : Env) : ∀ (ids : List Nat) (st : OrdSt),
    (∀ i ∈ ids, op i = E.ops[i]?) →
    ids.foldlM (ordRead op) st = ids.foldlM (ordStep E) st
  | [],_,_ => rfl
  | i::ids,st,h => by
    rw [List.foldlM_cons,List.foldlM_cons,ordRead_eq op E st i (h i List.mem_cons_self)]
    cases ordStep E st i with
    | none => rfl
    | some next => exact ordRead_fold op E ids next (fun i hi => h i (List.mem_cons_of_mem _ hi))

def orderRead (op : Nat → Option COp) (s : FL) : Option (Array Nat) :=
  match s.ops.foldlM (ordRead op) {} with
  | none => none
  | some st => some (walk st.next (st.size+1) (st.next.getD (aKey .start) (aKey .stop)) #[])

def flatRead (op : Nat → Option COp) (s : FL) : Option (List Nat) :=
  if zombie s then none else
  match orderRead op s with
  | none => none
  | some ord =>
    let rank := rankList ord.toList 1 {}
    let live := liveOf s ord
    if rankedOK s rank ord.size && (s.verts.toList.all fun x => rank.contains x) && chainF s ord live
    then some (live.map (·.1)).toList else none

theorem flatRead_eq (op : Nat → Option COp) (E : Env) (s : FL)
    (h : ∀ i ∈ s.ops, op i = E.ops[i]?) : flatRead op s = flatten E s := by
  have he : orderRead op s = order E s := by
    unfold orderRead order
    rw [ordRead_fold op E s.ops {} h]
    rfl
  simp only [flatRead,flatten,he] <;> rfl

#print axioms flatRead_eq
end Mochi.Impl.Fast.FL
