/-!
# C16-R-disk S5: a map in parallel parts

`parMap n f l` cuts `l` into `n` parts, maps each in its own task, and joins the results in
order. A task's value is its function's (`Task.spawn f` is `⟨f ()⟩`), so it is `l.map f`
(`parMap_eq`): the parts only run side by side.
-/

namespace Mochi.Forge

/-- `l` in parts of `k`, in order. -/
def partsOf {α : Type} (k : Nat) : List α → Nat → List (List α)
  | [], _ => []
  | _, 0 => []
  | l, f + 1 => l.take k :: partsOf k (l.drop k) f

theorem partsOf_flatten {α : Type} (k : Nat) (hk : 0 < k) : ∀ (l : List α) (f : Nat), l.length < f →
    (partsOf k l f).flatten = l
  | [], _, _ => by simp [partsOf]
  | x :: l, 0, h => by simp at h
  | x :: l, f + 1, h => by
    simp only [partsOf, List.flatten_cons]
    rw [partsOf_flatten k hk ((x :: l).drop k) f (by simp at h ⊢; omega), List.take_append_drop]

def parMap {α β : Type} (n : Nat) (f : α → β) (l : List α) : List β :=
  let k := (l.length + n - 1) / max n 1
  if k = 0 then l.map f else
    let ts := (partsOf k l (l.length + 1)).map fun p => Task.spawn (prio := .dedicated) fun _ => p.map f
    (ts.map Task.get).flatten

theorem parMap_eq {α β : Type} (n : Nat) (f : α → β) (l : List α) : parMap n f l = l.map f := by
  unfold parMap
  simp only []
  split
  · rfl
  · rename_i h
    simp only [List.map_map, Function.comp_def]
    have e : (fun x : List α => (Task.spawn (fun _ => List.map f x) Task.Priority.dedicated).get) =
        List.map f := rfl
    rw [e, ← List.map_flatten, partsOf_flatten _ (Nat.pos_of_ne_zero h) l _ (by omega)]

end Mochi.Forge
