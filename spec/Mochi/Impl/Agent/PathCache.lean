import Std.Data.HashMap.Lemmas

/-! First-wins path maps and lazy content readers. Duplicate paths retain the
first entry even if it renders to none. The index is a shared thunk; its values
are reader functions so a streamed comparison can release each rendered file.
Consumers bind the resulting cache once outside their loops. -/
namespace Mochi.Impl.Agent.PathCache

def firstMap {α : Type} (xs : List (List String × α)) : Std.HashMap (List String) α :=
  xs.foldr (fun x m => m.insert x.1 x.2) {}

theorem firstMap_get {α : Type} (xs : List (List String × α)) (p : List String) :
    (firstMap xs)[p]? = xs.lookup p := by
  induction xs with
  | nil => simp [firstMap]
  | cons x xs ih =>
    obtain ⟨q, b⟩ := x
    simp only [firstMap, List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup_cons] at ih ⊢
    by_cases h : q = p
    · subst q; simp
    · have h1 : (q == p) = false := by simp [h]
      have h2 : (p == q) = false := by simp [Ne.symm h]
      simp [h1, h2, ih]

theorem lookup_paths {α : Type} (fs : List (Nat × List String)) (read : Nat → α) (p : List String) :
    ((fs.map fun (f, q) => (q, read f)).lookup p) =
      (fs.find? (·.2 == p)).map (fun x => read x.1) := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, q⟩ := x
    simp only [List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : q = p
    · subst q; simp
    · have h1 : (q == p) = false := by simp [h]
      have h2 : (p == q) = false := by simp [Ne.symm h]
      simp [h1, h2, ih]

def contents {α : Type} (fs : Thunk (List (Nat × List String)))
    (read : Nat → Option α) : Thunk (Std.HashMap (List String) (Unit → Option α)) :=
  Thunk.mk fun _ => firstMap (fs.get.map fun (f, p) => (p, fun _ => read f))

def lookup {α : Type} (m : Thunk (Std.HashMap (List String) (Unit → Option α)))
    (p : List String) : Option α := (m.get[p]?).bind (fun read => read ())

theorem contents_eq {α : Type} (fs : Thunk (List (Nat × List String)))
    (read : Nat → Option α) (p : List String) :
    lookup (contents fs read) p = (fs.get.find? (·.2 == p)).bind (fun x => read x.1) := by
  simp only [lookup, contents, Thunk.get, firstMap_get]
  rw [lookup_paths (fs.fn ()) (fun f => fun _ => read f) p]
  cases (fs.fn ()).find? (fun x => x.2 == p) <;> simp only [Option.map_none,
    Option.map_some, Option.bind_none, Option.bind_some]

end Mochi.Impl.Agent.PathCache
