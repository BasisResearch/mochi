import Mochi.Foot.ConflictsMeta

/-! One first-occurrence inode-to-path table for compact conflict read sets.
Missing paths and duplicate entries retain the original lookup behavior. -/
namespace Mochi.Foot.ConflictReadPaths
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def first (xs : List (Nat × List String)) : Std.HashMap Nat (List String) :=
  xs.foldr (fun x m => m.insert x.1 x.2) {}

theorem first_get (xs : List (Nat × List String)) (f : Nat) : (first xs)[f]? = xs.lookup f := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    obtain ⟨g,p⟩ := x
    simp only [first,List.foldr_cons,Std.HashMap.getElem?_insert,List.lookup_cons] at ih ⊢
    by_cases h : g = f
    · subst g; simp
    · have h1 : (g == f) = false := by simp [h]
      have h2 : (f == g) = false := by simp [Ne.symm h]
      simp [h1,h2,ih]

@[noinline] def make (fo : Option (List (Nat × List String))) : Thunk (Std.HashMap Nat (List String)) :=
  Thunk.mk fun _ => first (fo.getD [])

def lookup (memo : Thunk (Std.HashMap Nat (List String))) : Path → Option (List String)
  | ["f",n] => n.toNat?.bind fun f => memo.get[f]?
  | _ => none

theorem lookup_eq (src : Repo.Src) (fo : Option (List (Nat × List String))) (q : Path) :
    lookup (make fo) q = if liveKeyQ fo q then keyPathQ src fo q else none := by
  cases q with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => simp [lookup,liveKeyQ]
    | cons b rest =>
      cases rest with
      | cons c tail => simp [lookup,liveKeyQ,keyPathQ]
      | nil =>
        by_cases ha : a = "f"
        · subst a
          cases hn : b.toNat? with
          | none => simp [lookup,liveKeyQ,keyPathQ,hn]
          | some f =>
            have hp : (make fo).get[f]? = pathOfQ fo f := by
              cases fo <;> simp [make,Thunk.get,first_get,pathOfQ]
            simp only [lookup,hn,Option.bind_some,liveKeyQ,keyPathQ,hp]
            cases pathOfQ fo f <;> rfl
        · simp [lookup,liveKeyQ,keyPathQ,ha]

def reads (R : Rd) (src : Repo.Src) (fo : Option (List (Nat × List String))) : List (ChangeId × RS) :=
  let memo := make fo
  R.storeOrder.toList.filterMap fun i => (R.obj i).map fun o =>
    (o.id,⟨Std.HashSet.ofList o.reads,Std.HashSet.ofList (o.reads.filterMap (lookup memo))⟩)

theorem reads_eq (R : Rd) (src : Repo.Src) (fo : Option (List (Nat × List String))) :
    reads R src fo = ConflictsMeta.reads R src fo := by
  have he : lookup (make fo) = fun q => if liveKeyQ fo q then keyPathQ src fo q else none :=
    funext (lookup_eq src fo)
  simp only [reads,ConflictsMeta.reads,he]

#print axioms first_get
#print axioms lookup_eq
#print axioms reads_eq
end Mochi.Foot.ConflictReadPaths
