import Mochi.Remote.StatusRefs

/-!
Share unchanged byte arrays across the existing two canonical status bases.
Every helper is unconditionally equal to the previous value or cache update;
no ordering, uniqueness, cache-validity or hashing premise is added. These
are proof lemmas, not compiler simplification rules: runtime reconstruction
must retain the dictionary's byte sharing.
-/
namespace Mochi.Foot.BasisSharing
open Mochi.Impl.Fast Mochi.Remote

/-- Reuse the new dictionary's bytes for unchanged files of an older basis. -/
def shareBasis (fresh old : WorkspaceB) : WorkspaceB :=
  (StatusRefs.unpack fresh (StatusRefs.pack fresh old)).getD old

theorem shareBasis_eq (fresh old : WorkspaceB) : shareBasis fresh old = old := by
  simp [shareBasis, StatusRefs.unpack_pack]

def shareCache (fresh : WorkspaceB) (old : List (Nat × WorkspaceB)) : List (Nat × WorkspaceB) :=
  old.map fun (n, w) => (n, shareBasis fresh w)

theorem shareCache_eq (fresh : WorkspaceB) (old : List (Nat × WorkspaceB)) :
    shareCache fresh old = old := by
  simp [shareCache, shareBasis_eq]

def candidates (old : List (Nat × WorkspaceB)) (n : Nat) (fresh : WorkspaceB) :
    List (Nat × WorkspaceB) :=
  (n, fresh) :: shareCache fresh ((old.filter (·.1 != n)).take 1)

theorem candidates_eq (old : List (Nat × WorkspaceB)) (n : Nat) (fresh : WorkspaceB) :
    candidates old n fresh = (n, fresh) :: (old.filter (·.1 != n)).take 1 := by
  simp [candidates, shareCache_eq]

def keep (size : WorkspaceB → Nat) (cap n : Nat) (fresh : WorkspaceB)
    (old : List (Nat × WorkspaceB)) : List (Nat × WorkspaceB) :=
  let xs := candidates old n fresh
  if xs.foldl (fun z x => z + size x.2) 0 ≤ cap then xs else [(n, fresh)]

theorem bounded_eq (size : WorkspaceB → Nat) (cap : Nat)
    (old : List (Nat × WorkspaceB)) (n : Nat) (fresh : WorkspaceB) :
    (let xs := candidates old n fresh
     if xs.foldl (fun z x => z + size x.2) 0 ≤ cap then xs else [(n, fresh)]) =
    (let xs := (n, fresh) :: (old.filter (·.1 != n)).take 1
     if xs.foldl (fun z x => z + size x.2) 0 ≤ cap then xs else [(n, fresh)]) := by
  rw [candidates_eq]

theorem keep_eq (size : WorkspaceB → Nat) (cap n : Nat) (fresh : WorkspaceB)
    (old : List (Nat × WorkspaceB)) :
    keep size cap n fresh old =
      (let xs := (n, fresh) :: (old.filter (·.1 != n)).take 1
       if xs.foldl (fun z x => z + size x.2) 0 ≤ cap then xs else [(n, fresh)]) := by
  exact bounded_eq size cap old n fresh

#print axioms keep_eq
#print axioms shareBasis_eq
#print axioms shareCache_eq
#print axioms candidates_eq
#print axioms bounded_eq
end Mochi.Foot.BasisSharing
