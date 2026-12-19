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

/-- C31-R-status-nonhead-base (a): `keep` with room for more than one predecessor.
The fresh basis first, then the most recent others, under the SAME total-size bound
`keep` enforces -- so this changes WHICH bases are kept, never how many bytes, and a
daemon cannot hold more basis memory than it does today. `keep` is this at `k = 2`
(`keepN_two`), so the old policy is a case of the new one rather than something it
replaces: `keep`, `keep_eq`, `candidates_eq` and `bounded_eq` are untouched.

Why it is wanted: `FootRuntime.bases` keeping only the current basis and one
predecessor means a workspace parked at an old base is always the entry evicted, so
every status of it reproduces its basis -- measured at 1.27 s per ask on a 135 MB
fixture, and that production is what spent two thirty-minute budgets on ws=bfix2. -/
def keepN (size : WorkspaceB → Nat) (cap n k : Nat) (fresh : WorkspaceB)
    (old : List (Nat × WorkspaceB)) : List (Nat × WorkspaceB) :=
  let xs := (n, fresh) :: (old.filter (·.1 != n)).take (k - 1)
  if xs.foldl (fun z x => z + size x.2) 0 ≤ cap then xs else [(n, fresh)]

/-- **It is `keep`** at two, which is what the daemon kept before `--status-bases`. -/
theorem keepN_two (size : WorkspaceB → Nat) (cap n : Nat) (fresh : WorkspaceB)
    (old : List (Nat × WorkspaceB)) :
    keepN size cap n 2 fresh old = keep size cap n fresh old := by
  rw [keep_eq]; rfl

#print axioms keepN_two
#print axioms keep_eq
#print axioms shareBasis_eq
#print axioms shareCache_eq
#print axioms candidates_eq
#print axioms bounded_eq
end Mochi.Foot.BasisSharing
