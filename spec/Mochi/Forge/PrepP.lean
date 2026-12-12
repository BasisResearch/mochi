import Mochi.Forge.DiffDiskM
import Mochi.Forge.ParMap

/-!
# C16-R-disk S5: `prep` with its per-object work in parallel parts

`prep` hashes every object (to find each log record's object) and decodes every object for
its id and its deps. Each is a map over the objects, so `prepP n` runs them as `parMap n`
(`parMap_eq`): it is `prep` (`prepP_eq`).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Disk

def objLocsP (n : Nat) (ob : ByteArray) : List (Cli.Hash × Nat × Nat) :=
  parMap n (fun q => (objHashB (ob.extract q.1 (q.1 + q.2)), q.1, q.2)) (readLocsB ob 0)

theorem objLocsP_eq (n : Nat) (ob : ByteArray) : objLocsP n ob = objLocs ob := by
  unfold objLocsP objLocs; rw [parMap_eq]

def ixWithP (n : Nat) (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) (rs : List (Record Cli.Hash)) :
    List (ChangeId × Nat × Nat) :=
  (parMap n (fun r => match r with
    | .submit h => (L.find? (·.1 == h)).bind fun x =>
        (objAtB ob x.2.1 x.2.2).map fun o => (o.id, x.2.1, x.2.2)
    | .land _ => none) rs).filterMap id

theorem ixWithP_eq (n : Nat) (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) (rs : List (Record Cli.Hash)) :
    ixWithP n ob L rs = ixWithB ob L rs := by
  unfold ixWithP ixWithB; rw [parMap_eq, List.filterMap_map]; rfl

def depsListP (n : Nat) (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) : List (ChangeId × List ChangeId) :=
  (parMap n (fun e => (objAtB ob e.2.1 e.2.2).map fun o => (e.1, o.deps)) ix).filterMap id

theorem depsListP_eq (n : Nat) (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) :
    depsListP n ob ix = depsListB ob ix := by
  unfold depsListP depsListB; rw [parMap_eq, List.filterMap_map]; rfl

/-- `prepB` with the hashing and the decoding for ids and deps in `n` parts. -/
def prepP (n : Nat) (ob lb : ByteArray) : Prep :=
  let ix := ixWithP n ob (objLocsP n ob) ((readRecords Codec.bytes lb.toList).1.getD [])
  ⟨ix, writersB ob ix, depsListP n ob ix, (orderD ix).foldl (ownStep (changeAtB ob ix)) ⟨true, none, #[]⟩, mainD lb⟩

theorem prepP_eq (n : Nat) (ob lb : ByteArray) : prepP n ob lb = prep ob lb := by
  rw [← prepB_eq]
  unfold prepP prepB ixLB
  rw [objLocsP_eq, ixWithP_eq]
  simp only [depsListP_eq]

end Mochi.Forge.Site
