import Mochi.Disk.ObjB
import Mochi.Disk.Reads

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec

def objAtB (ob : ByteArray) (j n : Nat) : Option CObj :=
  decodeB cobjB (ob.extract j (j+n))

theorem objAtB_eq (ob : ByteArray) (j n : Nat) : objAtB ob j n = objAt ob j n :=
  decodeB_eq cobjB _

/-- The same index, with each compact object decoded directly from its slice. -/
def ixWithB (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) (rs : List (Record Cli.Hash)) :
    List (ChangeId × Nat × Nat) :=
  rs.filterMap fun r => match r with
    | .submit h => (L.find? (·.1 == h)).bind fun x =>
        (objAtB ob x.2.1 x.2.2).map fun o => (o.id,x.2.1,x.2.2)
    | .land _ => none

theorem ixWithB_eq (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) (rs : List (Record Cli.Hash)) :
    ixWithB ob L rs = ixWith ob L rs := by
  unfold ixWithB ixWith
  congr 1
  funext r
  cases r with
  | land _ => rfl
  | submit h =>
    dsimp only
    congr 1
    funext x
    rw [objAtB_eq]

/-- Avoid the old byte-list decoder while creating the auxiliary index. -/
def ixLB (ob lb : ByteArray) : List (ChangeId × Nat × Nat) :=
  ixWithB ob (objLocs ob) ((readRecords Codec.bytes lb.toList).1.getD [])

theorem ixLB_eq (ob lb : ByteArray) : ixLB ob lb = ixL ob lb := by
  simp only [ixLB,ixWithB_eq,ixL,ixOf]

#print axioms ixLB_eq
end Mochi.Disk
