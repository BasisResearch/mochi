import Mochi.Impl.Fast.CkptB

/-! An untagged migration from line-id lists to optional line-id lists cannot
distinguish an old clean empty row from a new absent row. The proof applies
to every change, inode and path, independently of the current cache API. -/
namespace Mochi.Diag.FlatSchema
open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Codec

def oldC : Codec (ChangeId × List (Nat × List String × List Nat)) :=
  Codec.prod Codec.nat (Codec.list (Codec.prod Codec.nat
    (Codec.prod pathC (Codec.list Codec.nat))))

def optionalC : Codec (ChangeId × List (Nat × List String × Option (List Nat))) :=
  Codec.prod Codec.nat (Codec.list (Codec.prod Codec.nat
    (Codec.prod pathC (Codec.option (Codec.list Codec.nat)))))

def oldB : BCodec oldC :=
  BCodec.prod BCodec.nat (BCodec.list (BCodec.prod BCodec.nat
    (BCodec.prod pathB (BCodec.list BCodec.nat))))

def optionalB : BCodec optionalC :=
  BCodec.prod BCodec.nat (BCodec.list (BCodec.prod BCodec.nat
    (BCodec.prod pathB (BCodec.option (BCodec.list BCodec.nat)))))

theorem emptyBytes_eq_absentBytes (c f : Nat) (p : List String) :
    (oldB.enc (c,[(f,p,[])]) ByteArray.empty).toList =
      (optionalB.enc (c,[(f,p,none)]) ByteArray.empty).toList := by
  rw [BCodec.enc_eq,BCodec.enc_eq]
  simp [oldC,optionalC,Codec.prod,Codec.list,Codec.option,Codec.nat,
    show Codec.encNat 0 = [0] from by simp [Codec.encNat]]

theorem decode_old_empty_as_absent (c f : Nat) (p : List String) :
    optionalB.decode (oldB.enc (c,[(f,p,[])]) ByteArray.empty) =
      some (c,[(f,p,none)]) := by
  rw [BCodec.decode_eq,emptyBytes_eq_absentBytes,BCodec.enc_eq]
  exact Codec.decode_encode _ _

#print axioms emptyBytes_eq_absentBytes
#print axioms decode_old_empty_as_absent
#eval optionalB.decode (oldB.enc (1,[(1,["f"],[])]) ByteArray.empty)
end Mochi.Diag.FlatSchema
