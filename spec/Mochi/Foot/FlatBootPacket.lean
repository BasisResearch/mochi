import Mochi.Foot.FlatBootWarm

/-! The cache producer runs in the existing bounded fork. Only its complete
canonical rows cross the pipe; line graphs and replay work remain in the child. -/
namespace Mochi.Foot.FlatBootPacket
open Mochi.Impl Mochi.Foot.FlatBootReuse

def wire := BCodec.option flatSavedDataB

def encode (x : Option SavedRows) : ByteArray := wire.enc x ByteArray.empty

def decode (b : ByteArray) : Option (Option SavedRows) := wire.decode b

theorem decode_encode (x : Option SavedRows) : decode (encode x) = some x := by
  rw [decode,BCodec.decode_eq,encode,BCodec.enc_ok]
  simp only [ByteArray.toList_empty,List.nil_append]
  exact Codec.decode_encode _ _

theorem decode_advance (cache : KeyCache) (R : Rd) (old : Option SavedRows) :
    decode (encode (advance cache R old)) = some (advance cache R old) := decode_encode _

@[noinline] def produce (cache : KeyCache) (R : Rd) (old : Option SavedRows) (_ : Unit) : ByteArray :=
  encode (advance cache R old)

theorem produce_eq (cache : KeyCache) (R : Rd) (old : Option SavedRows) :
    decode (produce cache R old ()) = some (advance cache R old) := decode_encode _

#print axioms produce_eq

#print axioms decode_encode
#print axioms decode_advance
end Mochi.Foot.FlatBootPacket
