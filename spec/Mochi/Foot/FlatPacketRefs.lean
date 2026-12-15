import Mochi.Foot.FlatBootPacket
import Mochi.Remote.StatusRefs

/-! Preserve unchanged flat-prefix line lists across the existing child pipe.
References compare the entire row payload; no cache provenance, uniqueness,
ordering or hash premise is needed for the packet round trip. -/
namespace Mochi.Foot.FlatPacketRefs
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Foot.FlatBootReuse

abbrev Payload := List String × Option (List Nat)
abbrev Dict := Std.HashMap Nat Payload
abbrev Refs := List (Nat × Option Payload)

def dictionary (rows : Rows) : Dict :=
  rows.foldl (fun d r => d.insert r.1 r.2) {}

def packOne (d : Dict) (r : Nat × Payload) : Nat × Option Payload :=
  match d[r.1]? with
  | some p => if p == r.2 then (r.1,none) else (r.1,some r.2)
  | none => (r.1,some r.2)

def unpackOne (d : Dict) (r : Nat × Option Payload) : Option (Nat × Payload) :=
  match r.2 with
  | some p => some (r.1,p)
  | none => d[r.1]?.map (r.1,·)

theorem unpack_pack_one (d : Dict) (r : Nat × Payload) :
    unpackOne d (packOne d r) = some r := by
  rcases r with ⟨f,p⟩
  simp only [packOne]
  cases hd : d[f]? with
  | none => rfl
  | some q =>
    dsimp only
    split
    · next h =>
      have he : q = p := eq_of_beq h
      subst q
      simp only [unpackOne,hd,Option.map_some]
    · rfl

def pack (base rows : Rows) : Refs := rows.map (packOne (dictionary base))

def unpack (base : Rows) (refs : Refs) : Option Rows :=
  refs.mapM (unpackOne (dictionary base))

theorem unpack_pack (base rows : Rows) : unpack base (pack base rows) = some rows := by
  unfold unpack pack
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.mapM_cons,unpack_pack_one,Option.bind_some]
    rw [ih]
    rfl

def refsC : Codec Refs := Codec.list (Codec.prod Codec.nat
  (Codec.option (Codec.prod pathC (Codec.option (Codec.list Codec.nat)))))

def refsB : BCodec refsC := BCodec.list (BCodec.prod BCodec.nat
  (BCodec.option (BCodec.prod pathB (BCodec.option (BCodec.list BCodec.nat)))))

def packetC := Codec.option (Codec.prod Codec.nat refsC)
def packetB : BCodec packetC := BCodec.option (BCodec.prod BCodec.nat refsB)

def encode (old next : Option SavedRows) : ByteArray :=
  Remote.StatusRefs.encode packetB (next.map fun r =>
    (r.1,pack (old.map Prod.snd |>.getD []) r.2))

def decode (old : Option SavedRows) (bytes : ByteArray) : Option (Option SavedRows) := do
  let packet ← packetB.decode bytes
  match packet with
  | none => some none
  | some (c,refs) =>
    (unpack (old.map Prod.snd |>.getD []) refs).map fun rows => some (c,rows)

theorem decode_encode (old next : Option SavedRows) :
    decode old (encode old next) = some next := by
  unfold decode encode
  rw [Remote.StatusRefs.decode_encode]
  cases next <;> simp [bind,Option.bind,unpack_pack]

@[noinline] def produce (cache : KeyCache) (R : Rd) (old : Option SavedRows)
    (_ : Unit) : ByteArray := encode old (advance cache R old)

theorem produce_eq (cache : KeyCache) (R : Rd) (old : Option SavedRows) :
    decode old (produce cache R old ()) = FlatBootPacket.decode (FlatBootPacket.produce cache R old ()) := by
  rw [produce,decode_encode,FlatBootPacket.produce_eq]

#print axioms unpack_pack_one
#print axioms unpack_pack
#print axioms decode_encode
#print axioms produce_eq
end Mochi.Foot.FlatPacketRefs
