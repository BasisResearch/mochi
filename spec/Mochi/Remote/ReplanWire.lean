import Mochi.Remote.ReplanCache

/-! Parent-owned alignment references keep unchanged document keys and LCS
pairs out of the private replan packet. Unknown entries remain inline. -/
namespace Mochi.Remote.ReplanWire
open Mochi Mochi.Impl Mochi.Impl.Agent

inductive Token where
  | reuse : Nat → Token
  | fresh : ReplanAlign.Entry → Token

def tokenCodec : Codec Token where
  enc
    | .reuse i => 0 :: Codec.nat.enc i
    | .fresh e => 1 :: ReplanAlign.entryCodec.enc e
  dec
    | 0 :: r => Codec.nat.dec r |>.map fun (i, rest) => (.reuse i, rest)
    | 1 :: r => ReplanAlign.entryCodec.dec r |>.map fun (e, rest) => (.fresh e, rest)
    | _ => none
  dec_enc t rest := by cases t <;> simp [Codec.dec_enc]

def packEntry (old : ReplanAlign.Memo) (e : ReplanAlign.Entry) : Token :=
  match (old.zipIdx.find? fun q => decide (q.1.input = e.input)) with
  | some (_, i) => .reuse i
  | none => .fresh e

def pack (old m : ReplanAlign.Memo) : List Token := m.map (packEntry old)

def unpack (old : ReplanAlign.Memo) (ts : List Token) : ReplanAlign.Memo :=
  ts.filterMap fun t => match t with
    | .reuse i => old[i]?
    | .fresh e => some e

theorem fresh_eq {old : ReplanAlign.Memo} {e f : ReplanAlign.Entry}
    (h : packEntry old e = .fresh f) : e = f := by
  unfold packEntry at h
  split at h
  · cases h
  · exact Token.fresh.inj h

theorem unpack_pack_sound {old m : ReplanAlign.Memo}
    (ho : ReplanAlign.Sound old) (hm : ReplanAlign.Sound m) :
    ReplanAlign.Sound (unpack old (pack old m)) := by
  intro e he a b hk
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.1 he
  obtain ⟨f, hf, ht⟩ := List.mem_map.1 ht
  cases t with
  | reuse i =>
    simp only [Option.mem_def] at he
    exact ho e (List.mem_of_getElem? he) a b hk
  | fresh f' =>
    have hf' : f = f' := fresh_eq ht
    cases hf'
    cases he
    exact hm e hf a b hk

abbrev Packet := Plan × List Token × List (Option Bool)
def packetCodec : Codec Packet :=
  Codec.prod Mochi.Remote.C.plan (Codec.prod (Codec.list tokenCodec) (Codec.list (Codec.option Codec.bool)))

def restored (old : ReplanCache.Memo) (ctx : List (Array Mochi.Tree.Op)) (m : ReplanCache.Memo) : ReplanCache.Memo :=
  ⟨ReplanAlign.bound (unpack old.align (pack old.align m.align)),
   (TreeGuardMemo.restore ctx (TreeGuardMemo.answers m.trees ctx)).take 4⟩

def encode (old : ReplanCache.Memo) (ctx : List (Array Mochi.Tree.Op)) (v : Plan × ReplanCache.Memo) : Bytes :=
  packetCodec.enc (v.1, pack old.align v.2.align, TreeGuardMemo.answers v.2.trees ctx)

def decode (old : ReplanCache.Memo) (ctx : List (Array Mochi.Tree.Op)) (bytes : Bytes) : Option (Plan × ReplanCache.Memo) :=
  (packetCodec.decode bytes).map fun (p, ts, answers) =>
    (p, ⟨ReplanAlign.bound (unpack old.align ts), (TreeGuardMemo.restore ctx answers).take 4⟩)

theorem packet_roundtrip (old : ReplanCache.Memo) (ctx : List (Array Mochi.Tree.Op)) (p : Plan) (m : ReplanCache.Memo) :
    decode old ctx (encode old ctx (p, m)) = some (p, restored old ctx m) := by
  simp only [decode, encode, Codec.decode_encode, Option.map_some, restored]

theorem restored_sound {old m : ReplanCache.Memo} (ho : ReplanCache.Sound old)
    (hm : ReplanCache.Sound m) (ctx : List (Array Mochi.Tree.Op)) :
    ReplanCache.Sound (restored old ctx m) :=
  ⟨ReplanAlign.bound_sound (unpack_pack_sound ho.1 hm.1),
   TreeGuardMemo.take_sound (TreeGuardMemo.restore_answers_sound hm.2 ctx) 4⟩

#print axioms unpack_pack_sound
#print axioms packet_roundtrip
#print axioms restored_sound
end Mochi.Remote.ReplanWire
