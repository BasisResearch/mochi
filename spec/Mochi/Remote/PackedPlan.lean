import Mochi.Remote.ReplanPacketB
import Mochi.Remote.ResolveSides

/-! A single stored object can remain a byte array until the child packet is
encoded. Expansion is the exact old Plan; no large byte list is needed in I/O. -/
namespace Mochi.Remote.PackedPlan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

structure Packed where
  body : Option ByteArray
  skeleton : Plan

def inflate (body : ByteArray) (p : Plan) : Plan :=
  match p.batch with
  | none => p
  | some b => {p with batch := some {b with objs := [body.toList]}}

def expand (p : Packed) : Plan :=
  match p.body with | none => p.skeleton | some body => inflate body p.skeleton

def plain (p : Plan) : Packed := ⟨none,p⟩

@[noinline] def encode (p : Packed) : ByteArray :=
  match p.body,p.skeleton.batch with
  | some body,some b =>
    let buf := ByteArray.empty.push (1 : UInt8)
    let buf := BCodec.encNatB 1 buf
    let buf := BCodec.barr.enc body buf
    let buf := (BCodec.list BCodec.bytes).enc b.recs buf
    let buf := BCodec.encNatB p.skeleton.server.length buf
    let buf := p.skeleton.server.foldl (fun b a => actionEncB a b) buf
    respEncB p.skeleton.reply buf
  | _,_ => ReplanPacketB.planEnc p.skeleton ByteArray.empty

 theorem encode_toList (p : Packed) : (encode p).toList = C.plan.enc (expand p) := by
  cases p with
  | mk body skel =>
    cases body with
    | none => simp [encode,expand,ReplanPacketB.planEnc_ok]
    | some body =>
      cases hb : skel.batch with
      | none => simp [encode,expand,inflate,hb,ReplanPacketB.planEnc_ok]
      | some b =>
        simp [encode,expand,inflate,hb,respEncB_ok,foldl_actionEncB,
          BCodec.enc_ok,BCodec.encNatB_ok,C.plan,C.batch,Codec.iso,Codec.prod,
          Codec.option,Codec.list,Codec.barr,Codec.bytes,List.append_assoc]

 theorem encode_eq (p : Packed) : encode p = ReplanPacketB.planEnc (expand p) ByteArray.empty := by
  rw [←toByteArray_toList (encode p),←toByteArray_toList (ReplanPacketB.planEnc (expand p) ByteArray.empty),
    encode_toList,ReplanPacketB.planEnc_ok]
  simp only [ByteArray.toList_empty,List.nil_append]

 def hint (ws : String) (j : Bool) (p : Packed) : Packed :=
  ⟨p.body,ResolveSides.landHint ws j p.skeleton⟩

 theorem hint_eq (ws : String) (j : Bool) (p : Packed) :
    expand (hint ws j p) = ResolveSides.landHint ws j (expand p) := by
  obtain ⟨opt,⟨batch,server,reply⟩⟩ := p
  cases opt with
  | none => rfl
  | some body =>
    cases j <;> cases batch <;> cases reply <;>
      simp [hint,expand,inflate,ResolveSides.landHint,ResolveSides.appendReply]
    all_goals
      rename_i msgs
      by_cases h : ResolveAtomic.exitCode msgs = some exitFlagged <;>
        simp [h]

structure Post where
  run : Plan → Plan
  packed : Packed → Packed
  sound : ∀ p, expand (packed p) = run (expand p)

def postHint (ws : String) (j : Bool) : Post :=
  ⟨ResolveSides.landHint ws j,hint ws j,hint_eq ws j⟩

#print axioms encode_toList
#print axioms encode_eq
#print axioms hint_eq
end Mochi.Remote.PackedPlan
