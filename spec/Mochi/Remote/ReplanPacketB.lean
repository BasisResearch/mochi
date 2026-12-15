import Mochi.Remote.ReplanViews
import Mochi.Remote.WireB

/-! Serialize the child plan directly to the pipe's byte array, retaining the
original small analysis encodings. The entire packet's bytes stay equal. -/
namespace Mochi.Remote.ReplanPacketB
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def batchB : BCodec C.batch :=
  BCodec.iso (BCodec.prod (BCodec.list BCodec.bytes) (BCodec.list BCodec.bytes))
    (fun x : List Bytes × List Bytes => (⟨x.1,x.2⟩ : Crash.Batch)) (fun b : Crash.Batch => (b.objs,b.recs)) (fun _ => rfl)

@[noinline] def planEnc (p : Plan) (buf : ByteArray) : ByteArray :=
  let buf := (BCodec.option batchB).enc p.batch buf
  let buf := BCodec.encNatB p.server.length buf
  let buf := p.server.foldl (fun b a => actionEncB a b) buf
  respEncB p.reply buf

theorem planEnc_ok (p : Plan) (buf : ByteArray) :
    (planEnc p buf).toList = buf.toList ++ C.plan.enc p := by
  simp only [planEnc,respEncB_ok,foldl_actionEncB,BCodec.encNatB_ok,BCodec.enc_ok]
  simp [C.plan,Codec.iso,Codec.prod,Codec.list,List.append_assoc]

def tail (old : ReplanViews.Memo) (ctx : List (Array Tree.Op)) (m : ReplanViews.Memo) : Bytes :=
  (Codec.prod (Codec.list ReplanWire.tokenCodec) (Codec.list (Codec.option Codec.bool))).enc
    (ReplanWire.pack old.old.align m.old.align,TreeGuardMemo.answers m.old.trees ctx) ++
    (Codec.list (Codec.option TreeScene.dataCodec)).enc (TreeScene.answers m.views ctx)

@[noinline] def encode (old : ReplanViews.Memo) (ctx : List (Array Tree.Op))
    (v : Plan × ReplanViews.Memo) : ByteArray :=
  planEnc v.1 ByteArray.empty ++ (tail old ctx v.2).toByteArray

theorem encode_toList (old : ReplanViews.Memo) (ctx : List (Array Tree.Op))
    (v : Plan × ReplanViews.Memo) :
    (encode old ctx v).toList = ReplanViews.encode old ctx v := by
  simp only [encode,BA.toList_append,planEnc_ok,ByteArray.toList_empty,List.nil_append,
    BA.toList_toByteArray,tail,ReplanViews.encode,ReplanViews.packetCodec,
    ReplanWire.packetCodec,Codec.prod,List.append_assoc]

theorem encode_eq (old : ReplanViews.Memo) (ctx : List (Array Tree.Op))
    (v : Plan × ReplanViews.Memo) :
    encode old ctx v = (ReplanViews.encode old ctx v).toByteArray := by
  rw [←toByteArray_toList (encode old ctx v),encode_toList]

#print axioms planEnc_ok
#print axioms encode_toList
#print axioms encode_eq
end Mochi.Remote.ReplanPacketB
