import Mochi.Remote.PlanReplyB
import Mochi.Remote.RepairGate

namespace Mochi.Remote.PlanReplyB
open Mochi.Impl Mochi.Impl.Cli

def actionEnc (a : ActionB) (buf : ByteArray) : ByteArray :=
  match a with
  | .out b => BCodec.barr.enc b (BCodec.encNatB 0 buf)
  | .err m => BCodec.string.enc m (BCodec.encNatB 1 buf)
  | .mkdir d => BCodec.string.enc d (BCodec.encNatB 2 buf)
  | .append f b => BCodec.barr.enc b (BCodec.string.enc f (BCodec.encNatB 3 buf))
  | .write f b => BCodec.barr.enc b (BCodec.string.enc f (BCodec.encNatB 4 buf))
  | .appendAfter f b => BCodec.barr.enc b (BCodec.string.enc f (BCodec.encNatB 5 buf))
  | .rmtree d => BCodec.string.enc d (BCodec.encNatB 6 buf)
  | .exit n => BCodec.nat.enc n (BCodec.encNatB 7 buf)

theorem actionEnc_eq (a : ActionB) (buf : ByteArray) :
    actionEnc a buf = actionEncB a.toAction buf := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  cases a <;> simp only [actionEnc,actionEncB,ActionB.toAction,BCodec.enc_ok,
    BCodec.encNatB_ok,Codec.barr,Codec.iso]

def replyEnc (r : RespB) (buf : ByteArray) : ByteArray :=
  match r with
  | .acts ms => ms.foldl (fun b a => actionEnc a b) (BCodec.encNatB ms.length (BCodec.encNatB 0 buf))
  | .store o l => BCodec.barr.enc l (BCodec.barr.enc o (BCodec.encNatB 1 buf))
  | .fail m => BCodec.string.enc m (BCodec.encNatB 2 buf)

theorem fold_actionEnc (ms : List ActionB) (buf : ByteArray) :
    ms.foldl (fun b a => actionEnc a b) buf =
      (ms.map ActionB.toAction).foldl (fun b a => actionEncB a b) buf := by
  induction ms generalizing buf with
  | nil => rfl
  | cons a ms ih => simpa only [List.foldl_cons,List.map_cons,actionEnc_eq] using ih (actionEnc a buf)

theorem replyEnc_eq (r : RespB) (buf : ByteArray) : replyEnc r buf = respEncB r.toResp buf := by
  cases r with
  | acts ms => simp only [replyEnc,RespB.toResp,respEncB,List.length_map,fold_actionEnc]
  | store o l =>
    apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
    simp only [replyEnc,RespB.toResp,respEncB,BCodec.enc_ok,Codec.barr,Codec.iso]
  | fail m => rfl

def render (rt : Http.Route) (r : RespB) : ByteArray :=
  match rt with
  | .proto b _ => responseB 200 "application/octet-stream"
      (replyEnc r ((ByteArray.emptyWithCapacity 65536).push (replyVersion b)))
  | rt => renderB rt r.toResp

theorem render_eq (rt : Http.Route) (r : RespB) : render rt r = renderB rt r.toResp := by
  cases rt <;> simp only [render,renderB,respForB,replyEnc_eq]

def moved (r : RespB) : Bool :=
  match r with | .fail m => m.startsWith RepairGate.movedPrefix | _ => false

theorem moved_eq (r : RespB) : moved r = RepairGate.movedReply r.toResp := by
  cases r <;> rfl

def repeatNote (n : Nat) : RespB → RespB
  | .fail m => replyOf (RepairGate.repeatNote n (.fail m))
  | r => r

theorem repeatNote_eq (n : Nat) (r : RespB) :
    (repeatNote n r).toResp = RepairGate.repeatNote n r.toResp := by
  cases r with
  | acts ms => rfl
  | store o l => rfl
  | fail m => exact replyOf_eq _

/-- Only refusal text is inspected by the unchanged shell repair hook. -/
def shadow : RespB → Resp
  | .fail m => .fail m
  | _ => .acts []

def restore (r : RespB) (note : Resp) : RespB :=
  match r with | .fail _ => replyOf note | _ => r

theorem moved_shadow_eq (r : RespB) :
    RepairGate.movedReply (shadow r) = RepairGate.movedReply r.toResp := by
  cases r <;> rfl

theorem restore_self (r : RespB) : (restore r (shadow r)).toResp = r.toResp := by
  cases r <;> rfl

theorem restore_repeat (n : Nat) (r : RespB) :
    (restore r (RepairGate.repeatNote n (shadow r))).toResp =
      RepairGate.repeatNote n r.toResp := by
  cases r with
  | acts ms => rfl
  | store o l => rfl
  | fail m => exact replyOf_eq _

#print axioms moved_shadow_eq
#print axioms restore_self
#print axioms restore_repeat

#print axioms actionEnc_eq
#print axioms fold_actionEnc
#print axioms replyEnc_eq
#print axioms render_eq
#print axioms moved_eq
#print axioms repeatNote_eq
end Mochi.Remote.PlanReplyB
