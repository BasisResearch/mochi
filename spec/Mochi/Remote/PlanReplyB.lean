import Mochi.Remote.RespB
import Mochi.Remote.ReplanPacketB

/-! The unchanged child Plan encoding, decoded with byte-array reply payloads.
Expansion is used in specifications/proofs, not in the parent's commit lane. -/
namespace Mochi.Remote.PlanReplyB
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Codec Mochi.Impl.BCodec

structure Packed where
  batch : Option Crash.Batch
  server : List ActionB
  reply : RespB

def expand (p : Packed) : Plan := ⟨p.batch,p.server.map ActionB.toAction,p.reply.toResp⟩

def actionOf : Action → ActionB
  | .out b => .out b.toByteArray
  | .err m => .err m
  | .mkdir p => .mkdir p
  | .append p b => .append p b.toByteArray
  | .write p b => .write p b.toByteArray
  | .appendAfter p b => .appendAfter p b.toByteArray
  | .rmtree p => .rmtree p
  | .exit n => .exit n

theorem actionOf_eq (a : Action) : (actionOf a).toAction = a := by
  cases a <;> simp only [actionOf,ActionB.toAction,Mochi.Impl.BA.toList_toByteArray]

def replyOf : Resp → RespB
  | .acts ms => .acts (ms.map actionOf)
  | .store o l => .store o.toByteArray l.toByteArray
  | .fail m => .fail m

theorem replyOf_eq (r : Resp) : (replyOf r).toResp = r := by
  cases r <;> simp only [replyOf,RespB.toResp,List.map_map,Function.comp_def,actionOf_eq,
    List.map_id_fun',id,Mochi.Impl.BA.toList_toByteArray]

def ofPlan (p : Plan) : Packed := ⟨p.batch,p.server.map actionOf,replyOf p.reply⟩

theorem expand_ofPlan (p : Plan) : expand (ofPlan p) = p := by
  cases p
  simp only [expand,ofPlan,replyOf_eq,List.map_map,Function.comp_def,actionOf_eq,List.map_id_fun',id]

def product {α β γ δ : Type} {a : Codec α} {b : Codec β} {f : γ → α} {g : δ → β}
    (A : MDec a γ f) (B : MDec b δ g) :
    MDec (Codec.prod a b) (γ × δ) (fun x => (f x.1,g x.2)) where
  dec arr i := do
    let (x,j) ← A.dec arr i
    let (y,j) ← B.dec arr j
    pure ((x,y),j)
  ok arr r h := by
    refine MDec.mbind (A.ok arr r h) fun x r1 h1 => ?_
    refine MDec.mbind (B.ok arr r1 h1) fun y r2 h2 => ?_
    exact Agree.some h2

def parts := product (MDec.ofB (BCodec.option ReplanPacketB.batchB))
  (product (MDec.list actionM) respM)

def planM : MDec C.plan Packed expand where
  dec arr i := (parts.dec arr i).map fun x => (⟨x.1.1,x.1.2.1,x.1.2.2⟩,x.2)
  ok arr r h := by
    have hm := Agree.map (parts.ok arr r h)
      (f := fun x => ((⟨x.1.1,x.1.2.1,x.1.2.2⟩ : Plan),x.2))
      (g := fun x => ((⟨x.1.1,x.1.2.1,x.1.2.2⟩ : Plan),x.2))
      (fun _ _ hr => Agree.some hr)
    simpa only [parts,product,MDec.ofB,expand,C.plan,Codec.iso,
      Option.map_map,Function.comp_def,id] using hm

def decode (arr : ByteArray) : Option Packed := do
  let (p,j) ← planM.dec arr 0
  if j = arr.size then some p else none

theorem decode_eq (arr : ByteArray) : (decode arr).map expand = decodePlan arr.toList := by
  obtain ⟨h1,h2⟩ := planM.ok arr arr.toList (List.suffix_refl _)
  simp only [Mochi.Impl.BA.length_toList,Nat.sub_self] at h1
  unfold decode decodePlan Codec.decode
  cases hd : planM.dec arr 0 with
  | none =>
    rw [hd] at h1
    cases hc : C.plan.dec arr.toList with
    | none => rfl
    | some x => rw [hc] at h1; simp at h1
  | some x =>
    obtain ⟨p,j⟩ := x
    rw [hd] at h1
    cases hc : C.plan.dec arr.toList with
    | none => rw [hc] at h1; simp at h1
    | some x =>
      obtain ⟨v,rest⟩ := x
      rw [hc] at h1
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h1
      obtain ⟨hv,hj⟩ := h1
      have hle := (h2 _ hc).length_le
      simp only [Mochi.Impl.BA.length_toList] at hle
      by_cases hr : rest = []
      · subst hr; simp only [List.length_nil,Nat.sub_zero] at hj
        simp [hj,hv]
      · have hj' : j ≠ arr.size := by
          have hl : rest.length ≠ 0 := by simpa using hr
          omega
        simp only [bind,Option.bind_some,hj',↓reduceIte,Option.map_none]
        cases rest with
        | nil => exact absurd rfl hr
        | cons _ _ => rfl

 theorem decode_encoded (p : Plan) :
    (decode (ReplanPacketB.planEnc p ByteArray.empty)).map expand = some p := by
  rw [decode_eq,ReplanPacketB.planEnc_ok]
  simp only [ByteArray.toList_empty,List.nil_append,decodePlan,Codec.decode_encode]

#print axioms actionOf_eq
#print axioms replyOf_eq
#print axioms expand_ofPlan
#print axioms decode_eq
#print axioms decode_encoded
end Mochi.Remote.PlanReplyB
