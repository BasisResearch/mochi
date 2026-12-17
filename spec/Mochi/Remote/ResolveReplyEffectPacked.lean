import Mochi.Remote.ResolveReplyEffect

/-! Packed reply annotation. Only JSON stdout bytes are read as a list; file,
store and event payloads remain their original byte arrays. -/
namespace Mochi.Remote.ResolveReplyEffect
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent
open ResolveNoLoss (replyActs)

def erase : Action → Action
  | .out _ => .out []
  | .append p _ => .append p []
  | .write p _ => .write p []
  | .appendAfter p _ => .appendAfter p []
  | a => a

def eraseB : ActionB → Action
  | .out _ => .out []
  | .append p _ => .append p []
  | .write p _ => .write p []
  | .appendAfter p _ => .appendAfter p []
  | .err m => .err m
  | .mkdir p => .mkdir p
  | .rmtree p => .rmtree p
  | .exit n => .exit n

theorem eraseB_eq (a : ActionB) : eraseB a = erase a.toAction := by cases a <;> rfl

theorem erase_appends (as : List Action) :
    (appendsOf (as.map erase)).isEmpty = (appendsOf as).isEmpty := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [erase,appendsOf] at ih ⊢ <;> exact ih

theorem erase_writes (as : List Action) :
    (writesOf (as.map erase)).map (·.1) = (writesOf as).map (·.1) := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [erase,writesOf] at ih ⊢ <;> exact ih

theorem erase_removed (as : List Action) :
    rmtreesOf (as.map erase) = rmtreesOf as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [erase,rmtreesOf] at ih ⊢ <;> exact ih

theorem erase_claim (as : List Action) : claimOf (as.map erase) = claimOf as := by
  simp only [claimOf,erase_appends,erase_writes,erase_removed]

def replyB (p : PlanReplyB.Packed) : List ActionB :=
  match p.reply with | .acts as => as | _ => []

theorem replyB_eq (p : PlanReplyB.Packed) :
    replyActs (PlanReplyB.expand p) = (replyB p).map ActionB.toAction := by
  cases p with | mk b s r => cases r <;> rfl

/-- A tag/path-only Plan used to compute the same claim without expanding a
single file, event or store byte array. Its outputs are empty too. -/
def shadow (p : PlanReplyB.Packed) : Plan :=
  ⟨p.batch,p.server.map eraseB,.acts ((replyB p).map eraseB)⟩

theorem claim_body (p : Plan) :
    claim p = { claimOf (p.server ++ replyActs p) with
      committed := p.batch.isSome || (claimOf (p.server ++ replyActs p)).committed } := rfl

theorem shadow_claim (p : PlanReplyB.Packed) : claim (shadow p) = claim (PlanReplyB.expand p) := by
  have he : p.server.map eraseB ++ (replyB p).map eraseB =
      (p.server.map ActionB.toAction ++ (replyB p).map ActionB.toAction).map erase := by
    have hf : eraseB = erase ∘ ActionB.toAction := funext eraseB_eq
    simp only [hf,List.map_append,List.map_map,Function.comp_def]
  rw [claim_body,claim_body,replyB_eq p]
  simp only [shadow,replyActs,PlanReplyB.expand]
  rw [he,erase_claim]

def actionB (p : PlanReplyB.Packed) : ActionB → ActionB
  | .out b => .out ((out (shadow p) b.toList).toByteArray)
  | a => a

theorem actionB_eq (p : PlanReplyB.Packed) (a : ActionB) :
    (actionB p a).toAction = action (PlanReplyB.expand p) a.toAction := by
  cases a <;> try rfl
  simp only [actionB,ActionB.toAction,action,BA.toList_toByteArray]
  rw [out_congr (shadow p) (PlanReplyB.expand p) rfl (shadow_claim p)]

def packed (cmd : ACmd) (p : PlanReplyB.Packed) : PlanReplyB.Packed :=
  match cmd,p.reply with
  | .resolve _ _ _ _ true,.acts as =>
    if ResolveRefusalGuard.exitB as == some exitOk then { p with reply := .acts (as.map (actionB p)) }
    else p
  | _,_ => p

theorem packed_eq (cmd : ACmd) (p : PlanReplyB.Packed) :
    PlanReplyB.expand (packed cmd p) = annotate cmd (PlanReplyB.expand p) := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    cases j <;> try rfl
    cases hr : p.reply <;>
      simp only [packed,annotate,PlanReplyB.expand,RespB.toResp,hr,
        ← ResolveRefusalGuard.exitB_eq] <;> try rfl
    split <;> simp_all [PlanReplyB.expand,RespB.toResp,acts,List.map_map,Function.comp_def,actionB_eq]

def packedB (r : ReqB) (p : PlanReplyB.Packed) : PlanReplyB.Packed :=
  match r with
  | .agent cmd _ | .other (.agent cmd _) => packed cmd p
  | _ => p

theorem packedB_eq (r : ReqB) (p : PlanReplyB.Packed) :
    PlanReplyB.expand (packedB r p) = forB r (PlanReplyB.expand p) := by
  cases r with
  | agent cmd inp => exact packed_eq cmd p
  | other r => cases r <;> simp [packedB,forB,packed_eq]

#print axioms shadow_claim
#print axioms actionB_eq
#print axioms packed_eq
#print axioms packedB_eq
end Mochi.Remote.ResolveReplyEffect
