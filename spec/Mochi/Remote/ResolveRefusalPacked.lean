import Mochi.Remote.ResolveRefusalGuard

/-! Packed form of the same outer policy. No reply or file payload is expanded
in the request lane; only action constructors and the final exit are inspected. -/
namespace Mochi.Remote.ResolveRefusalGuard
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent
open ResolveNoLoss (replyActs)
open PlanReplyB

def quietB : ActionB → Bool
  | .append .. | .write .. | .appendAfter .. | .rmtree .. => false
  | _ => true

theorem quietB_eq (a : ActionB) : quietB a = quiet a.toAction := by cases a <;> rfl

def exitB (acts : List ActionB) : Option Nat :=
  acts.reverse.findSome? fun a => match a with | .exit n => some n | _ => none

theorem exitB_eq (acts : List ActionB) :
    exitB acts = ResolveAtomic.exitCode (acts.map ActionB.toAction) := by
  unfold exitB ResolveAtomic.exitCode
  rw [← List.map_reverse, List.findSome?_map]
  simp only [Function.comp_def]
  congr 1
  funext a
  cases a <;> rfl

def cleanB (p : PlanReplyB.Packed) : Bool :=
  p.batch.isNone && p.server.all quietB &&
    (match p.reply with | .acts a => a.all quietB | _ => true)

theorem cleanB_eq (p : PlanReplyB.Packed) : cleanB p = clean (PlanReplyB.expand p) := by
  cases hr : p.reply <;>
    simp [cleanB,clean,PlanReplyB.expand,RespB.toResp,hr,replyActs,
      List.all_map,Function.comp_def,← quietB_eq]

def refusingB (p : PlanReplyB.Packed) : Bool :=
  match p.reply with
  | .acts a => (exitB a).any refusalCode
  | _ => false

theorem refusingB_eq (p : PlanReplyB.Packed) : refusingB p = refusing (PlanReplyB.expand p) := by
  cases hr : p.reply <;> simp [refusingB,refusing,PlanReplyB.expand,RespB.toResp,hr,exitB_eq]

def packed (cmd : ACmd) (p : PlanReplyB.Packed) : PlanReplyB.Packed :=
  match cmd with
  | .resolve _ ws _ _ j =>
    if refusingB p && !cleanB p then
      PlanReplyB.ofPlan (ResolveAtomic.refusal j ws
        ((match p.reply with | .acts a => exitB a | _ => none).getD exitUnresolved))
    else p
  | _ => p

theorem packed_eq (cmd : ACmd) (p : PlanReplyB.Packed) :
    PlanReplyB.expand (packed cmd p) = guard cmd (PlanReplyB.expand p) := by
  cases cmd <;> try rfl
  case resolve ids ws it rd j =>
    simp only [packed,guard,refusingB_eq,cleanB_eq]
    split
    · rw [PlanReplyB.expand_ofPlan]
      congr 2
      cases hr : p.reply <;>
        simp [PlanReplyB.expand,RespB.toResp,hr,exitB_eq]
    · rfl

def packedB (req : ReqB) (p : PlanReplyB.Packed) : PlanReplyB.Packed :=
  match req with
  | .agent cmd _ | .other (.agent cmd _) => packed cmd p
  | _ => p

theorem packedB_eq (req : ReqB) (p : PlanReplyB.Packed) :
    PlanReplyB.expand (packedB req p) = guardB req (PlanReplyB.expand p) := by
  cases req with
  | agent cmd inp => exact packed_eq cmd p
  | other req => cases req <;> first | exact packed_eq _ p | rfl

/-- Packed successes are the original object, with identical byte arrays. -/
theorem packed_success (cmd : ACmd) (p : PlanReplyB.Packed) (h : refusingB p = false) :
    packed cmd p = p := by cases cmd <;> simp [packed,h]

theorem packed_effect_free (cmd : ACmd) (p : PlanReplyB.Packed) (h : cleanB p = true) :
    packed cmd p = p := by cases cmd <;> simp [packed,h]

#print axioms quietB_eq
#print axioms exitB_eq
#print axioms cleanB_eq
#print axioms refusingB_eq
#print axioms packed_eq
#print axioms packedB_eq
#print axioms packed_success
#print axioms packed_effect_free
end Mochi.Remote.ResolveRefusalGuard
