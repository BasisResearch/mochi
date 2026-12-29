import Mochi.Remote.ResolveReplyEffectPacked

/-! **A landing leaves its workspace on the last change it landed**
(C31-R-land-mode-joins-heads). A landing that sets file modes lands two changes, its
edit and then the mode change on it. The planners write the edit's number as the
workspace's base, so the next landing from that workspace started beside the mode change
and forked `main`. Here the base written is the last change of the plan's own batch; a
plan that lands one change is left as it is. Batch, store and events never change. -/
namespace Mochi.Remote.LandBase
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent

/-- The workspace a landing command moves. -/
def workspace? : ACmd → Option String
  | .land ws .. => some ws
  | .resolve _ ws .. => some ws
  | _ => none

/-- The base file a plan moves and what goes in it. -/
def target (cmd : ACmd) (p : Plan) : Option (String × Bytes) :=
  match workspace? cmd, ResolveReplyEffect.change p with
  | some ws, some n => some (baseFile (wsDir ws), (Base.change n).render.toUTF8.toList)
  | _, _ => none

def action (t : String × Bytes) : Action → Action
  | .write f b => .write f (if f == t.1 then t.2 else b)
  | a => a

def move (cmd : ACmd) (p : Plan) : Plan :=
  match target cmd p, p.reply with
  | some t, .acts as => { p with reply := .acts (as.map (action t)) }
  | _, _ => p

theorem move_batch (cmd : ACmd) (p : Plan) : (move cmd p).batch = p.batch := by
  unfold move; split <;> rfl

theorem move_server (cmd : ACmd) (p : Plan) : (move cmd p).server = p.server := by
  unfold move; split <;> rfl

def actionB (t : String × Bytes) : ActionB → ActionB
  | .write f b => .write f (if f == t.1 then t.2.toByteArray else b)
  | a => a

theorem actionB_eq (t : String × Bytes) (a : ActionB) :
    (actionB t a).toAction = action t a.toAction := by
  cases a <;> try rfl
  simp only [actionB, action, ActionB.toAction]
  split <;> simp [BA.toList_toByteArray]

def packed (cmd : ACmd) (p : PlanReplyB.Packed) : PlanReplyB.Packed :=
  match target cmd ⟨p.batch, [], .acts []⟩, p.reply with
  | some t, .acts as => { p with reply := .acts (as.map (actionB t)) }
  | _, _ => p

theorem packed_eq (cmd : ACmd) (p : PlanReplyB.Packed) :
    PlanReplyB.expand (packed cmd p) = move cmd (PlanReplyB.expand p) := by
  have ht : target cmd ⟨p.batch, [], .acts []⟩ = target cmd (PlanReplyB.expand p) := rfl
  unfold packed move
  rw [ht]
  cases h : target cmd (PlanReplyB.expand p) <;> cases hr : p.reply <;>
    simp [PlanReplyB.expand, RespB.toResp, hr, List.map_map, Function.comp_def, actionB_eq]

def forReq (r : Req) (p : Plan) : Plan :=
  match r with | .agent cmd _ => move cmd p | _ => p

def forB (r : ReqB) (p : Plan) : Plan :=
  match r with | .agent cmd _ | .other (.agent cmd _) => move cmd p | _ => p

def packedB (r : ReqB) (p : PlanReplyB.Packed) : PlanReplyB.Packed :=
  match r with | .agent cmd _ | .other (.agent cmd _) => packed cmd p | _ => p

def pair (cmd : ACmd) (q : Option Crash.Batch × List Action) : Option Crash.Batch × List Action :=
  let p := move cmd ⟨q.1, [], .acts q.2⟩
  (p.batch, ResolveNoLoss.replyActs p)

#print axioms packed_eq
end Mochi.Remote.LandBase
