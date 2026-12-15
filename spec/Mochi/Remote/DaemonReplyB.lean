import Mochi.Remote.PlanReplyB
import Mochi.Remote.RdStart

/-! The same mapped WAL machine, retaining byte-array reply payloads in pending
and delivered plans. Expanding each action/state gives RdMachine.dNextF exactly. -/
namespace Mochi.Remote.DaemonReplyB
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot
open Mochi.Remote.RdMachine
open Crash (Batch Obs Ctl walNext loadedOf Call Ret)
open PlanReplyB (Packed)

def after (F : RdMachine.FOps) (S : RdMachine.SnapF) (p : Packed) : RdMachine.SnapF :=
  match p.batch with | some b => S.extendBy F b | none => S

theorem after_eq (F : RdMachine.FOps) (S : RdMachine.SnapF) (p : Packed) :
    after F S p = S.after F (PlanReplyB.expand p) := rfl

inductive State where
  | wal (c : Ctl) (S : Option RdMachine.SnapF) (pend : Option Packed) (begun : Bool)
  | pub (S : RdMachine.SnapF) (k : State)
  | reply (p : Packed) (S : RdMachine.SnapF) (k : State)
  | refuse (r : Resp) (k : State)
  | stopped (r : Option Resp)

inductive Act where
  | call (x : Call) (k : Ret → State)
  | emit (o : Obs) (k : State)
  | recv (b : Batch) (k : State)
  | wait (k : Nat × ReqB → State)
  | publish (S : RdMachine.SnapF) (k : State)
  | deliver (p : Packed) (S : RdMachine.SnapF) (k : State)
  | refuse (r : Resp) (k : State)
  | done (r : Option Resp)

def stateOf : State → RdMachine.DStateF
  | .wal c S p b => .wal c S (p.map PlanReplyB.expand) b
  | .pub S k => .pub S (stateOf k)
  | .reply p S k => .reply (PlanReplyB.expand p) S (stateOf k)
  | .refuse r k => .refuse r (stateOf k)
  | .stopped r => .stopped r

def actOf : Act → RdMachine.DActF
  | .call x k => .call x (fun r => stateOf (k r))
  | .emit o k => .emit o (stateOf k)
  | .recv b k => .recv b (stateOf k)
  | .wait k => .wait (fun x => stateOf (k x))
  | .publish S k => .publish S (stateOf k)
  | .deliver p S k => .deliver (PlanReplyB.expand p) S (stateOf k)
  | .refuse r k => .refuse r (stateOf k)
  | .done r => .done r

def next (F : RdMachine.FOps) (plan : Nat → ReqB → RdMachine.SnapF → Packed) : State → Act
  | .pub S k => .publish S k
  | .reply p S k => .deliver p S k
  | .refuse r k => .refuse r k
  | .stopped r => .done r
  | .wal c S pend begun =>
    match walNext c with
    | .call x k => .call x fun r => .wal (k r) S pend begun
    | .emit (.recovered o r) k =>
      match loadedOf c with
      | none => .emit (.recovered o r) (.stopped none)
      | some (co,cl) =>
        .emit (.recovered o r) (.pub (RdMachine.SnapF.boot F co cl) (.wal k (some (RdMachine.SnapF.boot F co cl)) none false))
    | .emit (.begin b) k => .emit (.begin b) (.wal k S pend true)
    | .emit .ack k =>
      match pend,S with
      | some p,some S0 => .emit .ack (.reply p (after F S0 p) (.wal k (some (after F S0 p)) none false))
      | _,_ => .emit .ack (.wal k S none false)
    | .recv k =>
      match S,pend,begun with
      | some S0,none,_ => .wait fun x =>
        let p := plan x.1 x.2 S0
        match p.batch with
        | none => .reply p S0 (.wal c (some S0) none false)
        | some _ => .wal c (some S0) (some p) false
      | some S0,some p,false =>
        match p.batch with
        | some b => .recv b (.wal (k b) (some S0) (some p) false)
        | none => .done none
      | some S0,some _,true => .refuse notDurable (.wal c (some S0) none false)
      | none,_,_ => .done none
    | .stop => .done (pend.map fun _ => stopResp)

theorem next_eq (F : RdMachine.FOps) (plan : Nat → ReqB → RdMachine.SnapF → Packed) (s : State) :
    actOf (next F plan s) =
      RdMachine.dNextF {F with plan := fun n r S => PlanReplyB.expand (plan n r S)} (stateOf s) := by
  cases s with
  | pub S k => rfl
  | reply p S k => rfl
  | refuse r k => rfl
  | stopped r => rfl
  | wal c S pend begun =>
    simp only [next,RdMachine.dNextF,stateOf]
    cases hw : walNext c with
    | call x k => rfl
    | stop => cases pend <;> rfl
    | emit o k =>
      cases o with
      | recovered o r => cases loadedOf c <;> rfl
      | «begin» b => rfl
      | ack => cases pend <;> cases S <;> rfl
    | recv k =>
      cases S with
      | none => cases pend <;> cases begun <;> rfl
      | some S =>
        cases pend with
        | none =>
          apply congrArg RdMachine.DActF.wait
          funext x
          cases hp : (plan x.1 x.2 S).batch <;> simp only [actOf,stateOf,PlanReplyB.expand,hp,Option.map_none,Option.map_some]
        | some p => cases begun <;> cases hp : p.batch <;>
            simp only [hw,PlanReplyB.expand,hp,actOf,stateOf,Option.map_some,Option.map_none]

def ready (objects : Thunk ByteArray) (size : Nat) (log : ByteArray) (D : StoreRd) : State :=
  let S : RdMachine.SnapF := ⟨objects,.empty,log,.ok D⟩
  .pub S (.wal (.serve size log.size) (some S) none false)

theorem ready_eq (objects : Thunk ByteArray) (size : Nat) (log : ByteArray) (D : StoreRd) :
    stateOf (ready objects size log D) = RdMachine.ready objects size log D := rfl

def planSnap : State → Option RdMachine.SnapF
  | .wal c (some S) none _ => match walNext c with | .recv _ => some S | _ => none
  | _ => none

theorem planSnap_eq (s : State) : planSnap s = RdMachine.planSnap (stateOf s) := by
  cases s with
  | wal c S pend begun => cases S <;> cases pend <;> rfl
  | _ => rfl

#print axioms after_eq
#print axioms next_eq
#print axioms ready_eq
#print axioms planSnap_eq
end Mochi.Remote.DaemonReplyB
