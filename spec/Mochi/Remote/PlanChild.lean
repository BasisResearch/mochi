import Mochi.Remote.DaemonT

/-!
# A landing planned in a child process (C27-D-overcap)

`mochid` plans a request in a forked child (`spec/Mochid.lean`, `planChild`;
the fork in `spec/c/mochid_fork.c`), so a plan past the memory or time cap
ends the child alone: the request is refused and the daemon keeps serving.
The child computes the plan the worker would (`mk now req S0`, a pure
function of values it holds, copied by the fork) and writes its encoding;
the parent decodes it and steps the machine with it as a constant planner.

- `decodePlan_encodePlan`: the parent gets back exactly the child's plan.
- `waitStep_const`: from a waiting state, the machine stepped with the
  constant planner `fun _ _ _ => mk now req S0` (its snapshot `S0`,
  `planSnapT`) on `(now, req)` reaches the state it reaches with `mk`: the
  machine plans only on its own snapshot, once.

Trusted (`docs/TCB.md`): that the forked child computes the same value from
the same inputs, and that the pipe carries its bytes unchanged.
-/

namespace Mochi.Remote

open Mochi.Impl Codec

namespace C

def batch : Codec Crash.Batch :=
  iso (prod (list bytes) (list bytes)) (fun x => ⟨x.1, x.2⟩) (fun b => (b.objs, b.recs)) (fun _ => rfl)

def plan : Codec Plan :=
  iso (prod (option batch) (prod (list action) resp)) (fun x => ⟨x.1, x.2.1, x.2.2⟩)
    (fun p => (p.batch, p.server, p.reply)) (fun _ => rfl)

end C

def encodePlan (p : Plan) : Bytes := C.plan.enc p
def decodePlan (b : Bytes) : Option Plan := C.plan.decode b

theorem decodePlan_encodePlan (p : Plan) : decodePlan (encodePlan p) = some p :=
  Codec.decode_encode C.plan p

/-- The snapshot a waiting state plans on: the machine waits for a request
exactly from such a state (`dNextT`'s `.recv` case with nothing pending). -/
def planSnapT : DStateT → Option SnapT
  | .wal c (some S0) none _ =>
    match Crash.walNext c with
    | .recv _ => some S0
    | _ => none
  | _ => none

/-- The state a waiting step reaches on request `x` (none if it does not wait). -/
def waitStep (a : DActT) (x : Nat × ReqB) : Option DStateT :=
  match a with
  | .wait k => some (k x)
  | _ => none

/-- **The child's plan, as a constant planner, steps as the planner itself.** -/
theorem waitStep_const {mk : Nat → ReqB → SnapT → Plan} {s : DStateT} {S0 : SnapT}
    (hs : planSnapT s = some S0) (now : Nat) (req : ReqB) :
    waitStep (dNextT (fun _ _ _ => mk now req S0) s) (now, req) = waitStep (dNextT mk s) (now, req) := by
  match s, hs with
  | .wal c (some S1) none begun, hs =>
    simp only [planSnapT] at hs
    cases hw : Crash.walNext c with
    | recv k =>
      rw [hw] at hs
      cases hs
      simp only [dNextT, hw, waitStep]
    | _ => rw [hw] at hs; cases hs

/-- Whether a state waits (so `waitStep` of its step is `some`). -/
theorem waitStep_isSome {mk : Nat → ReqB → SnapT → Plan} {s : DStateT} {S0 : SnapT}
    (hs : planSnapT s = some S0) (x : Nat × ReqB) : (waitStep (dNextT mk s) x).isSome := by
  match s, hs with
  | .wal c (some S1) none begun, hs =>
    simp only [planSnapT] at hs
    cases hw : Crash.walNext c with
    | recv k => simp only [dNextT, hw, waitStep, Option.isSome_some]
    | _ => rw [hw] at hs; cases hs

end Mochi.Remote
