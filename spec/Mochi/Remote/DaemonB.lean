import Mochi.Hot.Gate
import Mochi.Impl.ByteArr

/-!
# C27 E2: the daemon's snapshot with the store bytes as arrays

`Snap` keeps the store files as `List UInt8`: a cons cell per byte (about 24 bytes
a byte; the Cove store's 290 MB is 7 GB), and every landing builds `S.o ++ frames ..`,
a new list of the whole store. `SnapB` keeps them as `ByteArray`s; `toSnap` is
the `Snap` it stands for. The machine `dNextB` is `dNext` over `SnapB`, and every
run of it is a run of `dNext` with each snapshot read through `toSnap`
(`drunB_drun`), so `daemon_run`, `daemon_acked` and `daemon_snaps` hold of it.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast
open Crash (Batch Obs Ctl walNext loadedOf Call Ret)

theorem ba_toList_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  rw [BA.toList_data, BA.toList_data, BA.toList_data, ByteArray.data_append, Array.toList_append]

structure SnapB where
  o : ByteArray
  l : ByteArray
  st : Except String FState

def SnapB.toSnap (S : SnapB) : Snap := ⟨S.o.toList, S.l.toList, S.st⟩

def SnapB.boot (co cl : Bytes) : SnapB := ⟨co.toByteArray, cl.toByteArray, FState.load co cl⟩

def SnapB.extendBy (S : SnapB) (b : Batch) : SnapB :=
  ⟨S.o ++ (frames b.objs).toByteArray, S.l ++ (frames b.recs).toByteArray, S.st.bind (·.extend b.objs b.recs)⟩

def SnapB.after (S : SnapB) (p : Plan) : SnapB :=
  match p.batch with
  | some b => S.extendBy b
  | none => S

@[simp] theorem SnapB.boot_toSnap (co cl : Bytes) : (SnapB.boot co cl).toSnap = Snap.boot co cl := by
  simp [SnapB.boot, SnapB.toSnap, Snap.boot]

@[simp] theorem SnapB.after_toSnap (S : SnapB) (p : Plan) : (S.after p).toSnap = S.toSnap.after p := by
  unfold SnapB.after Snap.after
  cases p.batch with
  | none => rfl
  | some b => simp [SnapB.extendBy, Snap.extendBy, SnapB.toSnap, ba_toList_append]

/-! ## The machine over `SnapB` (`dNext`'s text, `Snap` read as `SnapB`) -/

inductive DStateB where
  /-- Following `walNext` at `c`, with snapshot `S` (none until boot has
  recovered), `pend` the landing whose batch is pending, `begun` whether that
  batch has begun. -/
  | wal (c : Ctl) (S : Option SnapB) (pend : Option Plan) (begun : Bool)
  /-- Publish `S` (the boot snapshot), then continue at `k`. -/
  | pub (S : SnapB) (k : DStateB)
  /-- Deliver `p` (its server messages and reply), publish `S`, continue at `k`. -/
  | reply (p : Plan) (S : SnapB) (k : DStateB)
  /-- Answer the pending landing with `r` (it was not made durable), continue. -/
  | refuse (r : Resp) (k : DStateB)
  /-- The daemon stops (answering the pending landing with `r`, if any). -/
  | stopped (r : Option Resp)

inductive DActB where
  | call (x : Call) (k : Ret → DStateB)
  | emit (o : Obs) (k : DStateB)
  /-- Give the protocol the batch `b`. -/
  | recv (b : Batch) (k : DStateB)
  /-- Wait for the next landing (and the time it arrived). -/
  | wait (k : Nat × Req → DStateB)
  | publish (S : SnapB) (k : DStateB)
  | deliver (p : Plan) (S : SnapB) (k : DStateB)
  | refuse (r : Resp) (k : DStateB)
  | done (r : Option Resp)

/-- The daemon's control. `mk now req S` plans a landing on snapshot `S`
(`planOn`). -/
def dNextB (mk : Nat → Req → SnapB → Plan) : DStateB → DActB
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
      | some (co, cl) =>
        .emit (.recovered o r) (.pub (SnapB.boot co cl) (.wal k (some (SnapB.boot co cl)) none false))
    | .emit (.begin b) k => .emit (.begin b) (.wal k S pend true)
    | .emit .ack k =>
      match pend, S with
      | some p, some S0 => .emit .ack (.reply p (S0.after p) (.wal k (some (S0.after p)) none false))
      | _, _ => .emit .ack (.wal k S none false)
    | .recv k =>
      match S, pend, begun with
      | some S0, none, _ => .wait fun x =>
        let p := mk x.1 x.2 S0
        match p.batch with
        | none => .reply p S0 (.wal c (some S0) none false)
        | some _ => .wal c (some S0) (some p) false
      | some S0, some p, false =>
        match p.batch with
        | some b => .recv b (.wal (k b) (some S0) (some p) false)
        | none => .done none
      | some S0, some _, true => .refuse notDurable (.wal c (some S0) none false)
      | none, _, _ => .done none
    | .stop => .done (pend.map fun _ => stopResp)

def dInitB : DStateB := .wal .bootO none none false

inductive DEvB where
  | obs (o : Obs)
  | publish (S : SnapB)
  | deliver (p : Plan) (S : SnapB)
  | refuse (r : Resp)
  | done (r : Option Resp)

def dObsB (evs : List DEvB) : List Obs := evs.filterMap fun e => match e with | .obs o => some o | _ => none

/-- A run of the daemon from `s`, until it stops or is killed (`cut`). -/
inductive DRunB (mk : Nat → Req → SnapB → Plan) : DStateB → Crash.FS → List DEvB → Prop
  | call {s fs x k r fs' evs} : dNextB mk s = .call x k → Crash.Step fs x r fs' → DRunB mk (k r) fs' evs →
      DRunB mk s fs evs
  | emit {s fs o k evs} : dNextB mk s = .emit o k → DRunB mk k fs evs → DRunB mk s fs (.obs o :: evs)
  | recv {s fs b k evs} : dNextB mk s = .recv b k → DRunB mk k fs evs → DRunB mk s fs evs
  | wait {s fs k evs} (x : Nat × Req) : dNextB mk s = .wait k → DRunB mk (k x) fs evs → DRunB mk s fs evs
  | publish {s fs S k evs} : dNextB mk s = .publish S k → DRunB mk k fs evs → DRunB mk s fs (.publish S :: evs)
  | deliver {s fs p S k evs} : dNextB mk s = .deliver p S k → DRunB mk k fs evs →
      DRunB mk s fs (.deliver p S :: evs)
  | refuse {s fs r k evs} : dNextB mk s = .refuse r k → DRunB mk k fs evs → DRunB mk s fs (.refuse r :: evs)
  | done {s fs r} : dNextB mk s = .done r → DRunB mk s fs [.done r]
  | cut {s fs} : DRunB mk s fs []


/-! ## Every run of `dNextB` is a run of `dNext` -/

def toD : DStateB → DState
  | .wal c S pend begun => .wal c (S.map SnapB.toSnap) pend begun
  | .pub S k => .pub S.toSnap (toD k)
  | .reply p S k => .reply p S.toSnap (toD k)
  | .refuse r k => .refuse r (toD k)
  | .stopped r => .stopped r

def toA : DActB → DAct
  | .call x k => .call x (toD ∘ k)
  | .emit o k => .emit o (toD k)
  | .recv b k => .recv b (toD k)
  | .wait k => .wait (toD ∘ k)
  | .publish S k => .publish S.toSnap (toD k)
  | .deliver p S k => .deliver p S.toSnap (toD k)
  | .refuse r k => .refuse r (toD k)
  | .done r => .done r

def toEv : DEvB → DEv
  | .obs o => .obs o
  | .publish S => .publish S.toSnap
  | .deliver p S => .deliver p S.toSnap
  | .refuse r => .refuse r
  | .done r => .done r

theorem dNext_toD {mkB : Nat → Req → SnapB → Plan} {mk : Nat → Req → Snap → Plan}
    (hmk : ∀ now req S, mkB now req S = mk now req S.toSnap) (s : DStateB) :
    dNext mk (toD s) = toA (dNextB mkB s) := by
  cases s with
  | pub S k => rfl
  | reply p S k => rfl
  | refuse r k => rfl
  | stopped r => rfl
  | wal c S pend begun =>
    simp only [toD, dNext, dNextB]
    cases hw : walNext c with
    | call x k => simp only [toA]; rfl
    | emit o k =>
      cases o with
      | recovered o r =>
        dsimp only
        cases loadedOf c with
        | none => rfl
        | some x => obtain ⟨co, cl⟩ := x; simp only [toA, toD, SnapB.boot_toSnap, Option.map_some]
      | «begin» b => rfl
      | ack =>
        dsimp only
        cases pend with
        | none => cases S <;> rfl
        | some p => cases S with
          | none => rfl
          | some S0 => simp only [Option.map_some, toA, toD, SnapB.after_toSnap]
    | recv k =>
      dsimp only
      cases S with
      | none => rfl
      | some S0 =>
        simp only [Option.map_some]
        cases pend with
        | none =>
          simp only [toA]
          congr 1
          funext x
          simp only [Function.comp, hmk]
          cases (mk x.1 x.2 S0.toSnap).batch <;> rfl
        | some p =>
          cases begun with
          | false => cases hb : p.batch <;> simp [hb, toA, toD]
          | true => simp [toA, toD]
    | stop => rfl

/-- **Every run of the array-snapshot machine is a run of the daemon machine**,
when `mkB` plans on an array snapshot what `mk` plans on the `Snap` it stands for. -/
theorem drunB_drun {mkB : Nat → Req → SnapB → Plan} {mk : Nat → Req → Snap → Plan}
    (hmk : ∀ now req S, mkB now req S = mk now req S.toSnap) {s fs evs} (h : DRunB mkB s fs evs) :
    DRun mk (toD s) fs (evs.map toEv) := by
  induction h with
  | call hn hs _ ih => exact .call (by rw [dNext_toD hmk, hn]; rfl) hs ih
  | emit hn _ ih => exact .emit (by rw [dNext_toD hmk, hn]; rfl) ih
  | recv hn _ ih => exact .recv (by rw [dNext_toD hmk, hn]; rfl) ih
  | wait x hn _ ih => exact .wait x (by rw [dNext_toD hmk, hn]; rfl) ih
  | publish hn _ ih => exact .publish (by rw [dNext_toD hmk, hn]; rfl) ih
  | deliver hn _ ih => exact .deliver (by rw [dNext_toD hmk, hn]; rfl) ih
  | refuse hn _ ih => exact .refuse (by rw [dNext_toD hmk, hn]; rfl) ih
  | done hn => exact .done (by rw [dNext_toD hmk, hn]; rfl)
  | cut => exact .cut

theorem dInitB_toD : toD dInitB = dInit := rfl

end Mochi.Remote
