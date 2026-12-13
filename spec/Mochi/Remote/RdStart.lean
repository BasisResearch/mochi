import Mochi.Foot.Daemon
import Mochi.Remote.BootT

namespace Mochi.Remote.RdMachine
open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Foot

/-- A mapped thunk and an array thunk represent the same bytes. -/
theorem thunk_eq_of_get {α : Type} {a b : Thunk α} (h : a.get = b.get) : a = b := by
  cases a with
  | mk f =>
    cases b with
    | mk g =>
      congr 1
      funext u
      cases u
      exact h

/-- The clean recovered continuation, with no byte lists or loaded state. -/
def ready (objects : Thunk ByteArray) (size : Nat) (log : ByteArray) (D : StoreRd) : DStateF :=
  let S : SnapF := ⟨objects, .empty, log, .ok D⟩
  .pub S (.wal (.serve size log.size) (some S) none false)

theorem ready_rel {objects : Thunk ByteArray} {co cl : ByteArray} {D : StoreRd} {st : FState}
    (ho : objects.get = co) (hl : FState.loadB co cl = .ok st) (hD : D.Agrees st) :
    RelS2 (ready objects co.size cl D)
      (.pub (SnapT.boot co.toList cl.toList)
        (.wal (.serve co.size cl.size) (some (SnapT.boot co.toList cl.toList)) none false)) := by
  have ho' : objects = Thunk.pure co.toList.toByteArray := by
    apply thunk_eq_of_get
    simpa only [Thunk.get, Thunk.pure, toByteArray_toList] using ho
  have hs : RelF2 (⟨objects, .empty, cl, .ok D⟩ : SnapF) (SnapT.boot co.toList cl.toList) := by
    refine ⟨ho', rfl, toByteArray_toList cl |>.symm, ?_, ?_⟩
    · have hl' : FState.load co.toList cl.toList = .ok st := by simpa only [loadB_eq] using hl
      simp only [SnapT.boot, hl', StoreReadsFor]
      exact hD
    · intro s hst
      have hst' : FState.loadB co cl = .ok s := by simpa only [SnapT.boot, loadB_eq] using hst
      simpa only [SnapT.boot, SnapT.bytes, toByteArray_toList, Thunk.pure, Thunk.get,
        ba_append_empty] using hst'
  exact .pub hs (fun I => .wal (.some hs I))

/-- Starting at ready is the unchanged clean-boot transition's continuation.
Only the silent recovered observation is omitted by the shell. -/
theorem ready_fastRec {objects : Thunk ByteArray} {co cl : ByteArray} {D : StoreRd} {st : FState}
    (ho : objects.get = co) (hl : FState.loadB co cl = .ok st) (hD : D.Agrees st)
    (mk : Nat → ReqB → SnapT → Plan) :
    ∃ o k, dNextT mk (.wal (.fastRec co.toList cl.toList) none none false) = .emit o k ∧
      RelS2 (ready objects co.size cl D) k := by
  refine ⟨_, _, rfl, ?_⟩
  simpa only [BA.length_toList] using ready_rel ho hl hD

/-- The child-returned plan steps precisely as the snapshot's planner. -/
def planSnap : DStateF → Option SnapF
  | .wal c (some S) none _ => match Crash.walNext c with | .recv _ => some S | _ => none
  | _ => none

def waitStep : DActF → Nat × ReqB → Option DStateF
  | .wait k, x => some (k x)
  | _, _ => none

theorem waitStep_const {F : FOps} {s : DStateF} {S : SnapF}
    (hs : planSnap s = some S) (now : Nat) (req : ReqB) :
    waitStep (dNextF {F with plan := fun _ _ _ => F.plan now req S} s) (now,req) =
      waitStep (dNextF F s) (now,req) := by
  match s, hs with
  | .wal c (some S1) none begun, hs =>
    simp only [planSnap] at hs
    cases hw : Crash.walNext c with
    | recv k =>
      rw [hw] at hs
      cases hs
      simp only [dNextF, hw, waitStep]
    | _ => rw [hw] at hs; cases hs

#print axioms ready_fastRec
#print axioms ready_rel
#print axioms waitStep_const
end Mochi.Remote.RdMachine
