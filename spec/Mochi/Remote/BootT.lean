import Mochi.Remote.DaemonT
import Mochi.Impl.Fast.LoadB
import Mochi.Crash.WalBootB

/-! The existing daemon boot snapshot, loading frames from byte arrays. -/
namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Fast
open Crash (walBootNext loadedOf)

/-- Share the arrays used by the snapshot with the already proved array loader. -/
def SnapT.bootB (co cl : Bytes) : SnapT :=
  let ob := co.toByteArray
  let lb := cl.toByteArray
  ⟨Thunk.pure ob, .empty, lb, FState.loadB ob lb⟩

/-- No snapshot field, error or loaded state changes. -/
@[csimp] theorem SnapT.boot_eq_bootB : @SnapT.boot = @SnapT.bootB := by
  funext co cl
  dsimp only [SnapT.boot, SnapT.bootB]
  rw [loadB_eq]
  simp only [Mochi.Impl.Fast.toList_toByteArray]


/-- Recompile the unchanged transition with the proved array boot substitution.
The existing compiled transition predates that substitution. -/
def dNextBootT (mk : Nat → ReqB → SnapT → Plan) : DStateT → DActT
  | .pub S k => .publish S k
  | .reply p S k => .deliver p S k
  | .refuse r k => .refuse r k
  | .stopped r => .done r
  | .wal c S pend begun =>
    match walBootNext c with
    | .call x k => .call x fun r => .wal (k r) S pend begun
    | .emit (.recovered o r) k =>
      match loadedOf c with
      | none => .emit (.recovered o r) (.stopped none)
      | some (co, cl) =>
        .emit (.recovered o r) (.pub (SnapT.boot co cl) (.wal k (some (SnapT.boot co cl)) none false))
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

/-- The transition is the existing machine, on every state. -/
@[csimp] theorem dNextT_eq_bootT : @dNextT = @dNextBootT := by
  funext mk s
  simp only [dNextBootT, Crash.walBootNext_eq]
  rfl

/-- The clean-boot continuation. The shell discards the recovered observation;
its frame lists need not be allocated to take this same continuation. -/
def fastBootNext : DStateT → Option DStateT
  | .wal (.fastRec co cl) _ _ _ =>
      let S := SnapT.boot co cl
      some (.pub S (.wal (.serve co.length cl.length) (some S) none false))
  | _ => none

/-- Exactly the old transition's continuation, restricted to clean boot. -/
theorem fastBootNext_eq (mk : Nat → ReqB → SnapT → Plan) (s : DStateT) :
    fastBootNext s = match s with
      | .wal (.fastRec ..) _ _ _ => match dNextT mk s with
        | .emit _ k => some k
        | _ => none
      | _ => none := by
  cases s with
  | wal c S p b => cases c <;> rfl
  | _ => rfl

/-- A shell taking the shortcut performs the old machine's next silent step. -/
theorem fastBootNext_sound (mk : Nat → ReqB → SnapT → Plan) {s k : DStateT}
    (h : fastBootNext s = some k) : ∃ o, dNextT mk s = .emit o k := by
  cases s with
  | wal c S p b =>
    cases c <;> simp only [fastBootNext] at h <;> cases h
    exact ⟨_, rfl⟩
  | _ => simp [fastBootNext] at h

end Mochi.Remote
