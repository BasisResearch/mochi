import Mochi.Remote.PullClientB
import Mochi.Foot.BootHash

namespace Mochi.Remote.PullHash
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Crash.ArrayWal PullClientB

def checkLoad (o l : ByteArray) : Except String Unit :=
  (Mochi.Foot.bootScanHash o l).map fun _ => ()

theorem checkLoad_eq (o l : ByteArray) : checkLoad o l = PullClientB.checkLoad o l := by
  rw [checkLoad, Mochi.Foot.bootScanHash_eq]
  rfl

def request (o : ByteArray) : ByteArray :=
  (encodeReq (.pull o.size (Sha256R.objHash o) [])).toByteArray

theorem request_eq (o : ByteArray) : request o = PullClientB.request o := by
  simp only [request, PullClientB.request, Sha256R.objHash_eq]

@[csimp] theorem request_eq_hash : @PullClientB.request = @request := by
  funext o
  exact (request_eq o).symm

/-- Only full-history client validation is redirected. Existing definitions,
default clone semantics, wire bytes, errors and WAL actions are unchanged. -/
@[csimp] theorem checkLoad_eq_hash : @PullClientB.checkLoad = @checkLoad := by
  funext o l
  exact (checkLoad_eq o l).symm

/-- Compile the caller here too: the original apply module was compiled before
the new check's simplification theorem was imported. -/
def apply (lo ll : ByteArray) : RespB → Option BatchB × List Action
  | .store so sl =>
    if so.isEmpty && sl.isEmpty then (none, [say "already up to date\n"])
    else if h : validStream so && validStream sl then
      match checkLoad (appendShared lo so) (appendShared ll sl) with
      | .ok _ =>
        let rs := (readFramesB sl 0).1
        have ok : validStream so = true ∧ validStream sl = true := by
          simpa only [Bool.and_eq_true] using h
        (some ⟨so, sl, (validB_iff so).mp (by simpa only [validStream_eq] using ok.1),
          (validB_iff sl).mp (by simpa only [validStream_eq] using ok.2)⟩,
          [say s!"pulled {rs.length} records\n"])
      | .error e => (none, [.err s!"refusing the remote's store: {e}\n", .exit exitFailed])
    else (none, [.err "refusing the remote's store: torn frames\n", .exit exitFailed])
  | .fail m => (none, [.err m, .exit exitFailed])
  | .acts _ => (none, [.err "unexpected reply from the remote\n", .exit exitFailed])

theorem apply_eq (lo ll : ByteArray) (r : RespB) : apply lo ll r = PullClientB.apply lo ll r := by
  cases r <;> simp only [apply, PullClientB.apply, checkLoad_eq] <;> rfl

@[csimp] theorem apply_eq_hash : @PullClientB.apply = @apply := by
  funext lo ll r
  exact (apply_eq lo ll r).symm

#print axioms checkLoad_eq
#print axioms checkLoad_eq_hash
#print axioms apply_eq
#print axioms apply_eq_hash
#print axioms request_eq_hash
end Mochi.Remote.PullHash
