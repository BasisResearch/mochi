import Mochi.Remote.PullHash
import Mochi.Impl.Fast.Sha256Dense

/-! Only the full-history clone/pull client selects the equal hash builder.
The shared scan, loaded boot, checkpoint protocol and reference definitions
remain unchanged. -/
namespace Mochi.Remote.PullDense
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast
open Mochi.Crash.ArrayWal PullClientB

def bootScan (ob lb : ByteArray) : Except String Mochi.Foot.Small := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := Sha256Dense.build objs
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  rs.foldlM (Mochi.Foot.hashStep (objectHashCache os.objs)) {}

theorem bootScan_eq (ob lb : ByteArray) : bootScan ob lb = Mochi.Foot.bootScanHash ob lb := by
  simp only [bootScan, Mochi.Foot.bootScanHash, Sha256Dense.build_eq]
  rfl

def checkLoad (o l : ByteArray) : Except String Unit := (bootScan o l).map fun _ => ()

theorem checkLoad_eq (o l : ByteArray) : checkLoad o l = PullHash.checkLoad o l := by
  simp only [checkLoad, PullHash.checkLoad, bootScan_eq]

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

theorem apply_eq (lo ll : ByteArray) (r : RespB) : apply lo ll r = PullHash.apply lo ll r := by
  cases r <;> simp only [apply, PullHash.apply, checkLoad_eq] <;> rfl

@[csimp] theorem apply_eq_dense : @PullHash.apply = @apply := by
  funext lo ll r
  exact (apply_eq lo ll r).symm

#print axioms bootScan_eq
#print axioms checkLoad_eq
#print axioms apply_eq
#print axioms apply_eq_dense
end Mochi.Remote.PullDense
