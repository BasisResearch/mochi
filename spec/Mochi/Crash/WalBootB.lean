import Mochi.Impl.Fast.LoadB

/-! The existing WAL boot checks and observations, using array frame codecs. -/
namespace Mochi.Crash

open Mochi.Impl Mochi.Impl.Fast

def bootFrames (c : Bytes) : List Bytes :=
  (readFramesB c.toByteArray 0).1.map ByteArray.toList

theorem bootFrames_eq (c : Bytes) : bootFrames c = (readFrames c).1 := by
  have h := congrArg Prod.fst (readFramesB_eq c.toByteArray 0 (Nat.zero_le _)).1
  simpa only [bootFrames, toList_toByteArray, List.drop_zero] using h

def bootValid (c : Bytes) : ByteArray := framesB (readFramesB c.toByteArray 0).1

theorem bootValid_toList (c : Bytes) : (bootValid c).toList = valid c := by
  unfold bootValid valid
  rw [framesB_toList, show (readFramesB c.toByteArray 0).1.map ByteArray.toList =
    (readFrames c).1 from bootFrames_eq c]

theorem bootValid_size (c : Bytes) : (bootValid c).size = (valid c).length := by
  rw [← bootValid_toList, BA.length_toList]

def fastOKB : Option Bytes → Option Bytes → Ret → Option (Bytes × Bytes)
  | some co, some cl, .enoent =>
      if validB co.toByteArray && validB cl.toByteArray then some (co, cl) else none
  | _, _, _ => none

theorem fastOKB_eq : @fastOKB = @fastOK := by
  funext co cl r
  cases co <;> cases cl <;> cases r <;>
    simp only [fastOKB, fastOK, Bool.and_eq_true, validB_iff, toList_toByteArray]

/-- Every call, continuation and observation is the old transition's. -/
def walBootNext : Ctl → Act Batch Obs Ctl
  | .bootD co cl => .call (.read dirtyF) fun r =>
      match fastOKB co cl r with
      | some (co, cl) => .fastRec co cl
      | none => .mkdirS
  | .fastRec co cl =>
      .emit (.recovered (bootFrames co) (bootFrames cl)) (.serve co.length cl.length)
  | .recovered co cl =>
      .emit (.recovered (bootFrames co) (bootFrames cl))
        (.serve (bootValid co).size (bootValid cl).size)
  | c => walNext c

theorem walBootNext_eq : @walBootNext = @walNext := by
  funext c
  cases c <;> simp only [walBootNext, walNext, fastOKB_eq, bootFrames_eq, bootValid_size] <;> rfl

end Mochi.Crash
