import MochiMread.TextLatinIteration

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_latin_sub_zero_flag (left right : BitVec 64) :
    (left-right==0#64)=decide (left=right) := by
  by_cases equal : left=right
  · simp [equal]
  · have nonzero : left-right≠0#64 := by
      intro zero
      have restored := congrArg (fun bits => bits+right) zero
      simp only [BitVec.sub_add_cancel,BitVec.zero_add] at restored
      exact equal restored
    simp [nonzero,equal]

/-- The native end-pointer test agrees with the remaining source index, including modular base addresses. -/
theorem text_latin_pointer_finished (origin : UInt64) (index size : Nat)
    (bounded : size<2^64) (inside : index<size) :
    ((origin+UInt64.ofNat size).toBitVec-((origin+UInt64.ofNat index)+1).toBitVec==0#64)=
      decide (index+1=size) := by
  rw [text_latin_sub_zero_flag]
  have advanced : ((origin+UInt64.ofNat index)+1).toBitVec=
      origin.toBitVec+BitVec.ofNat 64 (index+1) := by
    change origin.toBitVec+BitVec.ofNat 64 index+1#64=origin.toBitVec+BitVec.ofNat 64 (index+1)
    simpa only [BitVec.ofNat_add] using
      BitVec.add_assoc origin.toBitVec (BitVec.ofNat 64 index) 1#64
  rw [advanced]
  congr 1
  apply propext
  constructor
  · intro same
    have cancelled : BitVec.ofNat 64 size=BitVec.ofNat 64 (index+1) := by
      apply (BitVec.add_right_inj origin.toBitVec).mp
      change origin.toBitVec+BitVec.ofNat 64 size=origin.toBitVec+BitVec.ofNat 64 (index+1) at same
      exact same
    have natural := congrArg BitVec.toNat cancelled
    change size%2^64=(index+1)%2^64 at natural
    rw [Nat.mod_eq_of_lt bounded,Nat.mod_eq_of_lt (show index+1<2^64 by omega)] at natural
    exact natural.symm
  · intro finished
    rw [finished]
    rfl

end Mochi.Machine.Mread
