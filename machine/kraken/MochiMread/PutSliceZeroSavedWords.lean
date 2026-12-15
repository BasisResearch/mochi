import MochiMread.PutSliceZeroTick

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- A PUSH preserves every nearby word at or above the previous native stack pointer. -/
theorem put_slice_push_upper_slot (data : MachineData) (source : Reg64) (offset : Nat)
    (bounded : offset≤56) :
    Mem.loadInt (pushedData data source).dmem (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset) 8=
      Mem.loadInt data.dmem (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset) 8 := by
  apply Mem.loadInt_congr
  intro i inside
  apply Mem.get?_storeInt_of_ne
  intro j small same
  have equal : data.regs.rsp.toBitVec+BitVec.ofNat 64 (offset+i)=
      data.regs.rsp.toBitVec+(-8#64+BitVec.ofNat 64 j) := by
    simpa only [Reg64s.get64,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc] using same
  have offsets := (BitVec.add_right_inj data.regs.rsp.toBitVec).mp equal
  have numbers := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat,BitVec.toNat_add,show (-8#64).toNat=18446744073709551608 by rfl] at numbers
  omega

/-- The complete native prologue leaves all four full register values in its actual stack words. -/
theorem put_slice_prologue_saved_words (data : MachineData) :
    ∃ savedBX savedBP saved12 saved13 : Int,
      Mem.loadInt (putSlicePrologueData data).dmem
        (putSlicePrologueData data).regs.rsp.toBitVec 8=some savedBX ∧
      Mem.loadInt (putSlicePrologueData data).dmem
        ((putSlicePrologueData data).regs.rsp.toBitVec+8#64) 8=some savedBP ∧
      Mem.loadInt (putSlicePrologueData data).dmem
        ((putSlicePrologueData data).regs.rsp.toBitVec+16#64) 8=some saved12 ∧
      Mem.loadInt (putSlicePrologueData data).dmem
        ((putSlicePrologueData data).regs.rsp.toBitVec+24#64) 8=some saved13 ∧
      BitVec.ofInt 64 savedBX=data.regs.rbx.toBitVec ∧
      BitVec.ofInt 64 savedBP=data.regs.rbp.toBitVec ∧
      BitVec.ofInt 64 saved12=data.regs.r12.toBitVec ∧
      BitVec.ofInt 64 saved13=data.regs.r13.toBitVec := by
  let first := pushedData data .r13
  let second := pushedData first .r12
  let third := pushedData second .rbp
  let fourth := pushedData third .rbx
  obtain ⟨saved13,load13,bits13⟩ := pushedData_saved data .r13
  obtain ⟨saved12,load12,bits12⟩ := pushedData_saved first .r12
  obtain ⟨savedBP,loadBP,bitsBP⟩ := pushedData_saved second .rbp
  obtain ⟨savedBX,loadBX,bitsBX⟩ := pushedData_saved third .rbx
  have thirdAddress : third.regs.rsp.toBitVec=fourth.regs.rsp.toBitVec+8#64 := by
    change third.regs.rsp.toBitVec=(third.regs.rsp.toBitVec-8#64)+8#64
    rw [BitVec.sub_add_cancel]
  have secondAddress : second.regs.rsp.toBitVec=third.regs.rsp.toBitVec+8#64 := by
    change second.regs.rsp.toBitVec=(second.regs.rsp.toBitVec-8#64)+8#64
    rw [BitVec.sub_add_cancel]
  have firstAddress : first.regs.rsp.toBitVec=second.regs.rsp.toBitVec+8#64 := by
    change first.regs.rsp.toBitVec=(first.regs.rsp.toBitVec-8#64)+8#64
    rw [BitVec.sub_add_cancel]
  have bpAfter : Mem.loadInt fourth.dmem third.regs.rsp.toBitVec 8=some savedBP := by
    have kept := put_slice_push_upper_slot third .rbx 0 (by decide)
    simp only [BitVec.add_zero] at kept
    exact kept.trans loadBP
  have word12AfterThird : Mem.loadInt third.dmem second.regs.rsp.toBitVec 8=some saved12 := by
    have kept := put_slice_push_upper_slot second .rbp 0 (by decide)
    simp only [BitVec.add_zero] at kept
    exact kept.trans load12
  have word12After : Mem.loadInt fourth.dmem second.regs.rsp.toBitVec 8=some saved12 := by
    rw [secondAddress,put_slice_push_upper_slot third .rbx 8 (by decide)]
    rw [←secondAddress]
    exact word12AfterThird
  have word13AfterSecond : Mem.loadInt second.dmem first.regs.rsp.toBitVec 8=some saved13 := by
    have kept := put_slice_push_upper_slot first .r12 0 (by decide)
    simp only [BitVec.add_zero] at kept
    exact kept.trans load13
  have word13AfterThird : Mem.loadInt third.dmem first.regs.rsp.toBitVec 8=some saved13 := by
    rw [firstAddress,put_slice_push_upper_slot second .rbp 8 (by decide)]
    rw [←firstAddress]
    exact word13AfterSecond
  have word13After : Mem.loadInt fourth.dmem first.regs.rsp.toBitVec 8=some saved13 := by
    have address : first.regs.rsp.toBitVec=third.regs.rsp.toBitVec+16#64 := by
      rw [firstAddress,secondAddress,BitVec.add_assoc]
      rfl
    rw [address,put_slice_push_upper_slot third .rbx 16 (by decide),←address]
    exact word13AfterThird
  refine ⟨savedBX,savedBP,saved12,saved13,loadBX,?_,?_,?_,?_,?_,?_,?_⟩
  · change Mem.loadInt fourth.dmem (fourth.regs.rsp.toBitVec+8#64) 8=some savedBP
    rw [←thirdAddress]
    exact bpAfter
  · change Mem.loadInt fourth.dmem (fourth.regs.rsp.toBitVec+16#64) 8=some saved12
    have address : second.regs.rsp.toBitVec=fourth.regs.rsp.toBitVec+16#64 := by
      rw [secondAddress,thirdAddress,BitVec.add_assoc]
      rfl
    rw [←address]
    exact word12After
  · change Mem.loadInt fourth.dmem (fourth.regs.rsp.toBitVec+24#64) 8=some saved13
    have address : first.regs.rsp.toBitVec=fourth.regs.rsp.toBitVec+24#64 := by
      rw [firstAddress,secondAddress,thirdAddress]
      simp only [BitVec.add_assoc]
      rfl
    rw [←address]
    exact word13After
  · simpa only [third,second,first,pushedData,Reg64s.get64,Reg64s.set64] using bitsBX
  · simpa only [second,first,pushedData,Reg64s.get64,Reg64s.set64] using bitsBP
  · simpa only [first,pushedData,Reg64s.get64,Reg64s.set64] using bits12
  · exact bits13

end Mochi.Machine.Mread
