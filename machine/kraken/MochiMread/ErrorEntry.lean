import MochiMread.ErrorCalls

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The damaged-table wrapper prepares its exact constant message and exit code. -/
theorem damaged_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDamagedBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,5,7] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := 4
        rsi := 0
        rdi := UInt64.ofBitVec (base+14992).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+14⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide))
    (by simpa using damaged_scalar_fetch_0 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 5 (by decide))
    (damaged_scalar_fetch_5 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 7 (by decide))
    (damaged_scalar_fetch_7 _ base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · have address : (base+7).toBitVec+7#64+14978#64=(base+14992).toBitVec := by
      simp only [Int64.toBitVec_add,show (7 : Int64).toBitVec=7#64 by rfl,
        show (14992 : Int64).toBitVec=14992#64 by rfl,BitVec.add_assoc]
      rfl
    have message : base.toUInt64+7+7+14978=UInt64.ofBitVec (base+14992).toBitVec := by
      apply UInt64.toBitVec_inj.mp
      exact address
    simp only [message]

/-- The die wrapper forwards the low32 exit bits and a null third string. -/
theorem die_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDieBytes)
    (outside : base≠stop ∧ base+2≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rcx := UInt64.ofBitVec ((data.regs.rdx.toBitVec.take 32).zeroExtend 64)
        rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+4⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor outside.1
    (by simpa using die_scalar_fetch_0 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2
    (die_scalar_fetch_2 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  apply resume
  · rfl
  · rfl
  · rfl

end Mochi.Machine.Mread
