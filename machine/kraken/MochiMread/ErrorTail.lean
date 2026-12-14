import MochiMread.ErrorExtraCpu
import MochiMread.ErrorSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Actual loaded extra opcodes select their full pinned Kraken instruction effects. -/
theorem die3_extra_exec (data : MachineData) (base stop : Int64) (offset : Nat)
    (decoded : Decoded) (fuel : Nat) (post : MachineState → Prop)
    (site : offset ∈ [0,8,11,137]) (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+Int64.ofNat offset≠stop)
    (fetched : fetchWith decodeErrorScalar data.dmem (base+Int64.ofNat offset)=some decoded)
    (next : (instruction decoded ⟨data,base+Int64.ofNat offset⟩).All
      (runsWith (optionalCpuEngine errorCpu) stop post fuel)) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+1) ⟨data,base+Int64.ofNat offset⟩ := by
  apply runsWith_summary outside
  rw [die3_extra_fallback data base offset site code]
  simpa only [stepWith,fetched] using next

/-- The normal exit status is taken from the original32-bit C int. -/
theorem die3_status_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes) (outside : base+137≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdi := UInt64.ofBitVec ((data.regs.rbp.toBitVec.take 32).signExtend 64)} →
      runsWith (optionalCpuEngine errorCpu) stop post fuel ⟨current,base+140⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+1) ⟨data,base+137⟩ := by
  refine die3_extra_exec data base stop 137 _ fuel post (by decide) code outside
    (die3_fetch_137 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The native stderr loop prepares the write syscall number at its real instruction. -/
theorem die3_write_number_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes) (outside : base+104≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 1} → runsWith execute stop post fuel ⟨current,base+109⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+104⟩ := by
  refine runsWith_reader_scalar_step executor outside (die3_scalar_fetch_104 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- A failed stderr write prepares exit_group3 through all four actual moves. -/
theorem die3_failure_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : ∀ offset : Nat, offset ∈ [116,118,123,128] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := 0,rax := 231,rdi := 3,rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+131⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+116⟩ := by
  refine runsWith_reader_scalar_step executor (outside 116 (by decide))
    (die3_scalar_fetch_116 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 118 (by decide))
    (die3_scalar_fetch_118 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 123 (by decide))
    (die3_scalar_fetch_123 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 128 (by decide))
    (die3_scalar_fetch_128 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- A completed diagnostic prepares its caller-selected status through the actual sign extension. -/
theorem die3_normal_prepare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : ∀ offset : Nat, offset ∈ [135,137,140,145] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rsi := 0
        rdi := UInt64.ofBitVec ((data.regs.rbp.toBitVec.take 32).signExtend 64)
        rax := 231
        rdx := 0} →
      runsWith (optionalCpuEngine errorCpu) stop post fuel ⟨current,base+148⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+4) ⟨data,base+135⟩ := by
  refine runsWith_reader_scalar_step error_scalar_executor (outside 135 (by decide))
    (die3_scalar_fetch_135 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine die3_status_exec _ base stop (fuel+2) post code (outside 137 (by decide)) ?_
  intro extended memory vectors registers
  refine runsWith_reader_scalar_step error_scalar_executor (outside 140 (by decide))
    (die3_scalar_fetch_140 extended.dmem base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step error_scalar_executor (outside 145 (by decide))
    (die3_scalar_fetch_145 extended.dmem base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  apply resume
  · exact memory
  · exact vectors
  · rw [registers]

end Mochi.Machine.Mread
