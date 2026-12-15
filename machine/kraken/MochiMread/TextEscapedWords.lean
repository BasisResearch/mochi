import MochiMread.TextEscapedEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The two emitted loads recover the exact offset and length written by the span callee. -/
theorem text_escaped_words_exec (data : MachineData) (base stop : Int64) (offset length : UInt64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+397≠stop ∧ base+402≠stop)
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (lengthWord : Mem.loadInt data.dmem (data.regs.rsp+8).toBitVec 8=some (length.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r9 := length,rdx := offset} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+406⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+397⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1 (text_fill_fetch_397 _ base code) ?_
  simp_mmap_at
  have address : data.regs.rsp.toBitVec+8#64=(data.regs.rsp+8).toBitVec := by
    rw [UInt64.toBitVec_add]
    rfl
  rw [address]
  simp only [lengthWord,Effects.All]
  have lengthBits : BitVec.ofInt 64 (length.toNat : Int)=length.toBitVec := by simp
  rw [lengthBits]
  refine runsWith_reader_scalar_step text_scalar_executor outside.2 (text_fill_fetch_402 _ base code) ?_
  simp_mmap_at
  simp only [offsetWord,Effects.All]
  have offsetBits : BitVec.ofInt 64 (offset.toNat : Int)=offset.toBitVec := by simp
  rw [offsetBits]
  apply resume
  all_goals rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_words_exec
