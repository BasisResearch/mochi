import MochiMread.TextSpanWords

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- The original five packed-span instructions extract their exact offset and length words. -/
theorem text_packed_values_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ offset : Nat, offset∈[17,27,30,34,37] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := UInt64.ofBitVec (data.regs.rdi.toBitVec &&& 137438953471#64)
        r9 := UInt64.ofBitVec ((((data.regs.rdi.toBitVec >>> 37).take 32) &&& 33554431#32).setWidth 64)} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+44⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+5) ⟨data,base+17⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor (outside 17 (by decide))
    (text_fill_fetch_17 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor (outside 27 (by decide))
    (text_fill_fetch_27 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor (outside 30 (by decide))
    (text_fill_fetch_30 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliary overflow
  refine runsWith_reader_scalar_step text_scalar_executor (outside 34 (by decide))
    (text_fill_fetch_34 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryAnd
  refine runsWith_reader_scalar_step text_scalar_executor (outside 37 (by decide))
    (text_fill_fetch_37 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryLength
  apply resume
  · rfl
  · rfl
  · simp [show ((37#64).take 8).toNat &&& 63=37 by decide,
      BitVec.take,BitVec.and_comm,UInt64.and_comm,UInt32.and_comm]

end Mochi.Machine.Mread
