import MochiMread.TextLatinAsciiRefines

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_shift_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+280≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (data.regs.rax.toBitVec.replaceLow ((data.regs.rax.toBitVec.take 8) >>> 6))} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+283⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+280⟩ := by
  rw [runsWith,if_neg outside,text_extra_cpu_280 data base code]
  simp_mmap_at
  intro auxiliary overflow
  simp only [Effects.All,show Int64.ofNat 3=(3 : Int64) by rfl,Int64.add_assoc,
    show (280+3 : Int64)=283 by rfl]
  apply resume
  all_goals simp [Reg64s.set_low_W8,Reg64s.set_low_W32,Reg64s.get_low_W8,Reg64s.get_low_W32,Reg64s.get64,Reg64s.set64,BitVec.replaceLow,BitVec.take,BitVec.drop]

theorem text_latin_or_leading_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+283≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (((data.regs.rax.toBitVec.take 32) ||| BitVec.ofInt 32 (-64)).setWidth 64)} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+286⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+283⟩ := by
  rw [runsWith,if_neg outside,text_extra_cpu_283 data base code]
  simp_mmap_at
  intro auxiliary
  simp only [Effects.All,show Int64.ofNat 3=(3 : Int64) by rfl,Int64.add_assoc,
    show (283+3 : Int64)=286 by rfl]
  apply resume
  all_goals simp [Reg64s.set_low_W8,Reg64s.set_low_W32,Reg64s.get_low_W8,Reg64s.get_low_W32,Reg64s.get64,Reg64s.set64,BitVec.replaceLow,BitVec.take,BitVec.drop]

theorem text_latin_shifted_low_word (byte : UInt8) :
    ((byte.toUInt64.toBitVec.replaceLow ((byte.toUInt64.toBitVec.take 8) >>> 6)).take 32)=
      (byte.toBitVec >>> 6).setWidth 32 := by
  have words : ∀ value : Fin 256,
      (((UInt8.ofNat value.val).toUInt64.toBitVec.replaceLow
        (((UInt8.ofNat value.val).toUInt64.toBitVec.take 8) >>> 6)).take 32)=
        ((UInt8.ofNat value.val).toBitVec >>> 6).setWidth 32 := by decide
  simpa using words ⟨byte.toNat,byte.toBitVec.isLt⟩

theorem text_latin_leading_exec (data : MachineData) (base stop : Int64)
    (byte : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+280≠stop ∧ base+283≠stop) (character : data.regs.rax=byte.toUInt64)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (((byte.toBitVec >>> 6).setWidth 32 ||| BitVec.ofInt 32 (-64)).setWidth 64)} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+286⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+280⟩ := by
  refine text_latin_shift_exec data base stop (fuel+1) post code outside.1 ?_
  intro shifted memory vectors registers
  have shiftedCode : BytesAt shifted.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  refine text_latin_or_leading_exec shifted base stop fuel post shiftedCode outside.2 ?_
  intro current currentMemory currentVectors currentRegisters
  apply resume current (currentMemory.trans memory) (currentVectors.trans vectors)
  rw [currentRegisters,registers]
  simp only [UInt64.toBitVec_ofBitVec,character,text_latin_shifted_low_word]

end Mochi.Machine.Mread
