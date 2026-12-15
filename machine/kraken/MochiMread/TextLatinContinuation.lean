import MochiMread.TextLatinExtendedMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_mask_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+305≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (((data.regs.rax.toBitVec.take 32) &&& 63#32).setWidth 64)} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+308⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+305⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_305 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliary
  simp only [Effects.All,show Int64.ofNat 3=(3 : Int64) by rfl,Int64.add_assoc,
    show (305+3 : Int64)=308 by rfl]
  apply resume
  all_goals simp [Reg64s.set_low_W32,Reg64s.get_low_W32,Reg64s.get64,Reg64s.set64,BitVec.take,BitVec.drop]

theorem text_latin_or_continuation_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+308≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (((data.regs.rax.toBitVec.take 32) ||| BitVec.ofInt 32 (-128)).setWidth 64)} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+311⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+308⟩ := by
  rw [runsWith,if_neg outside,text_extra_cpu_308 data base code]
  simp_mmap_at
  intro auxiliary
  simp only [Effects.All,show Int64.ofNat 3=(3 : Int64) by rfl,Int64.add_assoc,
    show (308+3 : Int64)=311 by rfl]
  apply resume
  all_goals simp [Reg64s.set_low_W32,Reg64s.get_low_W32,Reg64s.get64,Reg64s.set64,BitVec.take,BitVec.drop]

theorem text_latin_continuation_exec (data : MachineData) (base stop : Int64)
    (byte : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+305≠stop ∧ base+308≠stop) (character : data.regs.rax=byte.toUInt64)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (((byte.toBitVec.setWidth 32 &&& 63#32) ||| BitVec.ofInt 32 (-128)).setWidth 64)} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+311⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+305⟩ := by
  refine text_latin_mask_exec data base stop (fuel+1) post code outside.1 ?_
  intro masked memory vectors registers
  have maskedCode : BytesAt masked.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  refine text_latin_or_continuation_exec masked base stop fuel post maskedCode outside.2 ?_
  intro current currentMemory currentVectors currentRegisters
  have widened : byte.toUInt64.toBitVec.take 32=byte.toBitVec.setWidth 32 := by
    change (byte.toBitVec.setWidth 64).extractLsb' 0 32=byte.toBitVec.setWidth 32
    rw [←BitVec.setWidth_eq_extractLsb' (by decide : 32≤64)]
    exact BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64)
  apply resume current (currentMemory.trans memory) (currentVectors.trans vectors)
  rw [currentRegisters,registers]
  simp only [UInt64.toBitVec_ofBitVec,BitVec.take_zeroExtend_32,character,widened]

end Mochi.Machine.Mread
