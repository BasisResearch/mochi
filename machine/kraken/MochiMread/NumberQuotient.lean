import MochiMread.NumberMachine
import MochiMread.NumberArithmetic

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual unsigned R9 MUL retains the complete low and high native result. -/
theorem put_number_multiply_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+87 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := UInt64.ofBitVec (data.regs.rax.toBitVec*data.regs.r9.toBitVec)
          rdx := UInt64.ofBitVec (BitVec.ofInt 64
            ((data.regs.rax.toBitVec.unsigned*data.regs.r9.toBitVec.unsigned) >>> 64)) } →
      runsWith (optionalCpuEngine numberCpu) stop post fuel ⟨current,base+90⟩) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+1) ⟨data,base+87⟩ := by
  refine put_number_extra_exec data base stop 87 _ fuel post (by decide) code outside
    (put_number_fetch_87 data.dmem base code) ?_
  simp only [instruction,Instr.interp,Operation.interp,RegOrMem.interp,
    MachineData.setReg,Reg64s.get_low_W64,Reg64s.get64,Reg64s.set_low_W64,Reg64s.set64,Effects.All,
    show (Width.W64==Width.W8)=false by rfl,Bool.false_eq_true,↓reduceIte,
    show Width.W64.bits=64 by rfl,show (Int64.ofNat 87 : Int64)=87 by rfl,Int64.add_assoc,
    show (87+3 : Int64)=90 by decide]
  intro signFlag zeroFlag auxiliaryFlag parityFlag
  exact resume _ rfl rfl rfl

/-- The emitted MUL, MOV and SHR compute exact division by ten for every native word. -/
theorem put_number_quotient_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [87,90,93] → base+Int64.ofNat offset ≠ stop)
    (constant : data.regs.r9=14757395258967641293)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := data.regs.rdi
          rdx := (data.regs.rax.toNat/10).toUInt64 } →
      runsWith (optionalCpuEngine numberCpu) stop post fuel ⟨current,base+97⟩) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+3) ⟨data,base+87⟩ := by
  have quotient : UInt64.ofBitVec
      ((BitVec.ofInt 64 ((data.regs.rax.toBitVec.unsigned*(14757395258967641293#64).unsigned) >>> 64)) >>> 3)=
      (data.regs.rax.toNat/10).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    rw [decimal_machine_high_shift]
    simp only [UInt64.toNat_toBitVec,Nat.toUInt64_eq,UInt64.toNat_ofNat']
    have bounded := data.regs.rax.toBitVec.isLt
    simp only [UInt64.toNat_toBitVec] at bounded
    omega
  apply put_number_multiply_exec data base stop (fuel+2) post code (outside 87 (by decide))
  intro multiplied memory vectors registers
  have multipliedCode : BytesAt multiplied.dmem base.toBitVec putNumberBytes := by
    simpa only [memory] using code
  refine runsWith_reader_scalar_step number_scalar_executor (outside 90 (by decide))
    (put_number_original_fetch_90 multiplied.dmem base multipliedCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step number_scalar_executor (outside 93 (by decide))
    (put_number_original_fetch_93 multiplied.dmem base multipliedCode) ?_
  simp_mmap_at
  intro auxiliaryFlag overflowFlag
  apply resume
  · exact memory
  · exact vectors
  · simp only [registers,constant,
      show (14757395258967641293 : UInt64).toBitVec=14757395258967641293#64 by rfl,
      show ((3#64).take 8).toNat &&& 63=3 by decide,quotient]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_multiply_exec
#print axioms Mochi.Machine.Mread.put_number_quotient_exec
