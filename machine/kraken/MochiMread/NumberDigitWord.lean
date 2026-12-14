import MochiMread.NumberDigitsAddress
import MochiMmap.Lea

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted LEA computes the exact five-times-quotient native word. -/
theorem put_number_times_five_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+97 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rcx := UInt64.ofBitVec (data.regs.rdx.toBitVec+data.regs.rdx.toBitVec*4#64) } →
      runsWith execute stop post fuel ⟨current,base+101⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+97⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_97 data.dmem base code) ?_
  rw [lea64_all,number_times_five_address]
  simp only [BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,
    show (Int64.ofNat 4 : Int64)=4 by rfl,Int64.add_assoc,show (97+4 : Int64)=101 by decide]
  exact resume _ rfl rfl rfl

/-- The two real arithmetic instructions subtract the doubled quotient word. -/
theorem put_number_double_sub_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : base+101 ≠ stop ∧ base+104 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rcx := data.regs.rcx+data.regs.rcx
          rax := data.regs.rax-(data.regs.rcx+data.regs.rcx) } →
      runsWith execute stop post fuel ⟨current,base+107⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+101⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_number_original_fetch_101 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_number_original_fetch_104 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The native doubling of the LEA value is exactly multiplication by ten. -/
theorem number_double_five (word : BitVec 64) :
    (word+word*4#64)+(word+word*4#64)=word*10#64 := by
  have five : word+word*4#64=word*5#64 := by
    calc
      word+word*4#64=word*1#64+word*4#64 := by rw [BitVec.mul_one]
      _=word*(1#64+4#64) := (BitVec.mul_add (x := word) (y := 1#64) (z := 4#64)).symm
      _=word*5#64 := rfl
  rw [five]
  simpa only [show (5#64+5#64)=10#64 by decide] using (BitVec.mul_add (x := word) (y := 5#64) (z := 5#64)).symm

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_times_five_exec
#print axioms Mochi.Machine.Mread.put_number_double_sub_exec
#print axioms Mochi.Machine.Mread.number_double_five
