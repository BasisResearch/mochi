import MochiMread.StringStep

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real entry loads one byte and saves the original source pointer. -/
theorem put_string_entry_exec (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : base ≠ stop ∧ base+4 ≠ stop)
    (readable : Mem.loadInt data.dmem data.regs.rdi.toBitVec 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r9 := byte.toUInt64,r8 := data.regs.rdi} →
      runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
        stop post fuel ⟨current,base+7⟩) :
    runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
      stop post (fuel+2) ⟨data,base⟩ := by
  refine scalar_fallback_decoded_step _ data base stop _ (fuel+1) post outside.1
    (put_string_fetch_0 data.dmem base code) ?_
  simp_mmap_at
  simp only [readable,Effects.All]
  refine scalar_fallback_decoded_step _ _ (base+4) stop _ fuel post outside.2
    (put_string_fetch_4 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · rfl

/-- A NUL first byte returns after five actual instructions with all RAM retained. -/
theorem put_string_empty_exec (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,10,128] → base+.ofNat offset ≠ stop)
    (empty : Mem.loadInt data.dmem data.regs.rdi.toBitVec 1=some 0)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
      stop (U8Result data data.regs.rax) 5 ⟨data,base⟩ := by
  refine put_string_entry_exec data base stop 0 3 _ code
    ⟨by simpa using outside 0 (by decide),outside 4 (by decide)⟩ empty ?_
  intro entered memory vectors registers
  have enteredCode : BytesAt entered.dmem base.toBitVec putStringBytes := by
    rw [memory]
    exact code
  refine put_string_test_exec entered base stop 7 2 _ enteredCode (by decide)
    (outside 7 (by decide)) ?_
  intro auxiliaryFlag
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (7+3 : Int64)=10 by rfl]
  refine scalar_fallback_decoded_step _ _ (base+10) stop _ 1 _ (outside 10 (by decide))
    (put_string_fetch_10 entered.dmem base enteredCode) ?_
  simp_mmap_at
  simp only [registers,show (0 : UInt8).toUInt64=0 by rfl,
    show (0 : UInt64).toBitVec=0#64 by rfl,
    show (0#64).take 8=0#8 by rfl,↓reduceIte,Effects.All]
  refine scalar_fallback_decoded_step _ _ (base+128) stop _ 0 _ (outside 128 (by decide))
    (put_string_fetch_128 entered.dmem base enteredCode) ?_
  simp_mmap_at
  simp [runsWith,U8Result,memory,vectors,registers,returnWord,Effects.All,
    Int64.ofBitVec_toBitVec,Int64.ofInt_toInt]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_entry_exec
#print axioms Mochi.Machine.Mread.put_string_empty_exec
