import MochiMread.StringStores

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The next byte selects the actual return or the next capacity guard. -/
theorem put_string_tail_branch_exec (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : base+74 ≠ stop ∧ base+77 ≠ stop)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs →
      runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
        stop post fuel ⟨current,base+(if byte=0 then 128 else 79)⟩) :
    runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
      stop post (fuel+2) ⟨data,base+74⟩ := by
  refine put_string_test_exec data base stop 74 (fuel+1) post code (by decide) outside.1 ?_
  intro auxiliaryFlag
  simp only [show (Int64.ofNat 74 : Int64)=74 by rfl,Int64.add_assoc,
    show (74+3 : Int64)=77 by rfl]
  refine scalar_fallback_decoded_step _ _ (base+77) stop _ fuel post outside.2
    (put_string_fetch_77 data.dmem base code) ?_
  simp_mmap_at
  simp only [character]
  by_cases empty : byte=0
  · have bits : byte.toBitVec=0#8 := by rw [empty]; rfl
    simp only [bits,show (0#8==0#8)=true by rfl,↓reduceIte,Effects.All]
    rw [if_pos empty] at resume
    exact resume _ rfl rfl rfl
  · have bits : byte.toBitVec ≠ 0#8 := by
      intro zero
      exact empty (UInt8.toBitVec_inj.mp zero)
    simp only [bits,↓reduceIte,Effects.All]
    rw [if_neg empty] at resume
    exact resume _ rfl rfl rfl

/-- The actual RET retains all current RAM and the System V caller frame. -/
theorem put_string_return_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) (outside : base+128 ≠ stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data data.regs.rax) 1 ⟨data,base+128⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_string_fetch_128 data.dmem base code) ?_
  simp_mmap_at
  simp only [returnWord,Effects.All,Int64.ofBitVec_toBitVec,Int64.ofInt_toInt]
  simp [runsWith,U8Result]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_tail_branch_exec
#print axioms Mochi.Machine.Mread.put_string_return_exec
