import MochiMread.StringPrepare
import MochiMread.ScalarExecutor

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Every nonempty entry reaches the actual count guard with exact source and output arguments. -/
theorem put_string_nonempty_entry_exec (data : MachineData) (base stop : Int64)
    (byte : UInt8) (length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,10,12,19,26,31] → base+.ofNat offset ≠ stop)
    (readable : Mem.loadInt data.dmem data.regs.rdi.toBitVec 1=some (byte.toNat : Int))
    (nonempty : byte ≠ 0)
    (count : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some (length.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          r9 := byte.toUInt64
          r8 := data.regs.rdi
          rdx := length
          r10 := UInt64.ofBitVec (base+2121648).toBitVec
          rdi := 1 } →
      runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
        stop post fuel ⟨current,base+79⟩) :
    runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
      stop post (fuel+8) ⟨data,base⟩ := by
  refine put_string_nonempty_prefix_exec data base stop byte (fuel+4) post code ?_ readable nonempty ?_
  · intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro entered memory vectors registers
    have enteredCode : BytesAt entered.dmem base.toBitVec putStringBytes := by
      rw [memory]
      exact code
    refine put_string_prepare_exec _ (scalar_fallback_executor _) entered base stop length fuel post
      enteredCode ?_ (by simpa only [memory] using count) ?_
    · intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega
    · apply resume
      · exact memory
      · exact vectors
      · simp only [registers]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_nonempty_entry_exec
