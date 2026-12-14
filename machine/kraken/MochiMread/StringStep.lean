import MochiMread.StringCpu
import MochiMread.PutCharComplete

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- An existing fetched scalar instruction retains every proved continuation. -/
theorem scalar_fallback_decoded_step (fallback : MachineState → Effects)
    (data : MachineData) (pc stop : Int64) (decoded : Decoded)
    (fuel : Nat) (post : MachineState → Prop)
    (outside : pc ≠ stop) (fetched : fetchFillScalar data.dmem pc=some decoded)
    (next : (instruction decoded ⟨data,pc⟩).All
      (runsWith (optionalCpuEngine (scalarFallbackCpu fallback)) stop post fuel)) :
    runsWith (optionalCpuEngine (scalarFallbackCpu fallback)) stop post (fuel+1) ⟨data,pc⟩ := by
  apply runsWith_summary outside
  apply scalar_fallback_cpu_refines fallback
  rw [kernel_cpu_scalar data pc decoded fetched]
  simpa only [stepWith,fetched] using next

/-- Complete flush execution retains its exact old result in the scalar extension. -/
theorem scalar_output_flush_complete (fallback : MachineState → Effects)
    (owned : BitVec 64 → Prop) (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload) :
    Eventually (scalarOutputMachine fallback)
      (FlushResult owned caller base stop initial payload) ⟨⟨caller,base⟩,⟨initial,none⟩⟩ := by
  exact scalar_output_eventually fallback _ _
    (flush_complete_world owned caller initial payload base stop resources)

/-- Complete buffered-character execution retains the original Lean refinement. -/
theorem scalar_output_put_char_complete (fallback : MachineState → Effects)
    (owned : BitVec 64 → Prop) (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base stop : Int64) (oldByte : Int)
    (resources : PutCharResources owned caller base stop payload oldByte) :
    Eventually (scalarOutputMachine fallback)
      (PutCharResult owned caller base stop initial payload caller.regs.rdi.toUInt8)
      ⟨⟨caller,base⟩,⟨initial,none⟩⟩ := by
  exact scalar_output_eventually fallback _ _
    (put_char_complete_world owned caller initial payload base stop oldByte resources)

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Both actual byte tests execute the pinned Kraken TEST effect and preserve the character. -/
theorem put_string_test_exec (data : MachineData) (base stop : Int64) (offset fuel : Nat)
    (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (member : offset ∈ [7,74]) (outside : base+.ofNat offset ≠ stop)
    (resume : ∀ auxiliaryFlag : Bool,
      runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
        stop post fuel
        ⟨{ data with
            status := StatusFlags.from_result (data.regs.r9.toBitVec.take 8)
              ⟨false,auxiliaryFlag,false⟩ },(base+.ofNat offset)+3⟩) :
    runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
      stop post (fuel+1) ⟨data,base+.ofNat offset⟩ := by
  have fetched : fetchWith decodeStringScalar data.dmem (base+.ofNat offset)=
      some ⟨3,regular .W8 (.test (reg .r9 .W8) (operand .r9 .W8))⟩ := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl
    · exact put_string_fetch_7 data.dmem base code
    · exact put_string_fetch_74 data.dmem base code
  have executor : optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar)))
      ⟨data,base+.ofNat offset⟩=stepWith (fetchWith decodeStringScalar) ⟨data,base+.ofNat offset⟩ := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl
    · exact put_string_fallback_test_7 _ data base code
    · exact put_string_fallback_test_74 _ data base code
  refine runsWith_step executor outside fetched ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64]
  intro auxiliaryFlag
  change runsWith _ stop post fuel
    ⟨{ data with
        status := StatusFlags.from_result (data.regs.r9.toBitVec.take 8)
          ⟨false,auxiliaryFlag,false⟩ },base+(Int64.ofNat offset+3)⟩
  simpa only [Int64.add_assoc] using resume auxiliaryFlag

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.Syscall.scalar_fallback_decoded_step
#print axioms Mochi.Machine.Mread.Syscall.scalar_output_flush_complete
#print axioms Mochi.Machine.Mread.Syscall.scalar_output_put_char_complete
#print axioms Mochi.Machine.Mread.put_string_test_exec
