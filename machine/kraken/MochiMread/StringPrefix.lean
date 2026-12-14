import MochiMread.StringWorld
import MochiMread.ParseLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A nonzero first byte reaches count preparation after four actual instructions. -/
theorem put_string_nonempty_prefix_exec (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,10] → base+.ofNat offset ≠ stop)
    (readable : Mem.loadInt data.dmem data.regs.rdi.toBitVec 1=some (byte.toNat : Int))
    (nonempty : byte ≠ 0)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r9 := byte.toUInt64,r8 := data.regs.rdi} →
      runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
        stop post fuel ⟨current,base+12⟩) :
    runsWith (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))))
      stop post (fuel+4) ⟨data,base⟩ := by
  refine put_string_entry_exec data base stop byte (fuel+2) post code
    ⟨by simpa using outside 0 (by decide),outside 4 (by decide)⟩ readable ?_
  intro entered memory vectors registers
  have enteredCode : BytesAt entered.dmem base.toBitVec putStringBytes := by
    rw [memory]
    exact code
  have low : entered.regs.r9.toBitVec.take 8=byte.toBitVec := by
    simpa only [registers] using parser_low_byte byte
  have nonzero : byte.toBitVec ≠ 0#8 := by
    intro zero
    exact nonempty (UInt8.toBitVec_inj.mp zero)
  refine put_string_test_exec entered base stop 7 (fuel+1) post enteredCode (by decide)
    (outside 7 (by decide)) ?_
  intro auxiliaryFlag
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (7+3 : Int64)=10 by rfl]
  refine scalar_fallback_decoded_step _ _ (base+10) stop _ fuel post (outside 10 (by decide))
    (put_string_fetch_10 entered.dmem base enteredCode) ?_
  simp_mmap_at
  simp only [low,nonzero,↓reduceIte,Effects.All]
  apply resume
  · exact memory
  · exact vectors
  · exact registers

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_nonempty_prefix_exec
