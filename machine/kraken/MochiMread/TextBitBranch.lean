import MochiMread.TextInstructions

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Every hardware-permitted BT flag result reaches the actual packed or escaped span branch. -/
theorem text_bit_branch_exec (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop) (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+6≠stop ∧ base+11≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → current.status.cf=data.regs.rdi.toBitVec.getLsbD 62 →
      current.status.zf=data.status.zf →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.rdi.toBitVec.getLsbD 62 then 384 else 17)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+6⟩ := by
  apply text_bit_exec data base stop (fuel+1) post code outside.1
  apply effects_all_mono _ _ _ _ (text_bit_test_effect data (base+6))
  intro current properties
  obtain ⟨position,memory,vectors,registers,carry,zero⟩ := properties
  have address : base+6+5=base+11 := by simp only [Int64.add_assoc]; rfl
  rw [address] at position
  cases current with
  | mk current pc =>
    change pc=base+11 at position
    subst pc
    have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
      rw [memory]
      exact code
    apply runsWith_summary outside.2
    rw [text_fill_cpu_11 current base currentCode]
    simp_mmap_at
    rw [carry]
    cases bit : data.regs.rdi.toBitVec.getLsbD 62 <;>
      simpa only [bit,Bool.false_eq_true,↓reduceIte,Effects.All,
        show Int64.ofNat 6=(6 : Int64) by rfl,
        show Int64.ofInt 384=(384 : Int64) by rfl,
        Int64.add_assoc,show (11+6 : Int64)=17 by rfl] using
        resume current memory vectors registers carry zero

end Mochi.Machine.Mread
